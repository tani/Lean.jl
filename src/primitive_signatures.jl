# Closed numeral reduction is part of Lean's kernel. For the operations using
# well-founded or fuel-based definitions, enable it only when the checked
# implementation and its transitive dependencies match the upstream prelude.
const signatures = TOML.parsefile(joinpath(@__DIR__, "primitive_signatures.toml"))
const NamePart = Union{String, Int}
const NamePath = Vector{NamePart}
const primitive_operations = let table = Dict{NamePath, Vector{String}}()
    for entry in signatures["operations"]
        push!(get!(Vector{String}, table, NamePart[entry["name"]...]), entry["digest"])
    end
    table
end

mutable struct PrimitiveNames
    children::Dict{NamePart, PrimitiveNames}
    path::Union{Nothing, NamePath}
end
function PrimitiveNames()
    return PrimitiveNames(Dict{NamePart, PrimitiveNames}(), nothing)
end

# Export names already link to their parents. Walk from the final component
# to the root and reuse the stored path on an exact match.
const primitive_names = let root = PrimitiveNames()
    for path in signatures["groups"]
        node = root
        for part in Iterators.reverse(path)
            node = get!(PrimitiveNames, node.children, part)
        end
        node.path = NamePart[path...]
    end
    root
end
# Final components of the primitive names, bucketed by byte length.
const primitive_leaves = let leaves = [k for k in keys(primitive_names.children) if k isa String]
    buckets = [String[] for _ in 0:maximum(sizeof, leaves)]
    foreach(leaf -> push!(buckets[sizeof(leaf) + 1], leaf), leaves)
    buckets
end
function textequals(p::NamePool, offset::Int, text::String)::Bool
    GC.@preserve p text 0 == ccall(
        :memcmp,
        Cint,
        (Ptr{UInt8}, Ptr{UInt8}, Csize_t),
        pointer(p.bytes, offset + 1),
        pointer(text),
        sizeof(text),
    )
end
# The root's child for the final component of name `id`. Most declarations
# fail here without the cost of materializing their components.
function primitiveroot(p::NamePool, id::Integer)::Union{Nothing, PrimitiveNames}
    label = p.labels[id]
    if label < 0
        return get(primitive_names.children, -(label + 1), nothing)
    end
    len = p.lengths[id]
    if len >= length(primitive_leaves)
        return nothing
    end
    for leaf in primitive_leaves[len + 1]
        if textequals(p, label, leaf)
            return primitive_names.children[leaf]
        end
    end
    return nothing
end
# The child of `node` labeled like component `id`, compared without building strings.
function primitivechild(node::PrimitiveNames, p::NamePool, id::Integer)::Union{Nothing, PrimitiveNames}
    label = p.labels[id]
    for (key, child) in node.children
        if label < 0
            if key isa Int && key == -(label + 1)
                return child
            end
        else
            if key isa String && sizeof(key) == p.lengths[id] && textequals(p, label, key)
                return child
            end
        end
    end
    return nothing
end
function primitivepath(e::ExportEnv, id)
    if id == 1
        return nothing
    end
    p = e.parts
    node = primitiveroot(p, id)
    id = p.parents[id]
    while (node !== nothing && id != 1)
        node = primitivechild(node, p, id)
        id = p.parents[id]
    end
    return node === nothing ? nothing : node.path
end
struct UnmatchedPrimitive <: Exception end

function qualified(e::ExportEnv, id)
    parts = NamePart[]
    while id != 1
        id, part = e.parts[id]
        push!(parts, part)
    end
    return reverse!(parts)
end

# Tag values and delimit variable-length fields so fingerprints do not depend
# on the textual representation of an export or the ordering of its objects.
function writefingerprint(io, x::AbstractString)
    return print(io, 's', ncodeunits(x), ':', x)
end
function writefingerprint(io, x::Integer)
    return print(io, 'i', x, ';')
end
function writefingerprint(io, x::Float64)
    return print(io, 'f', bitstring(x))
end
function writefingerprint(io, x::Bool)
    return print(io, x ? 't' : 'f', ';')
end
function writefingerprint(io, ::Nothing)
    return print(io, 'n')
end
function writefingerprint(io, values::Union{Tuple, AbstractVector})
    print(io, '[', length(values), ':')
    for value in values
        writefingerprint(io, value)
    end
end

function fingerprintkey(x)
    return sprint(writefingerprint, x)
end
function digest(x)
    return bytes2hex(sha256(fingerprintkey(x)))
end
function groupnames(e::ExportEnv, kind, d)
    if !(kind == "inductive")
        return [name(e, d["name"])]
    end
    return Int32[name(e, item["name"]) for group in ("types", "ctors", "recs") for item in d[group]]
end
function groupnames(e::ExportEnv, ::AbstractString, d::ConstantFields)
    return [name(e, d.name)]
end

# The generic hint of a definition with unfolding height `height`.
function hintvalue(height::Int)
    return height == typemax(Int) ? "abbrev" : height == 0 ? "opaque" : Dict{String, Any}("regular" => height - 1)
end

# Materialize only for fingerprinting, which canonicalizes the original IDs.
function constantmetadata(kind::AbstractString, d::ConstantFields)
    fields = Dict{String, Any}(
        "all" => Any[Int(d.allid)],
        "levelParams" => Any[Int(d.params[i]) for i in 1:(d.nparams)],
        "name" => Int(d.name),
        "type" => Int(d.type),
        "value" => Int(d.value),
    )
    if kind == "def"
        merge!(fields, Dict{String, Any}("hints" => hintvalue(d.hint), "safety" => "safe"))
    end
    if kind == "opaque"
        (fields["isUnsafe"] = false)
    end
    return fields
end

struct FingerprintContext
    env::ExportEnv
    localnames::Set{Int32}
    terms::Dict{Int32, String}
    levels::Dict{Int32, String}
end

function globalref(c::FingerprintContext, id)
    if id in c.localnames
        return ("local", qualified(c.env, id))
    end
    if !(haskey(c.env.fingerprints, id))
        throw(UnmatchedPrimitive())
    end
    return ("global", qualified(c.env, id), c.env.fingerprints[id])
end

function fingerprintlevel(c::FingerprintContext, id)::String
    get!(c.levels, id) do
        n = c.env.universes.nodes[id]
        if n.tag == LZero
            return "0"
        end
        if n.tag == LParam
            return digest(("param", qualified(c.env, n.a)))
        end
        if n.tag == LSucc
            return digest(("succ", fingerprintlevel(c, n.a)))
        end
        a, b = fingerprintlevel(c, n.a), fingerprintlevel(c, n.b)
        if n.tag == LMax
            return digest(("max", minmax(a, b)))
        end
        return digest(("imax", a, b))
    end
end

function fingerprintexprfields(c::FingerprintContext, n)
    e = c.env
    if n.tag == Bound
        return n.a
    end
    if n.tag == SortTerm
        return fingerprintlevel(c, n.a)
    end
    if n.tag == ConstTerm
        return (globalref(c, n.a), map(id -> fingerprintlevel(c, id), e.arguments[n.b]))
    end
    if n.tag in (App, Pi, Lam)
        return (fingerprintexpr(c, n.a), fingerprintexpr(c, n.b))
    end
    return fingerprintbindingfields(c, n)
end
function fingerprintbindingfields(c::FingerprintContext, n)
    e = c.env
    if n.tag == LetTerm
        return (fingerprintexpr(c, n.a), fingerprintexpr(c, n.b), fingerprintexpr(c, n.c))
    end
    if n.tag == Proj
        return (globalref(c, n.a), n.b, fingerprintexpr(c, n.c))
    end
    if n.tag == NatLit
        return (globalref(c, first(e.nat)), e.literals[n.a])
    end
    return throw(UnmatchedPrimitive())
end

function fingerprintexpr(c::FingerprintContext, id)::String
    get!(c.terms, id) do
        n = c.env.nodes[id]
        if n.tag == Annot
            return fingerprintexpr(c, n.a)
        end
        return digest((string(n.tag), fingerprintexprfields(c, n)))
    end
end

function fingerprintnormalized(c::FingerprintContext, k, x)
    if x isa AbstractDict
        return Tuple{String, Any}[(key, fingerprintnormalized(c, key, x[key])) for key in sort!(collect(keys(x)))]
    elseif x isa AbstractVector
        vals = Any[fingerprintnormalized(c, k, v) for v in x]
        if !isempty(x) && first(x) isa AbstractDict
            sort!(vals; by = fingerprintkey)
        end
        return vals
    elseif k in ("type", "value", "rhs") && x isa Integer
        return fingerprintexpr(c, term(c.env, x))
    elseif k in ("name", "induct", "ctor", "levelParams", "all", "ctors") && x isa Integer
        return qualified(c.env, name(c.env, x))
    end
    return x
end

function fingerprint(e::ExportEnv, kind, data, group)
    c = FingerprintContext(e, Set(group), Dict{Int32, String}(), Dict{Int32, String}())
    return digest((kind, fingerprintnormalized(c, "", data)))
end
function fingerprint(e::ExportEnv, kind, data::ConstantFields, group)
    return fingerprint(e, kind, constantmetadata(kind, data), group)
end

function enableprimitive!(e::ExportEnv, id)
    parent, label = e.parts[id]
    if parent == get(e.parts, (Int32(1), "Int"), 0)
        e.intnative[id] = Symbol(label)
        e.intctors = (e.parts[(parent, "ofNat")], e.parts[(parent, "negSucc")])
    elseif parent == 1
        # The certified digest covers the checked `Decidable` family. Its
        # constructors are either `[isFalse, isTrue]` or `[intro]`.
        decidable = e.parts[(Int32(1), "Decidable")]
        ctors = e.families[decidable][3]
        e.ite = length(ctors) == 1 ? (id, only(ctors), Int32(0)) : (id, ctors[1], ctors[2])
        if e.alpha
            e.itehead = e.ite[1]
        end
    else
        e.native[id] = Symbol(label)
    end
end

function matchprimitive!(e::ExportEnv, kind, d)
    id = kind == "inductive" ? name(e, first(d["types"])["name"]) : name(e, declname(d))
    return matchprimitive!(e, kind, d, id)
end
function matchprimitive!(e::ExportEnv, kind::AbstractString, d::ConstantFields)
    return matchprimitive!(e, kind, d, name(e, d.name))
end
function matchprimitive!(e::ExportEnv, kind, d, id)
    path = primitivepath(e, id)
    if isnothing(path)
        return
    end
    members = groupnames(e, kind, d)
    signature = try
        fingerprint(e, kind, d, members)
    catch ex
        if !(ex isa UnmatchedPrimitive)
            rethrow()
        end
        return
    end
    for m in members
        e.fingerprints[m] = signature
    end
    return acceptprimitive!(e, id, path, signature)
end
# Enable the primitive when its fingerprint is among those accepted for `path`.
function acceptprimitive!(e::ExportEnv, id, path, signature)
    accepted = get(primitive_operations, path, nothing)
    if isnothing(accepted)
        return
    end
    if signature in accepted
        enableprimitive!(e, id)
    end
end
