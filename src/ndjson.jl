function nat(x)::Int32
    if !(x isa Integer && !(x isa Bool) && 0 <= x < typemax(Int32))
        reject("invalid index")
    end
    return Int32(x)
end
function ref(table, ids, x)::Int32
    key = nat(x)
    if key >= ids.firstgap
        i = get(ids.sparse, key, Int32(0))
        if !(i != 0)
            reject("unknown export ID $key")
        end
        return i
    end
    i = key + Int32(1)
    if !(i <= length(table))
        reject("out-of-range reference $key")
    end
    return i
end
function name(e::ExportEnv, x)
    return e.names[ref(e.names, e.nameids, x)]
end
function level(e::ExportEnv, x)
    return e.levels[ref(e.levels, e.levelids, x)]
end
function term(e::ExportEnv, x)
    return ref(e.nodes, e.termids, x)
end
function names(e::ExportEnv, xs)
    return Int32[name(e, x) for x in xs]
end

function appendid!(items, ids, raw, value)
    key = nat(raw)
    if ids.firstgap != typemax(Int32) || key != length(items)
        if ids.firstgap == typemax(Int32)
            ids.firstgap = Int32(length(items))
        end
        if !(key >= ids.firstgap && !haskey(ids.sparse, key))
            reject("duplicate export ID $key")
        end
        ids.sparse[key] = Int32(length(items) + 1)
    end
    return push!(items, value)
end
# After crossing a binder, index 64 becomes index 63. The depth records
# whether that untracked bit could be present.
function underbinder(body::ExprFacts)
    return (body.mask >> 1) | (UInt64(body.support > 64) << 63)
end

# The low two bits of n.packed count prefix uses. Incrementing 0 or 1
# cannot carry into the support bits. Only the importer writes this array.
# Write only the packed field of this validated index in the isbits array.
@inline function recordprefix!(e, f, n)
    if n.tag == App && usecount(n) < 2
        field = Ptr{UInt16}(pointer(e.nodes, f) + fieldoffset(Node, 3))
        unsafe_store!(field, n.packed + UInt16(1))
    end
    return nothing
end

# Positive codes are one-based bound indices. For every other operand, keep
# CLOSED and LEVELDEP in their bit positions in the range -8:-5.
const CACHED_OPERAND = Int32(-8)
@inline function operandcode(n::Node)::Int32
    if n.tag == Bound
        return n.a + Int32(1)
    end
    return CACHED_OPERAND | Int32(n.flags & (CLOSED | LEVELDEP))
end

function applicationnode(e::ExportEnv, fn, arg)
    operand = @inbounds e.nodes[arg]
    code = operandcode(operand)
    f = @inbounds e.nodes[fn]
    recordprefix!(e, fn, f)
    prefix = shortspinelength(f)
    length = min(prefix + 0x01, SPINE_LIMIT)
    return Node(App, length << 3, fn, arg, code)
end

function applicationfacts!(e::ExportEnv, fn, arg)
    f, a = exprfacts(e, fn), exprfacts(e, arg)
    support = max(f.support, a.support)
    mask = f.mask | a.mask
    dependent = f.leveldependent | a.leveldependent
    return pushfacts!(e, ExprFacts(mask, support, dependent))
end

function binderfacts(e::ExportEnv, n)
    domain, body = exprfacts(e, n.a), exprfacts(e, n.b)
    return ExprFacts(
        domain.mask | underbinder(body),
        max(domain.support, body.support - Int32(1)),
        domain.leveldependent | body.leveldependent,
    )
end

function letfacts(e::ExportEnv, n)
    ty, value, body = exprfacts(e, n.a), exprfacts(e, n.b), exprfacts(e, n.c)
    return ExprFacts(
        ty.mask | value.mask | underbinder(body),
        max(ty.support, value.support, body.support - Int32(1)),
        ty.leveldependent | value.leveldependent | body.leveldependent,
    )
end

function nodefacts(e::ExportEnv, n)
    if n.tag in (Lam, Pi)
        return binderfacts(e, n)
    end
    if n.tag == LetTerm
        return letfacts(e, n)
    end
    return leaffacts(e, n)
end

function leaffacts(e::ExportEnv, n)
    depth = Int32(0)
    bits = UInt64(0)
    dependent = false
    if n.tag in (Proj, Annot)
        child = exprfacts(e, n.tag == Proj ? n.c : n.a)
        depth, bits, dependent = child.support, child.mask, child.leveldependent
    elseif n.tag == Bound
        depth = n.a + Int32(1)
        bits = UInt64(1) << n.a
    elseif n.tag == ConstTerm
        dependent = any(i -> e.universes.hasparams[i], e.arguments[n.b])
    elseif n.tag == SortTerm
        dependent = e.universes.hasparams[n.a]
    end
    return ExprFacts(bits, depth, dependent)
end

function addnode!(e::ExportEnv, id, n)
    # Reject duplicate IDs before changing the support masks or prefix counts.
    if !compactnewnode(e, Int(nat(id)))
        reject("duplicate export ID $id")
    end
    if n.tag == App
        facts = applicationfacts!(e, n.a, n.b)
        appendid!(e.nodes, e.termids, id, withflags(applicationnode(e, n.a, n.b), facts))
    else
        facts = pushfacts!(e, nodefacts(e, n))
        appendid!(e.nodes, e.termids, id, withflags(n, facts))
    end
    addcopies!(e)
    return nothing
end
function decodeconst(e::ExportEnv, d)
    us = Int32[level(e, x) for x in d["us"]]
    i = levelsid(e, us)
    return Node(ConstTerm, name(e, d["name"]), i)
end

function decodeexpr(e::ExportEnv, r)
    return if haskey(r, "app")
        d = r["app"]
        Node(App, term(e, d["fn"]), term(e, d["arg"]))
    elseif haskey(r, "const")
        decodeconst(e, r["const"])
    elseif haskey(r, "forallE") || haskey(r, "lam")
        pi = haskey(r, "forallE")
        d = r[pi ? "forallE" : "lam"]
        name(e, d["name"])
        Node(pi ? Pi : Lam, term(e, d["type"]), term(e, d["body"]))
    else
        decodeotherexpr(e, r)
    end
end

function decodeliteral(e::ExportEnv, r)
    num = haskey(r, "natVal")
    push!(e.literals, r[num ? "natVal" : "strVal"])
    return Node(num ? NatLit : StrLit, length(e.literals))
end

function decodeotherexpr(e::ExportEnv, r)
    return if haskey(r, "bvar")
        Node(Bound, nat(r["bvar"]))
    elseif haskey(r, "sort")
        Node(SortTerm, level(e, r["sort"]))
    elseif haskey(r, "letE")
        d = r["letE"]
        name(e, d["name"])
        Node(LetTerm, term(e, d["type"]), term(e, d["value"]), term(e, d["body"]))
    elseif haskey(r, "proj")
        d = r["proj"]
        Node(Proj, name(e, d["typeName"]), nat(d["idx"]), term(e, d["struct"]))
    else
        decodeliteralorannotation(e, r)
    end
end

function decodeliteralorannotation(e, r)
    return if haskey(r, "natVal") || haskey(r, "strVal")
        decodeliteral(e, r)
    elseif e.renovation && haskey(r, "byteArrayVal")
        return decodebytes(e, r["byteArrayVal"])
    elseif haskey(r, "mdata")
        Node(Annot, term(e, r["mdata"]["expr"]))
    else
        decline("unknown expression")
    end
end
function addname!(e::ExportEnv, raw, parent, part)
    parentid = name(e, parent)
    id = part isa String ? internname!(e.parts, parentid, part) : internnumber!(e.parts, parentid, part)
    return appendid!(e.names, e.nameids, raw, id)
end
function addlevel!(e::ExportEnv, r)
    u = if haskey(r, "succ")
        universe!(e.universes, LSucc, level(e, r["succ"]))
    elseif haskey(r, "param")
        universe!(e.universes, LParam, name(e, r["param"]))
    else
        mx = haskey(r, "max")
        a, b = r[mx ? "max" : "imax"]
        universe!(e.universes, mx ? LMax : LIMax, level(e, a), level(e, b))
    end
    return appendid!(e.levels, e.levelids, r["il"], u)
end

function addnamerecord!(e::ExportEnv, r)
    numeric = haskey(r, "num")
    d = r[numeric ? "num" : "str"]
    part = numeric ? d["i"]::Int : d["str"]::String
    if numeric && part < 0
        reject("negative name component")
    end
    return addname!(e, r["in"], d["pre"], part)
end

function storekey!(f, e, r)
    return if haskey(r, "ie")
        addnode!(e, r["ie"], decodeexpr(e, r))
    elseif haskey(r, "in")
        addnamerecord!(e, r)
    elseif haskey(r, "il")
        addlevel!(e, r)
    else
        if !(length(r) == 1)
            reject("ambiguous declaration")
        end
        kind = first(keys(r))
        f(e, kind, r[kind])
    end
end

function exportobject(value)
    if !(value isa Dict{String, Any})
        reject("expected a JSON object")
    end
    return value
end

# Rethrow `err` as the verdict of a record at `line`; other exceptions pass
# through unchanged.
function located(err, line::Int)
    if err isa Verdict
        return Verdict(err.code, "line $line: $(err.message)")
    end
    if err isa Union{KeyError, ArgumentError, TypeError, InexactError, BoundsError}
        return Verdict(1, "line $line: malformed export ($(sprint(showerror, err)))")
    end
    return err
end

# Records the compact matchers decline, decoded generically from a copy.
@noinline function slowrecord!(f::F, e::ExportEnv, buf::Vector{UInt8}, p::Int, line::Int)::Int where {F}
    stop = findnewline(buf, p)
    try
        if !GC.@preserve(buf, fastdeclaration!(f, e, pointer(buf), p))
            text = GC.@preserve buf unsafe_string(pointer(buf, p), stop - p)
            storekey!(f, e, exportobject(readjson(text)))
        end
    catch err
        converted = located(err, line)
        converted === err ? rethrow() : throw(converted)
    end
    return stop + 1
end

# Import the complete records buf[1:last], where buf[last] is a newline, and
# return the number of the last line. The buffer must be readable for 64
# bytes past `last`, which no matcher accepts as part of a record.
function importblock!(f::F, e::ExportEnv, buf::Vector{UInt8}, last::Int, line::Int)::Int where {F}
    base = pointer(buf)
    p = 1
    GC.@preserve buf while p <= last
        q, n = fastrun!(e, base, p, last)
        p = q
        line += n
        if p > last
            break
        end
        line += 1
        q = fastrecord!(e, base, p)
        p = q != 0 ? q : slowrecord!(f, e, buf, p, line)
    end
    return line
end

const BLOCK = 1 << 20
const BLOCK_PAD = 64

# Read into buf[have+1:end-BLOCK_PAD] and return the byte count, zero at the end.
function fillblock!(io::IO, buf::Vector{UInt8}, have::Int)::Int
    room = length(buf) - BLOCK_PAD - have
    return GC.@preserve buf begin
        readbytes!(io, unsafe_wrap(Vector{UInt8}, pointer(buf, have + 1), room), room)
    end
end

# The position of the first newline at or after `start`, or zero.
function findnewline(buf::Vector{UInt8}, start::Int)::Int
    return GC.@preserve buf begin
        ptr = pointer(buf, start)
        found = ccall(:memchr, Ptr{UInt8}, (Ptr{UInt8}, Cint, Csize_t), ptr, 10, length(buf) - start + 1)
        found == C_NULL ? 0 : start + Int(found - ptr)
    end
end
# The position of the last newline in buf[1:total], or zero.
function lastnewline(buf::Vector{UInt8}, total::Int)::Int
    while (total > 0 && @inbounds(buf[total]) != 0x0a)
        total -= 1
    end
    return total
end

function finishblocks!(f::F, e::ExportEnv, buf::Vector{UInt8}, have::Int, line::Int) where {F}
    if have > 0
        buf[have + 1] = 0x0a
        importblock!(f, e, buf, have + 1, line)
    end
    return nothing
end

function shifttail!(buf::Vector{UInt8}, last::Int, have::Int)
    if have > 0 && last != 0
        GC.@preserve buf unsafe_copyto!(pointer(buf), pointer(buf, last + 1), have)
    end
    return nothing
end

function growblock!(buf::Vector{UInt8}, have::Int)
    if have == length(buf) - BLOCK_PAD
        resize!(buf, 2 * length(buf) - BLOCK_PAD)
    end
    return nothing
end

# Records can cross blocks and a record can exceed a block: the bytes after the
# last newline move to the front, and the buffer grows when it holds no newline.
function importblocks!(f::F, e::ExportEnv, io::IO, line::Int) where {F}
    buf = Vector{UInt8}(undef, BLOCK + BLOCK_PAD)
    have = 0
    return while true
        growblock!(buf, have)
        got = fillblock!(io, buf, have)
        if got == 0
            finishblocks!(f, e, buf, have, line)
            return
        end
        total = have + got
        last = lastnewline(buf, total)
        if last != 0
            line = importblock!(f, e, buf, last, line)
        end
        have = total - last
        shifttail!(buf, last, have)
    end
end

function readheader!(io::IO)
    return try
        header = exportobject(readjson(readline(io)))
        meta = exportobject(header["meta"])
        format = exportobject(meta["format"])
        if format["version"] == "3.2.0"
            return true
        elseif format["version"] != "3.1.0"
            decline("unsupported export version")
        end
        false
    catch err
        converted = located(err, 1)
        converted === err ? rethrow() : throw(converted)
    end
end

# Reserve the name pool from the file size; typical exports spend about one
# name record per 1.6 KiB. The cap bounds memory on large files.
function reservenames!(p::NamePool, size::Integer)
    n = clamp(size ÷ 1600, 0, 1 << 22)
    if n == 0
        return nothing
    end
    sizehint!(p.parents, n + 1)
    sizehint!(p.labels, n + 1)
    sizehint!(p.lengths, n + 1)
    if 10 * n + 64 > length(p.bytes)
        resize!(p.bytes, 10 * n + 64)
    end
    cap = nextpow(2, 2 * n + 1)
    if cap > length(p.slots)
        p.slots = zeros(UInt64, cap)
    end
    return nothing
end
function exportsize(io::IO)
    if io isa IOStream
        info = stat(io)
        return isfile(info) ? info.size - position(io) : 0
    elseif io isa IOBuffer
        return bytesavailable(io)
    end
    return 0
end

function readexport(f::F, io::IO) where {F}
    size = exportsize(io)
    e = ExportEnv()
    if eof(io)
        reject("empty export")
    end
    e.renovation = readheader!(io)
    reservenames!(e.parts, size)
    importblocks!(f, e, io, 1)
    if !(isempty(e.deferred))
        decline(e.deferred)
    end
    return e
end

function decodebytes(e, hex)
    if !(hex isa String && iseven(sizeof(hex)))
        reject("invalid byte array literal")
    end
    if !all(lowerhex, hex)
        reject("invalid byte array digit")
    end
    push!(e.literals, String(hex2bytes(hex)))
    return Node(BytesLit, length(e.literals))
end

lowerhex(c) = ('0' <= c <= '9' || 'a' <= c <= 'f')
