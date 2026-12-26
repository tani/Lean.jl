# Declaration checking. Ordinary declarations only extend the environment,
# so semantic caches persist across them until they grow large. Inductive
# and quotient groups install reduction rules. Their scratch store and
# tables are isolated from durable evaluation and emptied after each group.

# Steps one declaration may take before the checker declines it.
const DECLARATION_FUEL = 400_000_000
# A declaration that takes more steps than this first tries shortcuts that cost cheap ones more than they save.
const FIRST_STEPS = 2_000_000
# Probes started with less credit than this use those shortcuts right away.
const SMALL_CREDIT = FIRST_STEPS - 100_000
# Bytes of values, environments and arguments kept across declarations. Mathlib then peaks near 12 GiB,
# which leaves room on a machine with 16 GB.
const STORE_BUDGET = 4096 << 20

function livebytes(e::ExportEnv)::Int
    args = (e.args + sizeof(Value) * e.nargs) - Ptr{Value}(e.argspace.base)
    return Int(e.count - e.base) * REC_BYTES + Int(e.nenvs - e.base) * ENV_BYTES + args % Int
end
function enterexpensive!(e::ExportEnv)::Nothing
    e.expensive = true
    e.itehead = e.ite[1]
    e.fuel = DECLARATION_FUEL - FIRST_STEPS
    return nothing
end

# Intern a list of parameters, copying it when it is new.
function enterparams!(e::ExportEnv, params::Vector{Int32})
    id = internlist!(e.parameterlists, e.parameterlistsbyid, params)
    e.params = e.parameterlistsbyid[id]
    e.paramsid = id
    return nothing
end
# At a declaration boundary no semantic handle survives.
function startdeclaration!(e::ExportEnv)
    addcopies!(e)
    if livebytes(e) > STORE_BUDGET
        emptystore!(e)
    elseif e.count - e.base > WIDENING_COUNT && capacity(e.open) == DURABLE_SIZES.open
        widencaches!(e)
    end
    e.fuel = FIRST_STEPS
    e.expensive = false
    e.itehead = 0
    e.itecredit = ITE_CREDIT
    e.probefuel = -1
    e.depth = 0
    truncate!(e.stack, 0)
    truncate!(e.exprstack, 0)
    return nothing
end
function checkdecl!(e::ExportEnv, kind, data)
    startdeclaration!(e)
    if kind in ("inductive", "quot")
        return withscratch(installgroup!, e, kind, data)
    end
    if !(kind in ("def", "thm", "axiom", "opaque"))
        decline("unsupported declaration: $kind")
    end
    return checkconstant!(e, kind, data)
end
# Compact records structurally guarantee a safe constant of their kind.
function checkdecl!(e::ExportEnv, kind::AbstractString, data::ConstantFields)
    startdeclaration!(e)
    return checkconstantfields!(e, kind, data)
end
function installgroup!(e::ExportEnv, kind, data)
    return kind == "inductive" ? inductive!(e, data) : quotient!(e, data)
end
function withscratch(f, e::ExportEnv, args...)
    keepstore!(e.durable, e)
    usestore!(e, e.scratch)
    e.scratching = true
    return try
        f(e, args...)
    finally
        shrinktables!(e, SCRATCH_SIZES)
        emptystore!(e)
        keepstore!(e.scratch, e)
        usestore!(e, e.durable)
        e.scratching = false
    end
end

function inputparams(e::ExportEnv, data::Dict{String, Any})
    return names(e, data["levelParams"])
end
# The parameter names of a compact record, in a buffer valid until the next call.
function inputparams(e::ExportEnv, data::ConstantFields)
    buf = e.parambuf
    empty!(buf)
    for i in 1:(data.nparams)
        push!(buf, name(e, data.params[i]))
    end
    return buf
end
function declname(data)
    return data["name"]
end
function declname(data::ConstantFields)
    return data.name
end
function decltype(data)
    return data["type"]
end
function decltype(data::ConstantFields)
    return data.type
end
function declvalue(data)
    return data["value"]
end
function declvalue(data::ConstantFields)
    return data.value
end

# Unsafe and partial declarations are not checked. Their names are recorded so that safe declarations
# using them are rejected, and the export is declined at its end unless a rejection comes first.
function unsafedecl(::Any, ::Any)
    return false
end
function unsafedecl(kind, data::AbstractDict)
    if !(kind in ("def", "thm", "axiom", "opaque"))
        return false
    end
    return get(data, "isUnsafe", false) != false || get(data, "safety", "safe") != "safe"
end
# Whether a constant of this name was already declared, safely or not.
function taken(e::ExportEnv, id::Integer)
    return haskey(e.declarations, id) || id in e.unsafenames
end
function deferunsafe!(e::ExportEnv, data)
    id = freshname(e, data)
    push!(e.unsafenames, id)
    e.deferred = "unsafe or partial declaration"
    return nothing
end
function checkconstant!(e::ExportEnv, kind, data)
    return checkconstantfields!(e, kind, data)
end
function freshname(e::ExportEnv, data)
    id = name(e, declname(data))
    if taken(e, id)
        reject("duplicate declaration")
    end
    return id
end
# Reject a constant that is missing, noting when it belongs to an unsafe declaration.
function undeclared(e::ExportEnv, id::Int32)
    if id in e.unsafenames
        reject("safe declaration uses unsafe or partial constant $id")
    end
    return reject("undeclared constant $id")
end
function entercheckedparams!(e::ExportEnv, data)
    params = inputparams(e, data)
    if !(allunique(params) && !(1 in params))
        reject("invalid universe parameters")
    end
    return enterparams!(e, params)
end
function checkconstantfields!(e::ExportEnv, kind, data)
    id = freshname(e, data)
    entercheckedparams!(e, data)
    ty = term(e, decltype(data))
    body = kind == "axiom" ? Int32(0) : term(e, declvalue(data))
    validateconstant!(e, kind, ty, body)
    # The legacy kernel unfolds theorem bodies; the renovated kernel treats
    # them as opaque. Both kernels still validate the proof before registration.
    unfold = kind == "def" || (!e.renovation && kind == "thm")
    e.declarations[id] = Declaration(e.paramsid, ty, unfold ? body : Int32(0), hintheight(data))
    if kind == "def"
        certifyop!(e, id)
    end
    return nothing
end
# Successful checks depend on immutable syntax and the exact universe
# parameter list. The registration, safety and primitive checks still run.
function validateconstant!(e, kind, ty, body)
    tag = kind == "thm" ? Int32(1) : kind == "def" ? Int32(2) : Int32(3)
    x = OpenSlot(nodeword(ty, body), nodeword(e.paramsid, tag), 0, 1)
    slot = openslot(e.validated, x.key, x.lo, x.hi)
    if unsafe_load(slot) === x
        return nothing
    end
    foreach(id -> rooted(e, id, EMPTY), body == 0 ? (ty,) : (ty, body))
    level = sortof(e, ty, EMPTY, IDSUB, true)
    if kind == "thm" && !ueq(e.universes, level, ZERO)
        reject("theorem type is not a proposition")
    end
    if body != 0
        checkvalue(e, body, ty)
        unsafe_store!(slot, x)
    end
    return nothing
end
# Matching lambda and Pi domains were already checked with the declaration
# type. Check their bodies under the same canonical locals.
function checkvalue(e::ExportEnv, body::Int32, ty::Int32)
    depth = e.depth
    checkvaluein(e, body, ty)
    e.depth = depth
    return nothing
end
function checkvaluein(e::ExportEnv, body::Int32, ty::Int32)
    env = EMPTY
    while true
        b, t = e.nodes[body], e.nodes[ty]
        if !(b.tag == Lam && t.tag == Pi && b.a == t.a)
            break
        end
        tick!(e)
        dom = evaluate(e, b.a, env, IDSUB)
        env = pushenv(e, env, openbinder!(e, dom))
        body, ty = b.b, t.b
    end
    actual = infer(e, body, env, IDSUB, true)
    if !defeq(e, actual, evaluate(e, ty, env, IDSUB))
        reject("type mismatch at expression $(body - 1)")
    end
    return nothing
end
function hintheight(data)::Int
    hint = get(data, "hints", "opaque")
    if hint isa AbstractDict
        return Int(nat(hint["regular"])) + 1
    end
    return hint == "abbrev" ? typemax(Int) : 0
end
hintheight(data::ConstantFields)::Int = data.hint

# Deep terms recurse deeply; run the checker on a task with a large stack.
const CHECKER_STACK = 1 << 30
function onlargestack(f)
    task = Task(f, CHECKER_STACK)
    schedule(task)
    return try
        fetch(task)
    catch err
        if !(err isa TaskFailedException)
            rethrow()
        end
        cause = err.task.exception
        if cause isa StackOverflowError
            decline("stack limit")
        end
        throw(cause)
    end
end
