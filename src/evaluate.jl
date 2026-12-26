# Evaluation to semantic values. Arguments are evaluated eagerly. Results are
# kept by the first copy of an expression, the universe substitution and what
# its variables stand for, see `OpenSlot`.

# A lexical scope for callers that evaluate whole declarations.
# Substitutions are passed by identifier; 1 is the identity.
struct Scope
    env::Env
    sub::Int32
end
const IDSUB = Int32(1)
function scope(e::ExportEnv, params::Int32, levels::Int32)
    return Scope(EMPTY, substitution(e, params, levels))
end
evaluate(e::ExportEnv, id::Integer, s::Scope)::Value = @evaluate(e, rooted(e, id, s.env), s.env, s.sub)
# An expression that enters the checker. It must be closed, see `EnvRec`.
function rooted(e::ExportEnv, id::Integer, env::Env)::Int32
    if isempty(env) && !isclosed(termnode(e, id))
        reject("free de Bruijn index")
    end
    return Int32(id)
end

# The interned identifier of a universe argument list. The list is copied
# when first interned, so callers may pass a scratch buffer.
levelsid(e::ExportEnv, levels::Vector{Int32})::Int32 = internlist!(e.argids, e.arguments, levels)
levellist(e::ExportEnv, id::Int32)::Vector{Int32} = @inbounds e.arguments[id]
# Both list identifiers are permanent; a cached identity is as exact as a
# nonidentity substitution and avoids repeatedly inspecting parameter levels.
function substitution(e::ExportEnv, params::Int32, levels::Int32)::Int32
    if params == 1 && levels == 1
        return IDSUB
    end
    known = memoget(e.substitutions, nodeword(params, levels))
    if !(iszero(known))
        return known % Int32
    end
    return newsubstitution(e, params, levels)
end
@noinline function newsubstitution(e::ExportEnv, p::Int32, l::Int32)::Int32
    params = @inbounds e.parameterlistsbyid[p]
    levels = levellist(e, l)
    if !(length(params) == length(levels))
        reject("universe arity mismatch")
    end
    if all(i -> levels[i] == universe!(e.universes, LParam, params[i]), eachindex(params))
        id = IDSUB
    else
        id = Int32(length(e.substs) + 1)
        if id >= INFERRED
            decline("universe substitution limit")
        end
        push!(e.substs, Subst(params, levels))
    end
    memoput!(e.substitutions, nodeword(p, l), UInt64(id))
    return id
end
# Parameters missing from the substitution denote themselves.
function instantiate(u::Universes, id::Int32, sub::Subst)::Int32
    if !(u.hasparams[id])
        return id
    end
    n = u.nodes[id]
    if n.tag == LParam
        i = findfirst(==(n.a), sub.params)
        return isnothing(i) ? id : sub.levels[i]
    end
    a = instantiate(u, n.a, sub)
    b = n.tag == LSucc ? Int32(0) : instantiate(u, n.b, sub)
    return universe!(u, n.tag, a, b)
end
# The interned universe argument list `levels` after substitution.
# Instantiations are memoized: level lists and substitutions are permanent.
function instantiate(e::ExportEnv, levels::Int32, sub::Int32)::Int32
    if sub == IDSUB
        return levels
    end
    known = memoget(e.levelinsts, nodeword(levels, sub))
    if !(iszero(known))
        return known % Int32
    end
    r = instantiatelist(e, levels, sub)
    memoput!(e.levelinsts, nodeword(levels, sub), UInt64(r))
    return r
end
function instantiatelist(e::ExportEnv, levels::Int32, sub::Int32)::Int32
    list = levellist(e, levels)
    if length(list) == 1
        level = instantiate(e.universes, list[1], e.substs[sub])
        return level == list[1] ? levels : internlist!(e.argids, e.arguments, (level,))
    end
    if !(any(l -> e.universes.hasparams[l], list))
        return levels
    end
    s = e.substs[sub]
    buf = e.levelbuf
    empty!(buf)
    for l in list
        push!(buf, instantiate(e.universes, l, s))
    end
    return levelsid(e, buf)
end
# The level `level` after substitution `sub`.
instantiatelevel(e::ExportEnv, level::Int32, sub::Int32)::Int32 =
    sub == IDSUB ? level : instantiate(e.universes, level, e.substs[sub])

mksort(e::ExportEnv, level::Int32)::Value = intern!(e, Rec(KSORT | FLAG_SHUT, level))
function mknat(e::ExportEnv, n::Union{UInt64, BigInt})::Value
    if n isa BigInt
        return n <= typemax(UInt64) ? mknat(e, UInt64(n)) : mkbignat(e, n)
    end
    return intern!(e, Rec(KNAT | FLAG_SHUT, (n >> 32) % Int32, n % Int32))
end
function mkbignat(e::ExportEnv, n::BigInt)::Value
    push!(e.bignats, n)
    return newvalue!(e, Rec(KBIGNAT | FLAG_SHUT, length(e.bignats)))
end
mkconst(e::ExportEnv, name::Int32, levels::Int32)::Value = intern!(e, Rec(KCONST | FLAG_SHUT, name, levels))
function mkconst(e::ExportEnv, name::Integer, levels::Vector{Int32})
    return mkconst(e, Int32(name), levelsid(e, levels))
end
# A fresh local, distinct from every other value.
mkvar(e::ExportEnv, depth::Integer, ty::Value)::Value = newvalue!(e, Rec(KVAR | FLAG_OPEN, depth, ordinal(ty)))
mkstring(e::ExportEnv, literal::Int32)::Value = intern!(e, Rec(KSTR | FLAG_SHUT, literal))

# A projection of a constructor application selects the field directly.
function mkproj(e::ExportEnv, name::Int32, index::Int32, source::Value)::Value
    field = ctorfield(e, name, index, source)
    if !(isnone(field))
        return field
    end
    return intern!(e, Rec(UInt32(KPROJ), name, index, ordinal(source)))
end
function ctorfield(e::ExportEnv, name::Int32, index::Int32, v::Value)::Value
    r = rec(e, v)
    if r.kind != KAPP
        return NONE
    end
    head = rec(e, Value(r.a))
    if head.kind != KCONST
        return NONE
    end
    st = get(e.structures, name, nothing)
    if isnothing(st) || head.a != st.ctor
        return NONE
    end
    i = st.nparams + index + 1
    return i <= r.count ? argument(e, v, i) : NONE
end

# The domain of a binder value, evaluated when it is first needed.
@cycleinline function binderdom(e::ExportEnv, v::Value)::Value
    known = load(Value, recptr(e, v), FIELD_DOMAIN)
    return isnone(known) ? evaldomain!(e, v) : known
end
@noinline function evaldomain!(e::ExportEnv, v::Value)::Value
    r = rec(e, v)
    dom = @evaluate(e, termnode(e, r.a).a, Env(r.c), bindersub(e, v))
    store!(recptr(e, v), dom, FIELD_DOMAIN)
    return dom
end
# The Pi type of lambda expression `id`, or of a lambda value with that expression: its codomain is
# the type of the body.
function lambdatype(e::ExportEnv, id::Int32, env::Env, sub::Int32)::Value
    return internclosure!(e, KBINDER | FLAG_PI | FLAG_TYPED, id, env, sub)
end

@inline substitutionof(n::Node, sub::Int32)::Int32 = leveldependent(n) ? sub : IDSUB

# Constants, sorts and literals; kept out of line with their allocations.
@noinline function evalleaf(e::ExportEnv, n::Node, sub::Int32)::Value
    if n.tag == ConstTerm
        return mkconst(e, n.a, instantiate(e, n.b, sub))
    end
    if n.tag == SortTerm
        return mksort(e, instantiatelevel(e, n.a, sub))
    end
    if n.tag == NatLit
        return mknat(e, natliteral(e, n.a))
    end
    if n.tag == StrLit
        return mkstring(e, n.a)
    end
    if n.tag == BytesLit
        return bytearrayvalue(e, codeunits(e.literals[n.a]))
    end
    return decline("evaluation of $(n.tag)")
end
function natliteral(e::ExportEnv, i::Int32)::Union{UInt64, BigInt}
    known = get(e.numbers, i, nothing)
    if !(isnothing(known))
        return known
    end
    str = e.literals[i]
    if !(!isempty(str) && all(c -> '0' <= c <= '9', str))
        reject("invalid natural literal")
    end
    small = ncodeunits(str) <= 20 ? tryparse(UInt64, str) : nothing
    return e.numbers[i] = isnothing(small) ? parse(BigInt, str) : small
end
# The importer has classified the operand and copied its two scope bits.
# A cache hit needs only the parent node, even for level-dependent terms.
@cycleinline function evalarg(e, n, env, sub)
    if n.c > 0
        return envget(e, env, n.c - Int32(1))
    end
    s = iszero(n.c & LEVELDEP) ? IDSUB : sub
    return iszero(n.c & CLOSED) ? @evalopen(e, n.b, env, s) : @evalclosed(e, n.b, s)
end
# `ite α c h t f` of the validated prelude `ite` evaluates only the branch its instance selects,
# when the instance reduces to a constructor within a small budget. NONE means evaluate normally.
const ITE_PROBE = 128
# In large `decide` proofs many probes fail, and the others cost more than they save. So a failure costs
# credit, and a declaration without credit skips probes. A success earns some, and so does a skipped probe:
# nested conditionals take exponential time if none is ever probed.
const ITE_CREDIT = 1 << 13
const ITE_FAILED = 128
const ITE_CHOSEN = 4
@noinline function evalite(e::ExportEnv, n::Node, env::Env, sub::Int32)::Value
    elsenode = n
    thennode = termnode(e, elsenode.a)
    instnode = termnode(e, thennode.a)
    condnode = termnode(e, instnode.a)
    typenode = termnode(e, condnode.a)
    head = termnode(e, typenode.a)
    if !(head.tag == ConstTerm && head.a == e.ite[1])
        return NONE
    end
    w = iteinstance(e, @evalarg(e, instnode, env, sub))
    choice = itechoice(e, w)
    if choice > 0
        return @evalarg(e, thennode, env, sub)
    end
    if choice < 0
        return @evalarg(e, elsenode, env, sub)
    end
    return NONE
end

# The constructor of a certified Decidable value, which carries two arguments.
function iteflagged(e::ExportEnv, value::Value, name::Int32, no::Int32, yes::Int32)::Int
    if !(nargs(e, value) == 2)
        return 0
    end
    return name == yes ? 1 : name == no ? -1 : 0
end
# The choice made by the Bool decision of an older-style Decidable instance.
function itedecided(e::ExportEnv, instance::Value)::Int
    decision = iteinstance(e, instance)
    if isnone(decision)
        return 0
    end
    if !(isconst(e, decision))
        return 0
    end
    name = constname(e, decision)
    return name == e.bools[3] ? 1 : name == e.bools[2] ? -1 : 0
end
# Older releases have two Decidable constructors. In newer releases the
# certified constructor carries a Bool decision and a proof of reflection.
function itechoice(e::ExportEnv, value::Value)::Int
    if isnone(value) || !(isapp(e, value))
        return 0
    end
    head = apphead(e, value)
    if !(isconst(e, head))
        return 0
    end
    name = constname(e, head)
    _, no, yes = e.ite
    if !iszero(yes)
        return iteflagged(e, value, name, no, yes)
    end
    if !(name == no && nargs(e, value) == 3)
        return 0
    end
    return itedecided(e, argument(e, value, 2))
end

# A zero first handle distinguishes an instance probe from a congruence probe.
function iteinstance(e::ExportEnv, value::Value)::Value
    if hasmemo(e, value)
        known = getwhnf(e, value)
        if !(isnone(known))
            return known
        end
    else
        return value
    end
    return iteinstanceprobe(e, value)
end
function iteinstanceprobe(e::ExportEnv, value::Value)::Value
    key = PairKey(NONE, value)
    if e.itecredit <= 0
        e.itecredit += 1
        return NONE
    elseif fetchflag(e.failures, key) >= 0
        return NONE
    end
    fuel = e.fuel
    result = boundedwhnf(e, value, ITE_PROBE; optional = true)
    e.itecredit += isnone(result) ? -ITE_FAILED : ITE_CHOSEN
    if isnone(result) && fuel > ITE_PROBE
        storeflag!(e.failures, key, true)
    end
    return result
end
# The selected branch of a validated `ite` spine in an expensive declaration, or NONE.
@noinline function evaliteshortcut(e::ExportEnv, n::Node, env::Env, sub::Int32)::Value
    if !e.nomemo && !e.scratching
        return evalite(e, n, env, sub)
    end
    return NONE
end
# Evaluate the arguments of the spine from outermost to innermost into the pool slots above `first`,
# returning the head's expression and its node.
@cycleinline function evalspineargs!(e::ExportEnv, id::Int32, env::Env, sub::Int32, first::Ptr{Value}, p::Ptr{Value})
    while p > first
        n = termnode(e, id)
        id = n.a
        x = @evalarg(e, n, env, sub)
        p -= sizeof(Value)
        unsafe_store!(p, x)
    end
    return id, termnode(e, id)
end
# Evaluate the arguments into the argument pool, where a neutral application can keep them.
@cycleinline function evalspinerun(e::ExportEnv, id::Int32, n::Node, env::Env, sub::Int32, len)::Value
    k = len < SPINE_LIMIT ? Int(len) : longspinelength(e, n)
    base = pushargs!(e, k)
    first = e.args + sizeof(Value) * base
    id, n = evalspineargs!(e, id, env, sub, first, first + sizeof(Value) * k)
    if n.tag == ConstTerm
        return internpooled!(e, @evalclosed(e, id, substitutionof(n, sub)), base, k)
    end
    f = @evaluate(e, id, env, sub, n)
    if !isbinder(e, f) && !isapp(e, f)
        return internpooled!(e, neutral(e, f), base, k)
    end
    v = apply(e, f, first, k)
    dropargs!(e, base, k)
    return v
end
# Keep one or two arguments of a constant off the pool. Other heads may consume several at once.
@cycleinline function evalone(e, n, env, sub)
    x = @evalarg(e, n, env, sub)
    head = termnode(e, n.a)
    if head.tag == ConstTerm
        return constspine(e, @evalclosed(e, n.a, substitutionof(head, sub)), (x,))
    end
    return applyval(e, @evaluate(e, n.a, env, sub, head), x)
end
@cycleinline function evalpair(e, n, env, sub)
    inner = termnode(e, n.a)
    head = termnode(e, inner.a)
    if head.tag != ConstTerm
        return NONE
    end
    y = @evalarg(e, n, env, sub)
    x = @evalarg(e, inner, env, sub)
    return constspine(e, @evalclosed(e, inner.a, substitutionof(head, sub)), (x, y))
end
# Evaluate the arguments outermost first, each into its source position.
@cycleinline function evalspine(e::ExportEnv, id::Int32, n::Node, env::Env, sub::Int32)::Value
    len = shortspinelength(n)
    if len == 1
        return @evalone(e, n, env, sub)
    elseif len == 2
        r = @evalpair(e, n, env, sub)
        if !(isnone(r))
            return r
        end
    elseif len == 5 && e.itehead != 0
        r = evaliteshortcut(e, n, env, sub)
        if !(isnone(r))
            return r
        end
    end
    return @evalspinerun(e, id, n, env, sub, len)
end
# Any expression but a bound variable or an application. `sub` is the identity if it is ignored.
@noinline function evalother(e::ExportEnv, id::Int32, env::Env, sub::Int32)::Value
    n = termnode(e, id)
    if n.tag == Lam
        return internclosure!(e, UInt32(KBINDER), id, env, sub)
    elseif n.tag == Pi
        return internclosure!(e, KBINDER | FLAG_PI, id, env, sub)
    elseif n.tag == Proj
        return mkproj(e, n.a, n.b, @evaluate(e, n.c, env, sub))
    elseif n.tag == LetTerm
        value = readszero(termnode(e, n.c)) ? @evaluate(e, n.b, env, sub) : UNUSED
        return @evaluate(e, n.c, pushenv(e, env, value), sub)
    elseif n.tag == Annot
        return @evaluate(e, n.a, env, sub)
    end
    return evalleaf(e, n, sub)
end
@cycleinline function evalstep(e::ExportEnv, id::Int32, env::Env, sub::Int32)::Value
    tick!(e)
    n = termnode(e, id)
    return n.tag == App ? @evalspine(e, id, n, env, sub) : evalother(e, id, env, sub)
end
@noinline function evalclosedmiss(e::ExportEnv, id::Int32, sub::Int32, key::UInt64)::Value
    v = @evalstep(e, id, EMPTY, sub)
    storekey!(e.closed, key, word(v))
    return v
end
# `slot` is where the result belongs, with the values `lo` and `hi` under `key`.
@noinline function evalopenmiss(
        e::ExportEnv, id::Int32, env::Env, sub::Int32, slot::Ptr{OpenSlot},
        lo::UInt64, hi::UInt64, key::UInt64
    )::Value
    v = @evalstep(e, id, env, sub)
    unsafe_store!(slot, OpenSlot(key, lo, hi, word(v)))
    return v
end
@noinline function evalwidemiss(
        e::ExportEnv, id::Int32, env::Env, sub::Int32, key::UInt64, hint::UInt64
    )::Value
    v = @evalstep(e, id, env, sub)
    recordwide!(e, key, hint, id, env, v)
    return v
end
@noinline function evalwide(e::ExportEnv, id::Int32, env::Env, sub::Int32)::Value
    key = evalkey(e, id, sub)
    hint = widehintof(e, id, env)
    known = recallwide(e, key, hint, id, env)
    return isnone(known) ? evalwidemiss(e, id, env, sub, key, hint) : known
end

@noinline function longspinelength(e::ExportEnv, n::Node)::Int
    k = 0
    while n.tag == App
        k += 1
        n = termnode(e, n.a)
    end
    return checkcount(k)
end
function checkcount(k::Int)::Int
    return k <= COUNT_LIMIT ? k : decline("application argument limit")
end

# Instantiate a closure with an argument.
@cycleinline function enter(e::ExportEnv, b::Value, arg::Value)::Value
    r = rec(e, b)
    id = termnode(e, r.a).b
    n = termnode(e, id)
    parent = Env(r.c)
    if !r.typed && n.tag == Bound
        return instbound(e, n.a, parent, arg)
    end
    env = isclosed(n) ? EMPTY : pushenv(e, parent, readszero(n) ? arg : UNUSED)
    sub = bindersub(e, b)
    return r.typed ? infer(e, id, env, sub, false) : @evaluate(e, id, env, sub, n)
end
instbound(e::ExportEnv, i::Int32, env::Env, arg::Value)::Value = iszero(i) ? arg : envget(e, env, i - Int32(1))
# The body expression of a binder value.
binderbody(e::ExportEnv, v::Value)::Int32 = termnode(e, rec(e, v).a).b
readsarg(e::ExportEnv, v::Value)::Bool = readszero(termnode(e, binderbody(e, v)))
@noinline function instfirst(e::ExportEnv, p::Value, arg::Value)::Value
    if rec(e, p).typed
        return @enter(e, p, arg)
    end
    if !readsarg(e, p)
        return setcore!(e, p, @enter(e, p, UNUSED))
    end
    setcore!(e, p, UNUSED)
    return @instdependent(e, p, arg)
end
@noinline function newinst(e::ExportEnv, p::Value, arg::Value, key::UInt64)::Value
    v = @enter(e, p, arg)
    storekey!(e.insts, key, word(v))
    return v
end

# Apply `f` to the `n` arguments at `p`, in the pool or on a stack.
function apply(e::ExportEnv, f::Value, p::Ptr{Value}, n::Int)::Value
    last = p + sizeof(Value) * n
    while p < last
        r = rec(e, f)
        if r.kind != KBINDER || r.pi
            return extendspine(e, neutral(e, f), r, p, (last - p) ÷ sizeof(Value) % Int)
        end
        f, p = betarun(e, f, r, p, last)
    end
    return f
end
# `f`, unless applying it is an error.
@inline function neutral(e::ExportEnv, f::Value)::Value
    if !(kind(e, f) in (KAPP, KCONST, KVAR, KPROJ))
        reject("application of a non-function")
    end
    return f
end
# Bind nested lambdas at once and evaluate only the innermost body.
@inline function betarun(e::ExportEnv, f::Value, r::Rec, p::Ptr{Value}, last::Ptr{Value})
    env, sub, id = Env(r.c), bindersub(e, f), termnode(e, r.a).b
    while true
        n = termnode(e, id)
        x = unsafe_load(p)
        p += sizeof(Value)
        if n.tag == Bound
            return instbound(e, n.a, env, x), p
        end
        env = isclosed(n) ? EMPTY : pushenv(e, env, readszero(n) ? x : UNUSED)
        if p == last || n.tag != Lam
            return @evaluate(e, id, env, sub, n), p
        end
        id = n.b
    end
    return
end
# Apply `f` to the arguments of the spine `v`.
applyspine(e::ExportEnv, f::Value, v::Value)::Value = apply(e, f, arguments(e, v))
apply(e::ExportEnv, f::Value, xs::Span)::Value = apply(e, f, xs.ptr, xs.length)
# Apply `f` to values held elsewhere, pushing them onto the stack first.
function apply(e::ExportEnv, f::Value, xs::Union{Tuple, AbstractVector{Value}})::Value
    base = length(e.stack)
    for x in xs
        push!(e.stack, x)
    end
    result = apply(e, f, above(e.stack, base))
    truncate!(e.stack, base)
    return result
end
function applyval(e::ExportEnv, f::Value, x::Value)::Value
    r = rec(e, f)
    if r.kind == KCONST
        return constspine(e, f, (x,))
    elseif r.kind == KBINDER && !r.pi
        return enter(e, f, x)
    end
    return apply(e, f, (x,))
end

# Neutral applications are interned by head and arguments. The hash runs over the head and then the
# arguments, so an application extends the hash of its prefix.
@inline spineseed(f::Value)::UInt32 = crcstep(UInt32(0), ordinal(f) % UInt32)
@inline function spinehash(h::UInt32, p::Ptr{Value}, n::Int)::UInt32
    while n >= 2
        h = crcstep(h, load(UInt64, p))
        p += 2 * sizeof(Value)
        n -= 2
    end
    return n == 1 ? crcstep(h, load(UInt32, p)) : h
end
@inline function samespan(p::Ptr{Value}, q::Ptr{Value}, n::Int)::Bool
    while n >= 2
        if load(UInt64, p) != load(UInt64, q)
            return false
        end
        p, q, n = p + 2 * sizeof(Value), q + 2 * sizeof(Value), n - 2
    end
    return n == 0 || load(UInt32, p) == load(UInt32, q)
end

# One or two arguments packed into a word, or a span with a prefix taken from another spine.
struct Packed{N}
    bits::UInt64
end
Packed(xs::Tuple{Value}) = Packed{1}(word(xs[1]))
Packed(xs::NTuple{2, Value}) = Packed{2}(word(xs[1]) | word(xs[2]) << 32)
struct Extended
    prefix::Span
    rest::Span
end
@inline packedhash(h::UInt32, x::Packed{1}) = crcstep(h, x.bits % UInt32)
@inline packedhash(h::UInt32, x::Packed{2}) = crcstep(h, x.bits)
@inline matchesargs(p::Ptr{Value}, x::Packed{1}) = load(UInt32, p) == x.bits % UInt32
@inline matchesargs(p::Ptr{Value}, x::Packed{2}) = load(UInt64, p) == x.bits
@inline matchesargs(p::Ptr{Value}, x::Span) = samespan(p, x.ptr, x.length)
@inline function matchesargs(p::Ptr{Value}, x::Extended)
    return matchesargs(p, x.prefix) && matchesargs(p + sizeof(Value) * x.prefix.length, x.rest)
end
spinetags(n::Int)::UInt32 = UInt32(KAPP) | (n % UInt32) << COUNT_SHIFT
# The application of `f` to these `n` arguments, or NONE and the vacant slot for it.
@inline function findspine(e::ExportEnv, h::UInt32, f::Value, n::Int, args)::Tuple{Value, UInt64}
    want = UInt64(spinetags(n)) | word(f) << 32
    t = e.interned
    i = UInt64(h) & t.mask
    return while true
        s = unsafe_load(slotptr(t, i))
        if iszero(s)
            return NONE, i
        end
        if s % UInt32 == h
            r = rec(e, Value(s >> 32))
            if (UInt64(r.flags & ~OPENNESS) | UInt64(r.a % UInt32) << 32) == want && matchesargs(argptr(e, r), args)
                return Value(s >> 32), i
            end
        end
        i = (i + 1) & t.mask
    end
end
@inline function addspine!(e::ExportEnv, i::UInt64, h::UInt32, f::Value, n::Int, base::Int)::Value
    return addvalue!(e, i, h, Rec(spinetags(n), ordinal(f), base % Int32, h % Int32))
end
# Intern a short constant application, keeping its arguments in registers when it is known.
@inline function constspine(e::ExportEnv, f::Value, xs::NTuple{N, Value})::Value where {N}
    x = Packed(xs)
    h = packedhash(spineseed(f), x)
    v, i = findspine(e, h, f, N, x)
    if !isnone(v)
        return v
    end
    base = pushargs!(e, N)
    store!(e.args, xs, sizeof(Value) * base)
    return addspine!(e, i, h, f, N, base)
end
# Intern the application of a constant, local or projection to the last `n` arguments of the pool.
@inline function internpooled!(e::ExportEnv, f::Value, base::Int, n::Int)::Value
    p = e.args + sizeof(Value) * base
    h = spinehash(spineseed(f), p, n)
    v, i = findspine(e, h, f, n, Span(p, n))
    if !isnone(v)
        dropargs!(e, base, n)
        return v
    end
    return addspine!(e, i, h, f, n, base)
end
# Extend a neutral value by more arguments.
function extendspine(e::ExportEnv, f::Value, r::Rec, p::Ptr{Value}, n::Int)::Value
    isspine = r.kind == KAPP
    head = isspine ? Value(r.a) : f
    prefix = arguments(e, f)
    h = spinehash(isspine ? r.c % UInt32 : spineseed(f), p, n)
    total = checkcount(prefix.length + n)
    v, i = findspine(e, h, head, total, Extended(prefix, Span(p, n)))
    if !isnone(v)
        return v
    end
    base = pushargs!(e, total)
    to = e.args + sizeof(Value) * base
    unsafe_copyto!(to, prefix.ptr, prefix.length)
    unsafe_copyto!(to + sizeof(Value) * prefix.length, p, n)
    return addspine!(e, i, h, head, total, base)
end
