# Evaluation to semantic values. Arguments are evaluated eagerly. Most
# terms are memoized by expression, universe substitution and environment.
# Open applications keep the last result and reuse it in agreeing scopes.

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
evaluate(e::ExportEnv, id::Integer, s::Scope)::Value = @evaluate(e, Int32(id), s.env, s.sub)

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
    key = nodeword(params, levels)
    h = scopehash(key)
    known = memoget(e.substitutions, key, h)
    if !(iszero(known))
        return known % Int32
    end
    return newsubstitution(e, params, levels, key, h)
end
@noinline function newsubstitution(e::ExportEnv, p::Int32, l::Int32, key::UInt64, h::UInt64)::Int32
    params = @inbounds e.parameterlistsbyid[p]
    levels = levellist(e, l)
    if !(length(params) == length(levels))
        reject("universe arity mismatch")
    end
    if all(i -> levels[i] == universe!(e.universes, LParam, params[i]), eachindex(params))
        id = IDSUB
    else
        id = Int32(length(e.substs) + 1)
        push!(e.substs, Subst(params, levels))
    end
    if memoput!(e.substitutions, key, h, UInt64(id))
        growfield!(e, Val(:substitutions))
    end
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
    key = (nodeword(levels, sub), UInt32(0))
    h = keyhash(key)
    known = memoget(e.levelinsts, key, h)
    if !(iszero(known))
        return known % Int32
    end
    r = instantiatelist(e, levels, sub)
    if memoput!(e.levelinsts, key, h, r % UInt32)
        growfield!(e, Val(:levelinsts))
    end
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

function mksort(e::ExportEnv, level::Int32)::Value
    key = UInt64(reinterpret(UInt32, level))
    h = scopehash(key)
    known = getvalue(e, Val(:sorts), key, h)
    if !(isnone(known))
        return known
    end
    return putvalue!(e, Val(:sorts), key, h, newvalue!(e, Rec(KSORT, false, level)))
end
function mknat(e::ExportEnv, n::Union{UInt64, BigInt})::Value
    if n isa BigInt
        return n <= typemax(UInt64) ? mknat(e, UInt64(n)) : mkbignat(e, n)
    end
    h = scopehash(n)
    known = getvalue(e, Val(:nats), n, h)
    if !(isnone(known))
        return known
    end
    r = Rec(KNAT, false, reinterpret(Int32, UInt32(n >> 32)), reinterpret(Int32, UInt32(n & 0xffffffff)))
    return putvalue!(e, Val(:nats), n, h, newvalue!(e, r))
end
function mkbignat(e::ExportEnv, n::BigInt)::Value
    push!(e.store.bignats, n)
    return newvalue!(e, Rec(KBIGNAT, false, length(e.store.bignats)))
end
function mkconst(e::ExportEnv, name::Int32, levels::Int32)::Value
    key = nodeword(name, levels)
    h = scopehash(key)
    known = getvalue(e, Val(:consts), key, h)
    if !(isnone(known))
        return known
    end
    return newconst(e, name, levels, key, h)
end
@noinline newconst(e::ExportEnv, name::Int32, levels::Int32, key::UInt64, h::UInt64)::Value =
    putvalue!(e, Val(:consts), key, h, newvalue!(e, Rec(KCONST, false, name, levels)))
function mkconst(e::ExportEnv, name::Integer, levels::Vector{Int32})
    return mkconst(e, Int32(name), levelsid(e, levels))
end
# A fresh local, distinct from every other value.
mkvar(e::ExportEnv, depth::Integer, ty::Value)::Value = newvalue!(e, Rec(KVAR, true, depth, ordinal(ty)))
mkstring(e::ExportEnv, literal::Int32)::Value = newvalue!(e, Rec(KSTR, false, literal))
function mkbinder(e::ExportEnv, pi::Bool, typed::Bool, body::Int32, dom::Value, env::Env, sub::Int32)::Value
    open = isopen(e, dom) || isopen(e, env)
    return internclosure!(e, Rec(KBINDER, open, pi, typed, body, ordinal(dom), ordinal(env), sub))
end

# A projection of a constructor application selects the field directly.
function mkproj(e::ExportEnv, name::Int32, index::Int32, source::Value)::Value
    field = ctorfield(e, name, index, source)
    if !(isnone(field))
        return field
    end
    key = ProjKey(source, name, index)
    h = keyhash(key)
    known = getvalue(e, Val(:projs), key, h)
    if !(isnone(known))
        return known
    end
    v = newvalue!(e, Rec(KPROJ, isopen(e, source), name, index, ordinal(source)))
    return putvalue!(e, Val(:projs), key, h, v)
end
function ctorfield(e::ExportEnv, name::Int32, index::Int32, v::Value)::Value
    if !(isapp(e, v))
        return NONE
    end
    head = apphead(e, v)
    if !(isconst(e, head))
        return NONE
    end
    st = get(e.structures, name, nothing)
    if isnothing(st)
        return NONE
    end
    if !(constname(e, head) == st.ctor)
        return NONE
    end
    i = st.nparams + index + 1
    return i <= nargs(e, v) ? argument(e, v, i) : NONE
end

@inline function pushenv(e::ExportEnv, env::Env, v::Value)::Env
    known, slot = envlookup(e.tables.envs, e.store.envs, v, env)
    if !(iszero(known))
        return Env(known)
    end
    return newenv(e, env, v, slot)
end
@inline function newenv(e::ExportEnv, env::Env, v::Value, slot::Int)::Env
    tail = isempty(env) ? EMPTY_ENV_REC : envrec(e, env)
    sizeopen = tail.sizeopen + Int32(1)
    if sizeopen >= 0 && isopen(e, v)
        (sizeopen |= typemin(Int32))
    end
    node = newenv!(e, EnvRec(v, env, tail.tail, sizeopen))
    if envinsert!(e.tables.envs, slot, word(node) % UInt32)
        growenvtable!(e)
    end
    return node
end
@noinline function growenvtable!(e::ExportEnv)
    grow!(e.tables.envs, e.rehash, e.store.envs)
    return release!(e.rehash)
end
# Keep only the slots expression `id` reads, so closures that agree on them
# share one environment. Unread slots below the deepest read hold UNUSED.
function trim(e::ExportEnv, env::Env, id::Int32)::Env
    support = nodesupport(@inbounds e.nodes[id])
    if support == 0
        return EMPTY
    end
    if isempty(env)
        reject("free de Bruijn index")
    end
    if support > 64
        return env
    end
    mask = @inbounds e.masks[id]
    if completemask(mask) && envsize(e, env) == support
        return env
    end
    return trimmed(e, env, mask)
end
# A complete mask is one run of ones starting at slot zero, including all 64 bits.
completemask(mask::UInt64)::Bool = iszero(mask & (mask + UInt64(1)))
# `env` restricted to the slots named by `mask`, whose highest bit is the
# deepest slot read. Each suffix is memoized, so siblings share their tails.
function trimmed(e::ExportEnv, env::Env, mask::UInt64)::Env
    node = envrec(e, env)
    if mask <= 1
        return trimlast(e, env, node, mask)
    elseif completemask(mask) && envsize(node) == count_ones(mask)
        return env
    end
    key = TrimKey(env, mask)
    h = keyhash(key)
    known = getenv(e, Val(:trims), key, h)
    if !(isempty(known))
        return known
    end
    if isempty(node.tail)
        reject("free de Bruijn index")
    end
    inner = trimmed(e, node.tail, mask >> 1)
    r = rebuildenv(e, env, node, inner, isodd(mask) ? node.head : UNUSED)
    return putenv!(e, Val(:trims), key, h, r)
end
# A previously trimmed slot may already hold UNUSED. Preserve the original link in either case.
@inline function rebuildenv(e, env, node, tail, head)
    return (tail == node.tail && head == node.head) ? env : pushenv(e, tail, head)
end
# The trimmed environment when the mask has a single remaining slot.
function trimlast(e::ExportEnv, env::Env, node::EnvRec, mask::UInt64)::Env
    if isodd(mask) && isempty(node.tail)
        return env
    end
    return pushenv(e, EMPTY, isodd(mask) ? node.head : UNUSED)
end

# Constant nodes are closed but may depend on the universe substitution.
@inline function evalconsthead(e::ExportEnv, id::Int32, n::Node, sub::Int32)::Value
    s = leveldependent(n) ? sub : IDSUB
    key = nodeword(id, s)
    h = scopehash(key)
    last = memoget(e.tables.heads, key, h)
    if last != 0
        return Value(last)
    end
    return rememberhead!(e, n, s, key, h)
end
@noinline function rememberhead!(e, n, s, key, h)
    tick!(e)
    v = mkconst(e, n.a, instantiate(e, n.b, s))
    scopeput!(e.tables.heads, key, h, word(v))
    return v
end
# The memo key of expression `id` in a scope, and its hash. A closed
# expression ignores the environment; a level-independent one ignores the
# substitution.
function evalkey(n::Node, id::Int32, env::Env, sub::Int32)
    s = leveldependent(n) ? sub : IDSUB
    closed = isclosed(n)
    if !(closed || !isempty(env))
        reject("free de Bruijn index")
    end
    key = closed ? ClosedKey(id, s) : EnvKey(id, s, env)
    return key, keyhash(key)
end
@cycleinline function closure(e::ExportEnv, n::Node, env::Env, sub::Int32, pi::Bool)::Value
    dom = pi ? @evaluate(e, n.a, env, sub) : delayed(e, n.a, env, sub)
    parent = (pi && nodesupport(@inbounds e.nodes[n.b]) <= 1) ? EMPTY : env
    return mkbinder(e, pi, false, n.b, dom, parent, sub)
end

@cycleinline function evalnode(e::ExportEnv, id::Int32, n::Node, env::Env, sub::Int32)::Value
    tick!(e)
    if n.tag == App
        return evalspine(e, id, env, sub)
    end
    if (n.tag == Lam || n.tag == Pi)
        return @closure(e, n, env, sub, n.tag == Pi)
    end
    if n.tag == Proj
        return mkproj(e, n.a, n.b, @evaluate(e, n.c, env, sub))
    end
    if n.tag == LetTerm
        value = readszero(@inbounds e.nodes[n.c]) ? @evaluate(e, n.b, env, sub) : UNUSED
        return @evaluate(e, n.c, pushenv(e, env, value), sub)
    end
    if n.tag == Annot
        return @evaluate(e, n.a, env, sub)
    end
    return evalleaf(e, n, sub)
end
# Open lambdas are cached only in their canonical, trimmed scope. The raw
# lookup in `evaluate` still avoids trimming when that scope is already canonical.
@cycleinline function evallambdatrimmed(e::ExportEnv, id::Int32, n::Node, env::Env, sub::Int32, key::Key, h::UInt64)
    inner = trim(e, env, id)
    if inner != env
        key = EnvKey(id, sub, inner)
        h = keyhash(key)
        known = getvalue(e, Val(:evals), key, h)
        if !(isnone(known))
            return known
        end
    end
    tick!(e)
    return putvalue!(e, Val(:evals), key, h, @closure(e, n, inner, sub, false))
end

# `env` and `sub` are already normalized for this expression's support.
@noinline function evalmiss(e::ExportEnv, id::Int32, env::Env, sub::Int32, key::Key, h::UInt64)::Value
    n = @inbounds e.nodes[id]
    if !(isclosed(n) || !isempty(env))
        reject("free de Bruijn index")
    end
    if !isclosed(n) && n.tag == Lam
        if alphaactive(e)
            return evallambdaalpha(e, id, n, env, sub, key, h)
        end
        return @evallambdatrimmed(e, id, n, env, sub, key, h)
    end
    v = @evalnode(e, id, n, env, sub)
    return putvalue!(e, Val(:evals), key, h, v)
end

@noinline function evallambdaalpha(e::ExportEnv, id::Int32, n::Node, env::Env, sub::Int32, key::Key, h::UInt64)::Value
    known, alphakey, slot = alphalookup(e, id, env, sub, ALPHA_EVAL)
    if !(isnone(known))
        return known
    end
    v = evallambdatrimmed(e, id, n, env, sub, key, h)
    return alpharemember!(e, alphakey, slot, id, env, v)
end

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
# `ite α c h t f` of the validated prelude `ite` evaluates only the branch its instance selects,
# when the instance reduces to a constructor within a small budget. NONE means evaluate normally.
const ITE_PROBE = 128
@inline evalargnode(e::ExportEnv, n::Node, env::Env, sub::Int32)::Value =
    iszero(n.c) ? @evaluate(e, n.b, env, sub) : envget(e, env, n.c - Int32(1))
@noinline function evalite(e::ExportEnv, n::Node, env::Env, sub::Int32)::Value
    elsenode = n
    thennode = @inbounds e.nodes[elsenode.a]
    instnode = @inbounds e.nodes[thennode.a]
    condnode = @inbounds e.nodes[instnode.a]
    typenode = @inbounds e.nodes[condnode.a]
    head = @inbounds e.nodes[typenode.a]
    if !(head.tag == ConstTerm && head.a == e.ite[1])
        return NONE
    end
    w = iteinstance(e, evalargnode(e, instnode, env, sub))
    choice = itechoice(e, w)
    if choice > 0
        return evalargnode(e, thennode, env, sub)
    end
    if choice < 0
        return evalargnode(e, elsenode, env, sub)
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
    elseif !isdelayed(e, value)
        return value
    end
    return iteinstanceprobe(e, value)
end
function iteinstanceprobe(e::ExportEnv, value::Value)::Value
    key = PairKey(NONE, value)
    h = keyhash(key)
    if getflag(e, Val(:failures), key, h) >= 0
        return NONE
    end
    fuel = e.fuel
    result = boundedwhnf(e, value, ITE_PROBE; optional = true)
    if isnone(result) && fuel > ITE_PROBE
        putflag!(e, Val(:failures), key, h, true)
    end
    return result
end
# The selected branch of a validated `ite` spine in an expensive declaration, or NONE.
@noinline function evaliteshortcut(e::ExportEnv, n::Node, env::Env, sub::Int32)::Value
    if !e.nomemo && e.tables !== e.scratch
        return evalite(e, n, env, sub)
    end
    return NONE
end
# Evaluate the spine without its optional shortcut, then apply its head.
@cycleinline function evalspinerun(e::ExportEnv, id::Int32, n::Node, env::Env, sub::Int32, base::Int, len)::Value
    k = len < SPINE_LIMIT ? Int(len) : longspinelength(e, n)
    reserve!(e, Val(:stack), k)
    i = e.stack.top = base + k
    while i > base
        x = iszero(n.c) ? @evaluate(e, n.b, env, sub) : envget(e, env, n.c - Int32(1))
        @inbounds e.stack.items[i] = x
        i -= 1
        id = n.a
        n = @inbounds e.nodes[id]
    end
    result = if n.tag == ConstTerm
        extendspine(e, evalconsthead(e, id, n, sub), nothing, nothing, base + 1, base + k)
    else
        apply(e, @evaluate(e, id, env, sub, n), ONSTACK, base + 1, base + k)
    end
    truncate!(e.stack, base)
    return result
end
# Evaluate the arguments outermost first, each into its source position.
@cycleinline function evalspine(e::ExportEnv, id::Int32, env::Env, sub::Int32)::Value
    base = e.stack.top
    n = @inbounds e.nodes[id]
    len = shortspinelength(n)
    if len == 5 && e.itehead != 0
        r = evaliteshortcut(e, n, env, sub)
        if !(isnone(r))
            return r
        end
    end
    return @evalspinerun(e, id, n, env, sub, base, len)
end

# Reuse the last value if the current scope agrees on every slot the application
# reads. Remember this scope so a repeated visit can skip the agreement check.
function evalopen(e::ExportEnv, id::Int32, env::Env, sub::Int32)::Value
    key = nodeword(id, sub)
    h = scopehash(key)
    last = memoget(table(e, Val(:agrees)), key, h)
    if evalopenagrees(e, id, env, key, h, last)
        return Value(last % UInt32)
    end
    if isempty(env)
        reject("free de Bruijn index")
    end
    v = if alphaactive(e)
        evalopenalpha(e, id, env, sub)
    else
        tick!(e)
        @evalspine(e, id, env, sub)
    end
    scopeput!(table(e, Val(:agrees)), key, h, UInt64(word(env)) << 32 | word(v))
    return v
end

@noinline function longspinelength(e::ExportEnv, n::Node)::Int
    k = 0
    while n.tag == App
        k += 1
        n = @inbounds e.nodes[n.a]
    end
    return k
end
function delayed(e::ExportEnv, id::Int32, env::Env, sub::Int32)::Value
    n = @inbounds e.nodes[id]
    if n.tag in (SortTerm, ConstTerm, Bound)
        return @evaluate(e, id, env, sub)
    end
    return internclosure!(e, Rec(KDELAYED, isopen(e, env), id, 0, ordinal(env), sub))
end
function forcedelayed(e::ExportEnv, v::Value)::Value
    result = getcore(e, v)
    if !(isnone(result))
        return result
    end
    r = rec(e, v)
    return setcore!(e, v, @evaluate(e, r.a, Env(r.c), r.d))
end

# Instantiate a closure with an argument.
@cycleinline function enter(e::ExportEnv, b::Value, arg::Value)::Value
    r = rec(e, b)
    n = @inbounds e.nodes[r.a]
    parent = Env(r.c)
    if !r.typed && n.tag == Bound
        return instbound(e, n.a, parent, arg)
    end
    env = isclosed(n) ? EMPTY : pushenv(e, parent, readszero(n) ? arg : UNUSED)
    return r.typed ? infer(e, r.a, env, r.d, false) : @evaluate(e, r.a, env, r.d, n)
end
instbound(e::ExportEnv, i::Int32, env::Env, arg::Value)::Value = iszero(i) ? arg : envget(e, env, i - Int32(1))
@noinline function instfirst(e::ExportEnv, p::Value, arg::Value)::Value
    r = rec(e, p)
    if r.typed
        return @enter(e, p, arg)
    end
    n = @inbounds e.nodes[r.a]
    if !readszero(n)
        v = isclosed(n) ? @evaluate(e, r.a, EMPTY, r.d) : @enter(e, p, UNUSED)
        return setcore!(e, p, v)
    end
    setcore!(e, p, UNUSED)
    return @instdependent(e, p, arg)
end
@noinline function newinst(e::ExportEnv, p::Value, arg::Value, key::UInt64)::Value
    v = @enter(e, p, arg)
    scopeput!(e.tables.insts, key, scopehash(key), word(v))
    return v
end

# Arguments are read in place, at positions `lo:hi` of the evaluation stack
# or of the store's argument pool. Both only grow while a caller reads them,
# and growth copies the slots in use, so positions survive nested evaluation.
const ONSTACK = false
const INPOOL = true
argsource(e::ExportEnv, pool::Bool)::Memory{Value} = pool ? e.store.args : e.stack.items
argsource(e::ExportEnv, ::Nothing)::Memory{Value} = e.stack.items
argat(e::ExportEnv, pool::Bool, j::Int)::Value = @inbounds argsource(e, pool)[j]

@inline function apply(e::ExportEnv, f::Value, pool::Bool, lo::Int, hi::Int)::Value
    i = lo
    while i <= hi
        r = rec(e, f)
        if r.kind == KBINDER && !r.pi
            f, i = betarun(e, f, r, pool, i, hi)
        elseif r.kind in (KAPP, KCONST, KVAR, KPROJ)
            return extendspine(e, f, r, pool, i, hi)
        else
            reject("application of a non-function")
        end
    end
    return f
end
# Apply `f` to the arguments of the spine `v`.
function applyspine(e::ExportEnv, f::Value, v::Value)::Value
    r = rec(e, v)
    return apply(e, f, INPOOL, Int(r.b) + 1, Int(r.b) + Int(r.c))
end
# Apply `f` to values held elsewhere, pushing them onto the stack first.
function applyvalues(e::ExportEnv, f::Value, xs)::Value
    base = e.stack.top
    for x in xs
        pushstack!(e, Val(:stack), x::Value)
    end
    result = apply(e, f, ONSTACK, base + 1, e.stack.top)
    truncate!(e.stack, base)
    return result
end
@inline function apply(e::ExportEnv, f::Value, args::Union{Tuple, AbstractVector{Value}})
    return applyvalues(e, f, args)
end
function applyval(e::ExportEnv, f::Value, x::Value)
    return applyvalues(e, f, (x,))
end
# The environment inside lambda node `n`: closed bodies need none, and unread arguments are unused.
@inline function lambdaenv(e::ExportEnv, n::Node, env::Env, pool::Bool, i::Int)::Env
    if isclosed(n)
        return EMPTY
    end
    return pushenv(e, env, readszero(n) ? argat(e, pool, i) : UNUSED)
end
# Bind nested lambdas at once and evaluate only the innermost body.
@inline function betarun(e::ExportEnv, f::Value, r::Rec, pool::Bool, i::Int, hi::Int)
    if r.typed
        return enter(e, f, argat(e, pool, i)), i + 1
    end
    body = r.a
    env = Env(r.c)
    while true
        n = @inbounds e.nodes[body]
        if n.tag == Bound
            return instbound(e, n.a, env, argat(e, pool, i)), i + 1
        end
        env = lambdaenv(e, n, env, pool, i)
        i += 1
        if !(i <= hi && n.tag == Lam)
            return @evaluate(e, body, env, r.d, n), i
        end
        body = n.b
    end
    return
end

# Hash consecutive 32-bit argument handles. The word and doubleword CRC
# operations compose identically, including when a prefix ends on an odd slot.
@static if Sys.ARCH === :x86_64
    crcarg(h::UInt32, x::UInt32)::UInt32 = ccall("llvm.x86.sse42.crc32.32.32", llvmcall, UInt32, (UInt32, UInt32), h, x)
elseif Sys.ARCH === :aarch64
    crcarg(h::UInt32, x::UInt32)::UInt32 = ccall("llvm.aarch64.crc32cw", llvmcall, UInt32, (UInt32, UInt32), h, x)
end
@static if Sys.ARCH in (:aarch64, :x86_64)
    @inline function spinehash(h::UInt32, src::Memory{Value}, i::Int, hi::Int)::UInt32
        while i < hi
            pair = word(@inbounds src[i]) | (word(@inbounds src[i + 1]) << 32)
            h = crcstep(h, pair)
            i += 2
        end
        return i == hi ? crcarg(h, word(@inbounds src[i]) % UInt32) : h
    end
else
    function spinehash(h::UInt32, src::Memory{Value}, i::Int, hi::Int)::UInt32
        for j in i:hi
            h = crcstep(h, word(@inbounds src[j]))
        end
        return h
    end
end

# Mix the head before extending its hash with argument handles.
spineseed(f::Value)::UInt32 = (ordinal(f) % UInt32) * UInt32(0x9e3779b9)

# A constant syntax head is closed, unprefixed, and receives stack arguments.
function spineprefix(f::Value, ::Nothing)
    return (f, Int32(0), 0, spineseed(f))
end
function spineprefix(f::Value, r::Rec)
    if r.kind == KAPP
        return (Value(r.a), r.b, Int(r.c), r.d % UInt32)
    end
    return f, Int32(0), 0, spineseed(f)
end
# Extend a neutral value by the arguments at `i:hi`, interning the spine.
@inline function extendspine(
        e::ExportEnv,
        f::Value,
        r::Union{Nothing, Rec},
        pool::Union{Nothing, Bool},
        i::Int,
        hi::Int,
    )::Value
    head, offset, k, seed = spineprefix(f, r)
    src = argsource(e, pool)
    h = spinehash(seed, src, i, hi)
    v, slot = findspine(e, h, head, offset, k, src, i:hi)
    return isnone(v) ? newspine!(e, slot, h, head, r, k, pool, i, hi) : v
end

# Return the matching value or the vacant slot for this hash and argument span.
@inline function findspine(e::ExportEnv, h::UInt32, head, offset, k, src, span::UnitRange{Int})
    slots = e.tables.spines.slots
    mask = e.tables.spines.mask
    slot = (h & mask) % Int + 1
    while true
        s = @inbounds slots[slot]
        if iszero(s)
            return NONE, slot
        end
        v = Value(s >> 32)
        if s % UInt32 == h && samespine(e, v, head, offset, k, src, first(span), last(span))
            return v, slot
        end
        slot = (slot & mask) + 1
    end
    return
end
# Compare the candidate's head and the two contiguous argument ranges.
@inline function samespine(
        e::ExportEnv,
        v::Value,
        head::Value,
        base::Int32,
        k::Int,
        src::Memory{Value},
        i::Int,
        hi::Int,
    )::Bool
    r = rec(e, v)
    if !(r.a == ordinal(head) && r.c == k + hi - i + 1)
        return false
    end
    args = e.store.args
    return sameargs(args, r.b + 1, args, base + 1, k) && sameargs(args, r.b + k + 1, src, i, hi - i + 1)
end
# Compare pairs as raw bits; the 64-bit loads require only Value's 4-byte alignment.
const ARG_PAIR_EQUAL_IR = """
%a = load i64, ptr %0, align 4
%b = load i64, ptr %1, align 4
%eq = icmp eq i64 %a, %b
%result = zext i1 %eq to i8
ret i8 %result
"""
# Whether `n` values from `a` at `ai` equal those from `b` at `bi`.
@inline function sameargs(a, ai::Int, b, bi::Int, n::Int)::Bool
    j = 0
    GC.@preserve a b while j + 1 < n
        pa = pointer(a, ai + j)
        pb = pointer(b, bi + j)
        equal = Base.llvmcall(ARG_PAIR_EQUAL_IR, Bool, Tuple{Ptr{Value}, Ptr{Value}}, pa, pb)
        if !(equal)
            return false
        end
        j += 2
    end
    if j < n && (@inbounds a[ai + j] != b[bi + j])
        return false
    end
    return true
end
# Copy `n` values from `src` at `i` into `args` at `to`, returning whether any is open.
function copyargs!(e::ExportEnv, args, to::Int, src, i::Int, n::Int, open::Bool)::Bool
    for j in 0:(n - 1)
        x = @inbounds src[i + j]
        @inbounds args[to + j] = x
        open |= isopen(e, x)
    end
    return open
end

# Reuse an immutable pool range within the current store generation. Its
# offsets survive pool growth, and clearing the store discards all its spines.
function poolspineargs(e::ExportEnv, r::Union{Nothing, Rec}, i::Int, hi::Int)
    n = hi - i + 1
    if !isnothing(r) && r.open
        return i - 1, n, true
    end
    args = e.store.args
    for j in i:hi
        if isopen(e, @inbounds args[j])
            return i - 1, n, true
        end
    end
    return i - 1, n, false
end

# Reserve storage for the complete argument list and report its bounds and openness.
function storespineargs!(e::ExportEnv, r::Union{Nothing, Rec}, k::Int, pool, i::Int, hi::Int)
    k = isnothing(r) ? 0 : k
    if pool === true && k == 0
        return poolspineargs(e, r, i, hi)
    end
    n = k + hi - i + 1
    base = pushargs!(e, n)
    args, src = e.store.args, argsource(e, pool)
    open = false
    if !isnothing(r)
        if k != 0
            copyto!(args, base + 1, args, r.b + 1, k)
        end
        open = r.open
    end
    open = copyargs!(e, args, base + k + 1, src, i, hi - i + 1, open)
    return base, n, open
end

@inline function newspine!(
        e::ExportEnv,
        slot::Int,
        h::UInt32,
        head::Value,
        r::Union{Nothing, Rec},
        k::Int,
        pool::Union{Nothing, Bool},
        i::Int,
        hi::Int,
    )::Value
    base, n, open = storespineargs!(e, r, k, pool, i, hi)
    v = newvalue!(e, Rec(KAPP, open, ordinal(head), base, n, h % Int32))
    return addspine!(e, slot, h, v)
end
function addspine!(e::ExportEnv, slot::Int, key::UInt32, v::Value)::Value
    t = e.tables.spines
    @inbounds t.slots[slot] = (word(v) << 32) | UInt64(key)
    t.count += 1
    if 2t.count > length(t.slots)
        growspines!(e)
    end
    return v
end
@noinline function growspines!(e::ExportEnv)
    t = e.tables.spines
    old, t.slots = regrown(t.space, e.rehash, t.slots, grownsize(length(t.slots)))
    mask = t.mask = length(t.slots) - 1
    for s in old
        if iszero(s)
            continue
        end
        i = ((s % UInt32) & mask) % Int + 1
        while !iszero(@inbounds t.slots[i])
            i = (i & mask) + 1
        end
        @inbounds t.slots[i] = s
    end
    return release!(e.rehash)
end
