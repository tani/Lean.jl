# Small helpers of the evaluation, inference and conversion cycle. Those defined with `@cycleinline`
# are inlined where the cycle calls them as macros; the others are ordinary functions. They precede
# the cycle so that its functions can use the macros.

@cycleinline force(e::ExportEnv, v::Value)::Value = isdelayed(e, v) ? forcedelayed(e, v) : v

# Whether two environments agree on every slot that expression `id`, with node `n`, reads.
@inline function readsagree(e::ExportEnv, previous::Env, env::Env, id::Int32, n::Node)::Bool
    if nodesupport(n) <= 64
        return agree(e, previous, env, @inbounds e.masks[id])
    end
    return deepagree(e, previous, env, id, exprfacts(e, id))
end
@inline function evalopenagrees(e::ExportEnv, id::Int32, env::Env, key::UInt64, h::UInt64, last::UInt64)::Bool
    if iszero(last)
        return false
    end
    previous = Env(last >> 32)
    if previous == env
        return true
    end
    if readsagree(e, previous, env, id, @inbounds e.nodes[id])
        scopeput!(table(e, Val(:agrees)), key, h, UInt64(word(env)) << 32 | (last & 0xffffffff))
        return true
    end
    return false
end
@noinline function evalopenalpha(e::ExportEnv, id::Int32, env::Env, sub::Int32)::Value
    known, alphakey, slot = alphalookup(e, id, env, sub, ALPHA_EVAL)
    if !(isnone(known))
        return known
    end
    tick!(e)
    v = evalspine(e, id, env, sub)
    return alpharemember!(e, alphakey, slot, id, env, v)
end
# Whether two environments hold the same values in the slots named by `mask`.
@inline function agree(e::ExportEnv, a::Env, b::Env, mask::UInt64)::Bool
    envs = e.store.envs
    while (mask != 0 && a != b)
        if (isempty(a) || isempty(b))
            return false
        end
        ra, rb = (@inbounds envs[ordinal(a)]), (@inbounds envs[ordinal(b)])
        if mask & 3 == 0
            # A shared tail implies a shared skip link, including two empty tails.
            if xor(isempty(ra.tail), isempty(rb.tail))
                return false
            end
            a, b, mask = ra.skip, rb.skip, mask >> 2
        elseif isodd(mask) && ra.head != rb.head
            return false
        else
            a, b, mask = ra.tail, rb.tail, mask >> 1
        end
    end
    return true
end

# Aligned windows of free de Bruijn indices. The first window uses the
# existing conservative mask; deeper windows are computed lazily from syntax.
# A bounded traversal prevents deeply nested terms from exhausting the stack.
# Saturation on that boundary can only cause extra environment comparisons.
const DEPENDENCY_DEPTH_LIMIT = 256
function dependencywindow(e::ExportEnv, id::Int32, base::Int, depth::Int)::UInt64
    f = exprfacts(e, id)
    if base >= f.support
        return UInt64(0)
    end
    if base == 0
        return f.mask
    end
    if depth == 0
        return typemax(UInt64) >> max(0, 64 - (Int(f.support) - base))
    end
    key = (id, base)
    cached = get(e.dependencywindows, key, nothing)
    if !(isnothing(cached))
        return cached
    end
    mask = syntaxwindow(e, @inbounds(e.nodes[id]), base, depth - 1)
    e.dependencywindows[key] = mask
    return mask
end

# Compute an aligned dependency window for one node once its children can be queried.
function syntaxwindow(e::ExportEnv, n::Node, base::Int, next::Int)::UInt64
    return if n.tag == Bound
        i = Int(n.a) - base
        0 <= i < 64 ? UInt64(1) << i : UInt64(0)
    elseif n.tag == App
        dependencywindow(e, n.a, base, next) | dependencywindow(e, n.b, base, next)
    elseif n.tag == Lam || n.tag == Pi
        dependencywindow(e, n.a, base, next) | binderwindow(e, n.b, base, next)
    elseif n.tag == LetTerm
        dependencywindow(e, n.a, base, next) | dependencywindow(e, n.b, base, next) | binderwindow(e, n.c, base, next)
    elseif n.tag == Proj
        dependencywindow(e, n.c, base, next)
    elseif n.tag == Annot
        dependencywindow(e, n.a, base, next)
    else
        UInt64(0)
    end
end

# The body has one additional local, so its window is shifted across the
# boundary between two aligned windows.
function binderwindow(e::ExportEnv, id::Int32, base::Int, depth::Int)::UInt64
    return (dependencywindow(e, id, base, depth) >> 1) | (dependencywindow(e, id, base + 64, depth) << 63)
end

function deepagree(e::ExportEnv, previous::Env, env::Env, id::Int32, f::ExprFacts)::Bool
    if !(f.support <= envsize(e, previous) && f.support <= envsize(e, env))
        return false
    end
    for base in 0:64:(Int(f.support) - 1)
        if previous == env
            return true
        end
        mask = dependencywindow(e, id, base, DEPENDENCY_DEPTH_LIMIT)
        if !(iszero(mask) || agree(e, previous, env, mask))
            return false
        end
        if base + 64 < f.support
            previous = skipwindow(e, previous)
            env = skipwindow(e, env)
        end
    end
    return true
end

# Move 32 environment links down: the next aligned window of 64 slots.
function skipwindow(e::ExportEnv, env::Env)::Env
    for _ in 1:32
        env = envrec(e, env).skip
    end
    return env
end

# The value of expression `id` in a scope; `n` is its node.
@cycleinline function evaluate(e::ExportEnv, id::Int32, env::Env, sub::Int32, n::Node)::Value
    if n.tag == Bound
        return envget(e, env, n.a)
    end
    s = leveldependent(n) ? sub : IDSUB
    if isclosed(n)
        env = EMPTY
    elseif n.tag == App
        return evalopen(e, id, env, s)
    end
    key = EnvKey(id, s, env)
    h = keyhash(key)
    known = getvalue(e, Val(:evals), key, h)
    if !(isnone(known))
        return known
    end
    return evalmiss(e, id, env, s, key, h)
end
@cycleinline function evaluate(e::ExportEnv, id::Int32, env::Env, sub::Int32)::Value
    n = @inbounds e.nodes[id]
    @evaluate(e, id, env, sub, n)
end

@cycleinline function instdependent(e::ExportEnv, p::Value, arg::Value)::Value
    key = nodeword(ordinal(p), ordinal(arg))
    known = memoget(e.tables.insts, key, scopehash(key))
    return iszero(known % UInt32) ? newinst(e, p, arg, key) : Value(known)
end
# An untyped Pi caches its argument-independent result in the core column.
# UNUSED distinguishes a dependent codomain from an unexamined one (NONE).
@cycleinline function instpi(e::ExportEnv, p::Value, arg::Value)::Value
    known = getcore(e, p)
    if known == UNUSED
        return @instdependent(e, p, arg)
    end
    return isnone(known) ? instfirst(e, p, arg) : known
end

# Handle identity needs no reduction or cache lookup.
@cycleinline defeq(e::ExportEnv, t::Value, s::Value)::Bool = t == s || defeqdistinct(e, t, s)

function boundtype(e::ExportEnv, v::Value)
    return isvar(e, v) ? vartype(e, v) : valuetype(e, v)
end

# The reduction of a non-Pi type stays out of line, see `reducetopi`.
@cycleinline topi(e::ExportEnv, t::Value)::Value = ispi(e, t) ? t : reducetopi(e, t)
@cycleinline function ensuresort(e::ExportEnv, t::Value)::Int32
    if issort(e, t)
        return sortlevel(e, t)
    end
    s = whnf(e, t)
    if !(issort(e, s))
        reject("expected a type")
    end
    return sortlevel(e, s)
end

@cycleinline function argseq(e::ExportEnv, t::Value, s::Value)::Bool
    skip = irrelevantargs(e, t)
    for i in 1:nargs(e, t)
        if i <= IRRELEVANT_LIMIT && isodd(skip >> (i - 1))
            continue
        end
        if !(@defeq(e, argument(e, t, i), argument(e, s, i)))
            return false
        end
    end
    return true
end
function sameheads(e::ExportEnv, a::Value, b::Value)::Bool
    if a == b
        return true
    end
    ra, rb = rec(e, a), rec(e, b)
    if ra.kind == KCONST && rb.kind == KCONST
        return sameconst(e, ra, rb)
    end
    if !(ra.kind == KPROJ && rb.kind == KPROJ)
        return false
    end
    return ra.a == rb.a && ra.b == rb.b && @defeq(e, Value(ra.c), Value(rb.c))
end
@cycleinline function defeqapp(e::ExportEnv, t::Value, s::Value)::Bool
    if !(isapp(e, t) && isapp(e, s))
        return false
    end
    if !(nargs(e, t) == nargs(e, s))
        return false
    end
    return sameheads(e, apphead(e, t), apphead(e, s)) && @argseq(e, t, s)
end

# Neither comparison grows the store; only conversion reuses nested positive verdicts.
@cycleinline function samespine(e::ExportEnv, a::Rec, b::Rec, conversion::Bool)::Bool
    if !(a.c == b.c && same(e, Value(a.a), Value(b.a)))
        return false
    end
    for i in 1:(a.c)
        args = e.store.args
        x, y = @inbounds args[a.b + i], args[b.b + i]
        if x != y && !(conversion ? sameconversionarg(e, x, y) : same(e, x, y))
            return false
        end
    end
    return true
end
@cycleinline function samebinder(e::ExportEnv, a::Rec, b::Rec)::Bool
    if !(a.pi == b.pi && a.typed == b.typed && a.a == b.a && a.d == b.d)
        return false
    end
    return same(e, Value(a.b), Value(b.b)) && sameenv(e, Env(a.c), Env(b.c))
end

# Compare against the last form unfolded on the opposite side. Equality there
# proves equality of the current forms without repeating that unfolding.
@cycleinline function metpast(e::ExportEnv, t::Value, s::Value, pt::Value, ps::Value)::Bool
    return (!isnone(pt) && (s == pt || sameheadprobe(e, s, pt))) ||
        (!isnone(ps) && (t == ps || sameheadprobe(e, t, ps)))
end
# Try the arithmetic shortcuts before inspecting unfoldable heads.
@cycleinline function deltaarithmetic(e::ExportEnv, t::Value, s::Value)::Int
    r = offset(e, t, s)
    return r >= 0 ? r : closednat(e, t, s)
end
# The caller has already established that `deltaheight(e, v) >= 0`.
function unfoldcore(e::ExportEnv, v::Value)::Value
    u = getunfolded(e, v)
    if isnone(u)
        head = headval(e, v)
        f = delta(e, head)
        u = head == v ? f : remember!(e, v, applyspine(e, f, v))
    end
    if u == NOUNFOLD
        error("unfold of a constant without a definition")
    end
    return whnfcore(e, u)
end
