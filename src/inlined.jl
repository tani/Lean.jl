# Small helpers of the evaluation, inference and conversion cycle. Those defined with `@cycleinline`
# are inlined where the cycle calls them as macros; the others are ordinary functions. They precede
# the cycle so that its functions can use the macros.

# Keys of `OpenSlot` and of the table of closed expressions: the first copy in the low half, and the
# substitution above it. A type is kept under the substitution with one of these marks. A checked one
# depends on the declared universe parameters, whose list takes the place of the substitution.
const INFERRED = Int32(1) << 29
const CHECKED = Int32(1) << 30
# Marks the entries of terms that `farcopy!` compares. Their scopes hold only the values read.
const FAR = typemin(Int32)
@inline copykey(q::UInt32, mode::Int32)::UInt64 = UInt64(q) | UInt64(mode % UInt32) << 32
@inline evalkey(e::ExportEnv, id::Int32, mode::Int32)::UInt64 = copykey(firstcopy(e, id), mode)

# A wide expression keeps its last two scopes beside a hint from the first variable it reads.
@inline function wideindex(e::ExportEnv, key::UInt64, hint::UInt64)::UInt64
    return mix(scopehash(key), hint) & e.wideopen.mask
end
# The value stored under `x` if it is for `key`, and the scope agrees with the stored one.
@inline function widehit(
        e::ExportEnv, x::OpenSlot, key::UInt64, hint::UInt64, id::Int32, env::Env
    )::Value
    if x.key != key || x.hi != hint
        return NONE
    end
    if x.lo == (word(env) | UInt64(id % UInt32) << 32)
        return Value(x.val)
    end
    return wideslow(e, x, id, env)
end
# `x.hi` holds the value of the first variable the stored expression reads, or zero when its mask is not exact.
@noinline function wideslow(e::ExportEnv, x::OpenSlot, id::Int32, env::Env)::Value
    if iszero(x.hi)
        return NONE
    end
    m = nodemask(e, id)
    if word(envget(e, env, trailing_zeros(m) % Int32)) != x.hi
        return NONE
    end
    stored = Int32(x.lo >> 32)
    scope = Env(x.lo % UInt32)
    return samevalues(e, scope, nodemask(e, stored), env, m) ? Value(x.val) : NONE
end
# The first variable's value, which a wide expression's cached result is indexed by, or zero when its mask
# is not exact.
@inline function widehintof(e::ExportEnv, id::Int32, env::Env)::UInt64
    n = termnode(e, id)
    return exactmask(n) ? word(envget(e, env, trailing_zeros(nodemask(e, id)) % Int32)) : UInt64(0)
end
# What the wide expression `id` gave where its variables stood for the same values, or NONE.
@inline function recallwide(e::ExportEnv, key::UInt64, hint::UInt64, id::Int32, env::Env)::Value
    i = wideindex(e, key, hint)
    v = widehit(e, unsafe_load(slotptr(e.wideopen, i)), key, hint, id, env)
    return isnone(v) ? widehit(e, unsafe_load(slotptr(e.wideopen, i ⊻ 1)), key, hint, id, env) : v
end
@inline function recordwide!(
        e::ExportEnv, key::UInt64, hint::UInt64, id::Int32, env::Env, v::Value
    )
    i = wideindex(e, key, hint)
    last = unsafe_load(slotptr(e.wideopen, i))
    if last.key == key && last.hi == hint
        unsafe_store!(slotptr(e.wideopen, i ⊻ 1), last)
    end
    unsafe_store!(
        slotptr(e.wideopen, i),
        OpenSlot(key, word(env) | UInt64(id % UInt32) << 32, hint, word(v))
    )
    return nothing
end

@inline function recallfar(e::ExportEnv, first::Int32, mode::Int32, scope::Env)::Value
    return recallwide(e, copykey(first % UInt32, mode | FAR), word(scope), first, scope)
end
@inline function recordfar!(e::ExportEnv, first::Int32, mode::Int32, scope::Env, v::Value)
    return recordwide!(e, copykey(first % UInt32, mode | FAR), word(scope), first, scope, v)
end

# The value of an expression whose variables stand for `lo` and `hi`; `q` is its first copy.
@cycleinline function evalvalues(e, id, q, env, sub, lo, hi)
    key = copykey(q, sub)
    slot = openslot(e.open, key, lo, hi)
    x = unsafe_load(slot)
    if x.key == key && x.lo == lo && x.hi == hi
        return Value(x.val)
    end
    return evalopenmiss(e, id, env, sub, slot, lo, hi, key)
end
# The value of an expression with loose variables. `sub` is the identity if the expression ignores it.
@cycleinline function evalopen(e::ExportEnv, id::Int32, env::Env, sub::Int32)::Value
    q = firstcopy(e, id)
    if q >= WIDE
        return evalwide(e, id, env, sub)
    end
    lo, hi = readvalues(e, env, nodemask(e, id))
    return @evalvalues(e, id, q, env, sub, lo, hi)
end
@cycleinline function evalclosed(e::ExportEnv, id::Int32, sub::Int32)::Value
    key = evalkey(e, id, sub)
    known = fetchkey(e.closed, key)
    return iszero(known) ? evalclosedmiss(e, id, sub, key) : Value(known)
end
# The value of expression `id` in a scope; `n` is its node.
@cycleinline function evaluate(e::ExportEnv, id::Int32, env::Env, sub::Int32, n::Node)::Value
    if n.tag == Bound
        return envget(e, env, n.a)
    end
    s = substitutionof(n, sub)
    return isclosed(n) ? @evalclosed(e, id, s) : @evalopen(e, id, env, s)
end
@cycleinline function evaluate(e::ExportEnv, id::Int32, env::Env, sub::Int32)::Value
    n = termnode(e, id)
    @evaluate(e, id, env, sub, n)
end

@cycleinline function instdependent(e::ExportEnv, p::Value, arg::Value)::Value
    key = nodeword(ordinal(p), ordinal(arg))
    known = fetchkey(e.insts, key)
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

@cycleinline function boundtype(e::ExportEnv, v::Value)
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
