# Semantic values. A value is a handle of the value store: a record of plain
# integers with its memo words. Handles are equal exactly when they name the
# same record, so identity is an integer comparison, and the store holds no
# references for the collector to trace. The store is emptied between
# declarations when it grows large, which invalidates every handle at once.
# Its arrays never move, so addresses into them stay valid across calls.

const NOLEVELS = Int32[]

# A mapping between interned parameter and level lists. Substitution ID 1 is the identity.
struct Subst
    params::Vector{Int32}
    levels::Vector{Int32}
end

# A value handle. Handle zero names no value. Handles are primitive so that
# calls pass them in registers.
primitive type Value 32 end
function Value(i::Integer)
    return reinterpret(Value, i % Int32)
end
ordinal(v::Value)::Int32 = reinterpret(Int32, v)
const NONE = Value(0)
# A marker compared only by identity; no kernel term evaluates to one.
const NOUNFOLD = Value(1)
# Placeholder for environment slots a closure never reads.
const UNUSED = Value(2)
function isnone(v::Value)
    return iszero(ordinal(v))
end

# An environment handle. Handle zero is the empty environment.
primitive type Env 32 end
function Env(i::Integer)
    return reinterpret(Env, i % Int32)
end
ordinal(env::Env)::Int32 = reinterpret(Int32, env)
const EMPTY = Env(0)
function Base.isempty(env::Env)
    return iszero(ordinal(env))
end
word(v::Value)::UInt64 = UInt64(reinterpret(UInt32, v))
word(env::Env)::UInt64 = UInt64(reinterpret(UInt32, env))

# Value kinds. The all-zero record of handle zero has none of them.
const KSORT = 0x01
const KNAT = 0x02
const KBIGNAT = 0x03
const KSTR = 0x04
const KVAR = 0x05
const KCONST = 0x06
const KPROJ = 0x07
const KAPP = 0x08
const KBINDER = 0x09
const KSENTINEL = 0x0a

# The first half of a value's record. The fields by kind:
#   KSORT     a = level
#   KNAT      a, b = high and low halves of the number
#   KBIGNAT   a = index into the store's big numbers
#   KSTR      a = literal index
#   KVAR      a = name (only distinguishes locals of one type), b = type
#   KCONST    a = name, b = interned universe argument list
#   KPROJ     a = structure name, b = field index, c = source
#   KAPP      a = head (a constant, local or projection), b = offset of the
#             arguments in the argument pool, c = incremental hash
#   KBINDER   a = binder expression, b = domain once evaluated, c = environment;
#             `pi` tells Pi from lambda, and a `typed` closure yields the type
#             of its body instead of its value
# The second half holds four memo words, see `MEMO_WHNF`. All are unknown (zero)
# at first, but a binder keeps its substitution in the first one.
struct Rec
    flags::UInt32
    a::Int32
    b::Int32
    c::Int32
end
const REC_BYTES = 32
# Byte offsets of the memo words in a record.
const MEMO_WHNF = 16
const MEMO_CORE = 20
const MEMO_UNFOLDED = 24
const MEMO_TYPE = 28
const FIELD_DOMAIN = 8
const FIELD_SUB = MEMO_WHNF

# The flags: the kind, the binder tags, whether the value can mention a free
# local (0 while unknown), and the argument count of an application.
const FLAG_PI = 0x00000010
const FLAG_TYPED = 0x00000020
const FLAG_SHUT = 0x00000040
const FLAG_OPEN = 0x00000080
const OPENNESS = FLAG_SHUT | FLAG_OPEN
const COUNT_SHIFT = 8
const COUNT_LIMIT = (1 << 24) - 1
@inline function Base.getproperty(r::Rec, name::Symbol)
    if name === :kind
        return (getfield(r, :flags) & 0x0f) % UInt8
    elseif name === :pi
        return !iszero(getfield(r, :flags) & FLAG_PI)
    elseif name === :typed
        return !iszero(getfield(r, :flags) & FLAG_TYPED)
    elseif name === :count
        return (getfield(r, :flags) >> COUNT_SHIFT) % Int
    end
    return getfield(r, name)
end
Rec(flags::Integer, a::Integer, b::Integer = 0) = Rec(flags % UInt32, a % Int32, b % Int32, Int32(0))

# An environment: the values of its innermost four slots, then the
# environments one to four slots further out. Past its end it reads as zeros,
# like the empty environment. Expressions are closed where they enter the
# checker and every binder crossed adds a slot, so an environment always has a
# slot for each variable of an expression used with it.
struct EnvRec
    near::NTuple{2, UInt64}
    out::NTuple{2, UInt64}
end
const ENV_BYTES = 32
const ENV_OUT = 16
const ENV_FAR = 28

# Open binders whose types are kept for naming locals.
const SCOPE_LIMIT = 256
# Most values, environments and pooled arguments a store may hold.
const VALUE_LIMIT = 1 << 29
const POOL_LIMIT = 1 << 30

# Addresses.
@inline recptr(e, v::Value)::Ptr{UInt8} = e.recs + REC_BYTES * word(v)
@inline envptr(e, env::Env)::Ptr{UInt8} = e.envs + ENV_BYTES * word(env)
@inline load(::Type{T}, p::Ptr, offset::Integer = 0) where {T} = unsafe_load(Ptr{T}(p + offset))
@inline store!(p::Ptr, x::T, offset::Integer = 0) where {T} = (unsafe_store!(Ptr{T}(p + offset), x); nothing)

# Append a value. `sub` is the substitution of a binder. There is always room for one more value, and
# the room for the next one is made last: that can replace the table of interned values.
@inline function newvalue!(e, r::Rec, sub::Int32 = Int32(0))::Value
    n = e.count + Int32(1)
    p = recptr(e, Value(n))
    store!(p, r)
    store!(p, UInt64(sub % UInt32), MEMO_WHNF)
    store!(p, UInt64(0), MEMO_UNFOLDED)
    e.count = n
    if n >= e.valuelimit
        growvalues!(e)
    end
    return Value(n)
end

# Accessors. Callers pass handles of the kind the field belongs to.
@inline rec(e, v::Value)::Rec = load(Rec, recptr(e, v))
@inline flags(e, v::Value)::UInt32 = load(UInt32, recptr(e, v))
@inline kind(e, v::Value)::UInt8 = (flags(e, v) & 0x0f) % UInt8
function isapp(e, v::Value)
    return kind(e, v) == KAPP
end
function isconst(e, v::Value)
    return kind(e, v) == KCONST
end
function isproj(e, v::Value)
    return kind(e, v) == KPROJ
end
function isvar(e, v::Value)
    return kind(e, v) == KVAR
end
function issort(e, v::Value)
    return kind(e, v) == KSORT
end
function isnat(e, v::Value)
    return kind(e, v) in (KNAT, KBIGNAT)
end
function isstring(e, v::Value)
    return kind(e, v) == KSTR
end
function isbinder(e, v::Value)
    return kind(e, v) == KBINDER
end
ispi(e, v::Value)::Bool = flags(e, v) & (0x0f | FLAG_PI) == KBINDER | FLAG_PI
islambda(e, v::Value)::Bool = flags(e, v) & (0x0f | FLAG_PI) == KBINDER
# Spines, constants and projections carry weak head memo words.
function hasmemo(e, v::Value)
    return kind(e, v) in (KAPP, KCONST, KPROJ)
end

# Common fields.
sortlevel(e, v::Value)::Int32 = rec(e, v).a
constname(e, v::Value)::Int32 = rec(e, v).a
constlevels(e, v::Value)::Int32 = rec(e, v).b
vartype(e, v::Value)::Value = Value(rec(e, v).b)
projname(e, v::Value)::Int32 = rec(e, v).a
projindex(e, v::Value)::Int32 = rec(e, v).b
projsource(e, v::Value)::Value = Value(rec(e, v).c)
apphead(e, v::Value)::Value = Value(rec(e, v).a)
nargs(e, v::Value)::Int = rec(e, v).count
literal(e, v::Value)::String = e.literals[rec(e, v).a]
binderenv(e, v::Value)::Env = Env(rec(e, v).c)
@inline bindersub(e, v::Value)::Int32 = load(Int32, recptr(e, v), FIELD_SUB)
@inline headval(e, v::Value)::Value = isapp(e, v) ? apphead(e, v) : v
# The number of a numeral value.
function natval(e, v::Value)::Union{UInt64, BigInt}
    r = rec(e, v)
    if r.kind == KBIGNAT
        return e.bignats[r.a]
    end
    return UInt64(reinterpret(UInt32, r.a)) << 32 | UInt64(reinterpret(UInt32, r.b))
end

# Consecutive values in the argument pool or on a stack. Neither ever moves and
# the slots of a live span are not overwritten, so spans survive evaluation.
struct Span <: AbstractVector{Value}
    ptr::Ptr{Value}
    length::Int
end
Base.size(s::Span) = (s.length,)
Base.IndexStyle(::Type{Span}) = IndexLinear()
Base.@propagate_inbounds function Base.getindex(s::Span, i::Int)
    @boundscheck checkbounds(s, i)
    return unsafe_load(s.ptr, i)
end
# The first `n` elements, and those after them.
firsts(s::Span, n::Int) = Span(s.ptr, min(n, s.length))
after(s::Span, n::Int) = Span(s.ptr + n * sizeof(Value), max(s.length - n, 0))
@inline argptr(e, r::Rec)::Ptr{Value} = e.args + sizeof(Value) * r.b
# Argument `j` of a spine, counted from one.
@inline argument(e, v::Value, j::Integer)::Value = unsafe_load(argptr(e, rec(e, v)), j)
# The arguments of a spine; none for any other value.
@inline function arguments(e, v::Value)
    r = rec(e, v)
    return r.kind == KAPP ? Span(argptr(e, r), r.count) : Span(e.args, 0)
end

# Memo words.
@inline getwhnf(e, v::Value)::Value = load(Value, recptr(e, v), MEMO_WHNF)
@inline getcore(e, v::Value)::Value = load(Value, recptr(e, v), MEMO_CORE)
@inline getunfolded(e, v::Value)::Value = load(Value, recptr(e, v), MEMO_UNFOLDED)
@inline gettype(e, v::Value)::Value = load(Value, recptr(e, v), MEMO_TYPE)
@inline setwhnf!(e, v::Value, r::Value) = (store!(recptr(e, v), r, MEMO_WHNF); r)
@inline setcore!(e, v::Value, r::Value) = (store!(recptr(e, v), r, MEMO_CORE); r)
@inline setunfolded!(e, v::Value, r::Value) = (store!(recptr(e, v), r, MEMO_UNFOLDED); r)
@inline settype!(e, v::Value, r::Value) = (store!(recptr(e, v), r, MEMO_TYPE); r)

# Whether a value can mention a free local. Values remember the answer.
@inline function isopen(e, v::Value)::Bool
    f = flags(e, v)
    return iszero(f & OPENNESS) ? findopenness!(e, v) : !iszero(f & FLAG_OPEN)
end
@noinline function findopenness!(e, v::Value)::Bool
    r = rec(e, v)
    open = if r.kind == KAPP
        isopen(e, Value(r.a)) || any(x -> isopen(e, x), arguments(e, v))
    elseif r.kind == KPROJ
        isopen(e, Value(r.c))
    elseif r.kind == KBINDER
        capturesopen(e, r)
    else
        r.kind == KVAR
    end
    store!(recptr(e, v), r.flags | (open ? FLAG_OPEN : FLAG_SHUT))
    return open
end

# Environments.
@inline envhead(e, env::Env)::Value = load(Value, envptr(e, env))
@inline envtail(e, env::Env)::Env = load(Env, envptr(e, env), ENV_OUT)
@inline envfar(e, env::Env)::Env = load(Env, envptr(e, env), ENV_FAR)
# Append an environment. As for values, the room for the next one is made last.
@inline function newenv!(e, env::Env, v::Value)::Env
    n = e.nenvs + Int32(1)
    old = load(EnvRec, envptr(e, env))
    near = (word(v) | old.near[1] << 32, old.near[1] >> 32 | old.near[2] << 32)
    out = (word(env) | old.out[1] << 32, old.out[1] >> 32 | old.out[2] << 32)
    store!(envptr(e, Env(n)), EnvRec(near, out))
    e.nenvs = n
    if n >= e.envlimit
        growenvs!(e)
    end
    return Env(n)
end
# The value at de Bruijn index `i` (zero-based).
@inline function envget(e, env::Env, i::Int32)::Value
    p = envptr(e, env)
    n = i % UInt32
    while n >= 4
        p = envptr(e, load(Env, p, ENV_FAR))
        n -= UInt32(4)
    end
    return load(Value, p, 4 * UInt64(n))
end
# The environment `n` slots further out.
@inline function envdrop(e, env::Env, n::Integer)::Env
    while n >= 4
        env = envfar(e, env)
        n -= 4
    end
    return n == 0 ? env : load(Env, envptr(e, env), ENV_OUT + 4 * (n - 1))
end

# Reserve `n` slots at the end of the argument pool, returning the offset of the first.
@inline function pushargs!(e, n::Int)::Int
    base = e.nargs
    if base + n > e.poollimit
        growargs!(e, n)
    end
    e.nargs = base + n
    return base
end
# Give back the last `n` slots if they still end the pool and nothing refers to them.
@inline function dropargs!(e, base::Int, n::Int)
    if e.nargs == base + n
        e.nargs = base
    end
    return nothing
end

# A stack that only grows and never moves. Truncation keeps stale entries until they are overwritten.
mutable struct Stack{T}
    const items::Ptr{T}
    top::Int
    const space::Space
end
const STACK_LIMIT = 1 << 28
function Stack{T}() where {T}
    space = Space(STACK_LIMIT * sizeof(T), 1024 * sizeof(T))
    return Stack{T}(Ptr{T}(space.base), 0, space)
end
function Base.length(s::Stack)
    return s.top
end
@inline Base.getindex(s::Stack, i::Int) = unsafe_load(s.items, i)
@inline function Base.push!(s::Stack{T}, v::T) where {T}
    n = s.top + 1
    if n * sizeof(T) > s.space.usable
        ensure!(s.space, n * sizeof(T))
    end
    unsafe_store!(s.items, v, n)
    s.top = n
    return s
end
@inline truncate!(s::Stack, n::Int) = (s.top = n; nothing)
# The entries above position `base`.
@inline above(s::Stack{Value}, base::Int) = Span(s.items + base * sizeof(Value), s.top - base)
