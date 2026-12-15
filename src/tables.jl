# Exact linear probing; a zero payload marks a vacant slot.
struct Entry
    first::UInt64
    second::UInt32
    val::UInt32
end
struct ScopeSlot
    key::UInt64
    val::UInt64
end
# Bounded recent scopes: collisions evict, but a hit matches the full key.
struct ScopeWindow
    entries::Memory{ScopeSlot}
end
function ScopeWindow(n::Int)
    return ScopeWindow(zeromemory(ScopeSlot, n))
end
function clear!(m::ScopeWindow)
    return (zerofill!(m.entries); nothing)
end
function memoget(m::ScopeWindow, key::UInt64, h::UInt64)::UInt64
    x = @inbounds m.entries[Int(h & (length(m.entries) - 1)) + 1]
    return x.key == key ? x.val : UInt64(0)
end
function scopeput!(m::ScopeWindow, key::UInt64, h::UInt64, v::UInt64)
    @inbounds m.entries[Int(h & (length(m.entries) - 1)) + 1] = ScopeSlot(key, v)
    return nothing
end
mutable struct Memo{S <: Union{Entry, ScopeSlot}}
    entries::Memory{S}
    count::Int
    # The capacity a table starts with and returns to when recycled.
    base::Int
    const space::Space
end
function Memo{S}(n::Int) where {S}
    return Memo{S}(zeromemory(S, n), 0, n, Space())
end
function Memo(n::Int = 1024)
    return Memo{Entry}(n)
end
function Base.length(m::Memo)
    return m.count
end
function clear!(m::Memo)
    if m.count == 0
        return
    end
    zerofill!(m.entries)
    m.count = 0
    return nothing
end
# The smallest power of two that is at least `n`.
function pow2ceil(n::Int)
    return n <= 1 ? 1 : 1 << (64 - leading_zeros(n - 1))
end
# Empty a scratch table. One that grew beyond what its last user needed is
# replaced by a vacant table of that size, so later clears do not rewrite
# memory that no group fills.
function recycle!(m::Memo{S}) where {S}
    n = max(m.base, pow2ceil(4m.count))
    if !(n < length(m.entries))
        return clear!(m)
    end
    m.entries = vacated(m.space, m.entries, n)
    m.count = 0
    return nothing
end

pairhash(a::UInt64, b::UInt32)::UInt64 = mix(mix(UInt64(0xffffffff), a), UInt64(b))
const Key = Tuple{UInt64, UInt32}
function keyhash(k::Key)
    return pairhash(k[1], k[2])
end
function scopehash(key::UInt64)
    return mix(UInt64(0xffffffff), key)
end
function slothash(x::Entry)
    return pairhash(x.first, x.second)
end
function slothash(x::ScopeSlot)
    return scopehash(x.key)
end
function matches(x::Entry, k::Key)
    return x.first == k[1] && x.second == k[2]
end
function matches(x::ScopeSlot, k::UInt64)
    return x.key == k
end
function makeslot(::Type{Entry}, k::Key, v::UInt32)
    return Entry(k[1], k[2], v)
end
function makeslot(::Type{ScopeSlot}, k::UInt64, v::UInt64)
    return ScopeSlot(k, v)
end
# Bounded exact-key cache for trimmed environments; collisions evict.
struct TrimWindow
    entries::Memory{Entry}
end
function TrimWindow(n::Int)
    return TrimWindow(zeromemory(Entry, n))
end
function clear!(m::TrimWindow)
    return (zerofill!(m.entries); nothing)
end
function memoget(m::TrimWindow, key::Key, h::UInt64)::UInt32
    x = @inbounds m.entries[Int(h & (length(m.entries) - 1)) + 1]
    return matches(x, key) ? x.val : UInt32(0)
end
function memoput!(m::TrimWindow, key::Key, h::UInt64, v::UInt32)::Bool
    @inbounds m.entries[Int(h & (length(m.entries) - 1)) + 1] = makeslot(Entry, key, v)
    return false
end

# The payload stored under the key, or zero.
function memoget(m::Memo{Entry}, key::Key, h::UInt64)
    return memopayload(m.entries, key, h)
end
function memoget(m::Memo{ScopeSlot}, key::UInt64, h::UInt64)
    return memopayload(m.entries, key, h)
end
function memopayload(entries::Memory, key, h::UInt64)
    mask = length(entries) - 1
    i = (h & mask) % Int + 1
    return @inbounds while true
        x = entries[i]
        if matches(x, key)
            return x.val
        end
        if iszero(x.val)
            return x.val
        end
        i = (i & mask) + 1
    end
end
# Store a nonzero payload and tell the caller if the table needs to grow.
function memoput!(m::Memo{S}, key, h::UInt64, v)::Bool where {S}
    entries = m.entries
    mask = length(entries) - 1
    i = (h & mask) % Int + 1
    x = makeslot(S, key, v)
    return @inbounds while true
        old = entries[i]
        if iszero(old.val)
            entries[i] = x
            m.count += 1
            return 2m.count > length(entries)
        end
        if matches(old, key)
            entries[i] = x
            return false
        end
        i = (i & mask) + 1
    end
end
# Rehash into a table of the next size; `scratch` may stage the old entries.
function grow!(m::Memo{S}, scratch::Space) where {S}
    old, entries = regrown(m.space, scratch, m.entries, grownsize(length(m.entries)))
    mask = length(entries) - 1
    for x in old
        if iszero(x.val)
            continue
        end
        i = (slothash(x) & mask) % Int + 1
        while !iszero(@inbounds entries[i].val)
            i = (i & mask) + 1
        end
        @inbounds entries[i] = x
    end
    m.entries = entries
    return nothing
end

# Interned environments by head value and tail. A slot holds only the
# environment handle, zero when vacant; a probe compares the stored record.
mutable struct EnvTable
    slots::Memory{UInt32}
    count::Int
    const space::Space
end
function EnvTable(n::Int)
    return EnvTable(zeromemory(UInt32, n), 0, Space())
end
function Base.length(m::EnvTable)
    return m.count
end
function clear!(m::EnvTable)
    if m.count == 0
        return
    end
    zerofill!(m.slots)
    m.count = 0
    return nothing
end
envhash(head::Value, tail::Env)::UInt64 = mix(UInt64(0xffffffff), word(head) << 32 | word(tail))
# Return the interned environment or zero, and the slot where it belongs.
function envlookup(m::EnvTable, envs::Memory{EnvRec}, head::Value, tail::Env)::Tuple{UInt32, Int}
    slots = m.slots
    mask = length(slots) - 1
    i = (envhash(head, tail) & mask) % Int + 1
    return @inbounds while true
        x = slots[i]
        if iszero(x)
            return x, i
        end
        r = envs[x]
        if r.head == head && r.tail == tail
            return x, i
        end
        i = (i & mask) + 1
    end
end
# The supplied slot must still be vacant.
function envinsert!(m::EnvTable, slot::Int, env::UInt32)::Bool
    @inbounds m.slots[slot] = env
    m.count += 1
    return 2m.count > length(m.slots)
end
function grow!(m::EnvTable, scratch::Space, envs::Memory{EnvRec})
    old, m.slots = regrown(m.space, scratch, m.slots, grownsize(length(m.slots)))
    mask = length(m.slots) - 1
    for x in old
        if iszero(x)
            continue
        end
        r = @inbounds envs[x]
        i = (envhash(r.head, r.tail) & mask) % Int + 1
        while !iszero(@inbounds m.slots[i])
            i = (i & mask) + 1
        end
        @inbounds m.slots[i] = x
    end
    return nothing
end

# Typed access to the table named by `t`, a field of the checker's tables.
# A value or environment payload is its handle; a flag is stored as one plus
# its value so that zero still means absent.
function table(e, ::Val{F}) where {F}
    return getfield(e.tables, F)
end
@noinline growtable!(e, t::Val) = (grow!(table(e, t), e.rehash); release!(e.rehash))
# Grow the checker's own memo named by `t`.
@noinline growfield!(e, ::Val{F}) where {F} = (grow!(getfield(e, F), e.rehash); release!(e.rehash))
getvalue(e, t::Val, k::Union{Key, UInt64}, h::UInt64)::Value = Value(memoget(table(e, t), k, h) % Int32)
function putvalue!(e, t::Val, k::Key, h::UInt64, v::Value)::Value
    if memoput!(table(e, t), k, h, word(v) % UInt32)
        growtable!(e, t)
    end
    return v
end
function putvalue!(e, t::Val, k::UInt64, h::UInt64, v::Value)::Value
    if memoput!(table(e, t), k, h, word(v))
        growtable!(e, t)
    end
    return v
end
getenv(e, t::Val, k::Key, h::UInt64)::Env = Env(memoget(table(e, t), k, h) % Int32)
function putenv!(e, t::Val, k::Key, h::UInt64, env::Env)::Env
    if memoput!(table(e, t), k, h, word(env) % UInt32)
        growtable!(e, t)
    end
    return env
end
# The flag stored under the key: -1 when absent, else 0 or 1.
getflag(e, t::Val, k::Key, h::UInt64)::Int = memoget(table(e, t), k, h) % Int - 1
function putflag!(e, t::Val, k::Key, h::UInt64, r::Bool)
    if memoput!(table(e, t), k, h, UInt32(r) + UInt32(1))
        growtable!(e, t)
    end
    return nothing
end

# Keys.
function nodeword(a::Int32, b::Int32)
    return UInt64(reinterpret(UInt32, a)) << 32 | UInt64(reinterpret(UInt32, b))
end
# An expression evaluated or inferred in an interned environment.
EnvKey(id::Int32, s::Int32, env::Env)::Key = (nodeword(id, s), word(env) % UInt32)
ClosedKey(id::Int32, s::Int32)::Key = (nodeword(id, s), UInt32(0))
# A pair of values, ordered as given.
PairKey(a::Value, b::Value)::Key = (word(a), word(b) % UInt32)
# An environment restricted to the slots named by a mask.
TrimKey(env::Env, mask::UInt64)::Key = (mask, word(env) % UInt32)
# A projection out of a value.
ProjKey(source::Value, name::Int32, index::Int32)::Key = (nodeword(name, index), word(source) % UInt32)
# A computation rule of a recursor for a constructor at universe arguments.
RuleKey(rec::Int32, ctor::Int32, levels::Int32)::Key = (nodeword(rec, ctor), reinterpret(UInt32, levels))
# A local introduced at a binder depth for a domain.
LocalKey(depth::Int, dom::Value)::Key = (UInt64(depth), word(dom) % UInt32)

# Interned neutral spines, probed without building the argument vector.
# Each nonzero slot packs the hash in the low half and the app handle above it.
mutable struct SpineTable
    slots::Memory{UInt64}
    mask::Int
    count::Int
    base::Int
    const space::Space
end
function SpineTable(n::Int = 1 << 14)
    return SpineTable(zeromemory(UInt64, n), n - 1, 0, n, Space())
end
function clear!(t::SpineTable)
    if t.count == 0
        return
    end
    zerofill!(t.slots)
    return t.count = 0
end
# As `recycle!` for a `Memo`.
function recycle!(t::SpineTable)
    n = max(t.base, pow2ceil(4t.count))
    if !(n < length(t.slots))
        return clear!(t)
    end
    t.slots = vacated(t.space, t.slots, n)
    t.mask = n - 1
    t.count = 0
    return nothing
end
