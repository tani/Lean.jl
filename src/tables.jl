# Hash tables over raw memory. A vacant slot reads as zero.

struct Table{S}
    slots::Ptr{S}
    mask::UInt64
    space::Space
end
# A vacant table of `n` slots, a power of two.
function Table{S}(n::Int) where {S}
    space = Space(n * sizeof(S))
    return Table{S}(Ptr{S}(space.base), UInt64(n - 1), space)
end
capacity(t::Table) = Int(t.mask) + 1
@inline slotptr(t::Table{S}, i::UInt64) where {S} = t.slots + sizeof(S) * i
@inline slotat(t::Table, h::UInt64) = slotptr(t, h & t.mask)
clear!(t::Table) = wipe!(t.space)
release!(t::Table) = release!(t.space)

# Extend the running hash `a` by the word `b`.
@inline mix(a::UInt64, b::UInt64)::UInt64 = UInt64(crcstep(a % UInt32, b))
@inline scopehash(key::UInt64)::UInt64 = mix(UInt64(0), key)
function nodeword(a::Int32, b::Int32)
    return UInt64(reinterpret(UInt32, a)) << 32 | UInt64(reinterpret(UInt32, b))
end
# A pair of values, ordered as given.
PairKey(a::Value, b::Value)::UInt64 = word(a) << 32 | word(b)

# Direct-mapped caches. A colliding entry is overwritten, so only results that
# can be computed again go here; a hit compares the whole key.
struct ScopeSlot
    key::UInt64
    val::UInt64
end
@inline function fetchkey(t::Table{ScopeSlot}, key::UInt64)::UInt64
    x = unsafe_load(slotat(t, scopehash(key)))
    return x.key == key ? x.val : UInt64(0)
end
@inline function storekey!(t::Table{ScopeSlot}, key::UInt64, val::Integer)
    unsafe_store!(slotat(t, scopehash(key)), ScopeSlot(key, UInt64(val) % UInt64))
    return nothing
end

# Yes-or-no answers about a pair of values. Handles stay below 2^30, so a slot
# keeps a presence bit and the answer beside the pair.
const FLAG_PRESENT = UInt64(1) << 31
const FLAG_RESULT = UInt64(1) << 63
struct PairSlot
    bits::UInt64
end
# The answer stored for the pair: -1 when absent, else 0 or 1.
@inline function fetchflag(t::Table{PairSlot}, key::UInt64)::Int
    x = unsafe_load(slotat(t, scopehash(key))).bits
    return x & ~FLAG_RESULT == key | FLAG_PRESENT ? Int(x >> 63) : -1
end
@inline function storeflag!(t::Table{PairSlot}, key::UInt64, answer::Bool)
    unsafe_store!(slotat(t, scopehash(key)), PairSlot(key | FLAG_PRESENT | UInt64(answer) << 63))
    return nothing
end

# What an open expression evaluated or inferred to. `key` holds the first copy
# of the expression with the substitution and mode. An expression of up to four
# variables is found by their values in order, in `lo` and `hi`. Any other one
# keeps the scope of the last use there; see `recallwide`.
struct OpenSlot
    key::UInt64
    lo::UInt64
    hi::UInt64
    val::UInt64
end
@inline function openslot(t::Table{OpenSlot}, key::UInt64, lo::UInt64, hi::UInt64)::Ptr{OpenSlot}
    return slotat(t, mix(mix(scopehash(key), lo), hi))
end

# Exact tables that grow, for data that outlives the value store. The payload is never zero.
mutable struct Memo
    table::Table{ScopeSlot}
    count::Int
end
Memo(n::Int = 1 << 10) = Memo(Table{ScopeSlot}(n), 0)
Base.length(m::Memo) = m.count
# The slot of the key, or the vacant one where it belongs.
@inline function findslot(t::Table{ScopeSlot}, key::UInt64)::Ptr{ScopeSlot}
    i = scopehash(key) & t.mask
    return while true
        p = slotptr(t, i)
        x = unsafe_load(p)
        if x.key == key || iszero(x.val)
            return p
        end
        i = (i + 1) & t.mask
    end
end
# The payload stored under the key, or zero.
@inline memoget(m::Memo, key::UInt64)::UInt64 = unsafe_load(findslot(m.table, key)).val
function memoput!(m::Memo, key::UInt64, val::UInt64)
    p = findslot(m.table, key)
    m.count += iszero(unsafe_load(p).val)
    unsafe_store!(p, ScopeSlot(key, val))
    if 2 * m.count > capacity(m.table)
        growmemo!(m)
    end
    return nothing
end
@noinline function growmemo!(m::Memo)
    old = m.table
    new = Table{ScopeSlot}(8 * capacity(old))
    for i in UInt64(0):old.mask
        x = unsafe_load(slotptr(old, i))
        if !iszero(x.val)
            unsafe_store!(findslot(new, x.key), x)
        end
    end
    release!(old)
    m.table = new
    return nothing
end

# The next size of a table of handles. Every occupied slot is inserted again
# when a table grows, so large ones skip the sizes in between; memory that is
# never touched costs nothing.
function grownsize(n::Int)
    return n < 1 << 20 ? 8n : 4n
end

# Interned environments by head value and tail. A slot holds the handle; a
# probe compares the record.
@inline scopekey(v::Value, env::Env)::UInt64 = word(v) | word(env) << 32
@inline function pushenv(e, env::Env, v::Value)::Env
    t = e.scopes
    i = scopehash(scopekey(v, env)) & t.mask
    while true
        x = Env(unsafe_load(slotptr(t, i)))
        if isempty(x)
            break
        end
        if envhead(e, x) == v && envtail(e, x) == env
            return x
        end
        i = (i + 1) & t.mask
    end
    unsafe_store!(slotptr(t, i), (e.nenvs + Int32(1)) % UInt32)
    return newenv!(e, env, v)
end
# Insert the environments after handle `base` into a larger table.
function growscopes!(e, base::Int32)
    release!(e.scopes)
    t = Table{UInt32}(grownsize(capacity(e.scopes)))
    for n in (base + Int32(1)):e.nenvs
        i = scopehash(scopekey(envhead(e, Env(n)), envtail(e, Env(n)))) & t.mask
        while !iszero(unsafe_load(slotptr(t, i)))
            i = (i + 1) & t.mask
        end
        unsafe_store!(slotptr(t, i), n % UInt32)
    end
    e.scopes = t
    return nothing
end

# Interned values. A slot packs the hash of a value in its low half and the
# handle above it. Whoever probes compares the record.
@inline internslot(h::UInt32, v::Value)::UInt64 = UInt64(h) | word(v) << 32
# Append a value that is not in the table yet, at the vacant slot `i` that its probe ended at.
@inline function addvalue!(e, i::UInt64, h::UInt32, r::Rec, sub::Int32 = Int32(0))::Value
    unsafe_store!(slotptr(e.interned, i), internslot(h, Value(e.count + Int32(1))))
    return newvalue!(e, r, sub)
end
# Interned values outnumber the other handles, so their table steps by eight and then goes straight to a
# size that a store within the budget leaves sparse: short probes save more than the smaller table would.
function internedsize(n::Int)::Int
    if n < 1 << 24
        return min(1 << 26, 8n)
    end
    return n < 1 << 26 ? 1 << 28 : 2n
end
function growinterned!(e)
    old = e.interned
    new = Table{UInt64}(internedsize(capacity(old)))
    for j in UInt64(0):old.mask
        s = unsafe_load(slotptr(old, j))
        if iszero(s)
            continue
        end
        i = s & 0xffffffff & new.mask
        while !iszero(unsafe_load(slotptr(new, i)))
            i = (i + 1) & new.mask
        end
        unsafe_store!(slotptr(new, i), s)
    end
    release!(old)
    e.interned = new
    return nothing
end

# Intern a value that its first three fields and its kind describe: anything but a spine or a closure.
@inline function intern!(e, r::Rec)::Value
    w0 = UInt64(r.flags) | UInt64(r.a % UInt32) << 32
    w1 = UInt64(r.b % UInt32) | UInt64(r.c % UInt32) << 32
    h = mix(scopehash(w0), w1) % UInt32
    t = e.interned
    i = UInt64(h) & t.mask
    return while true
        s = unsafe_load(slotptr(t, i))
        if iszero(s)
            return addvalue!(e, i, h, r)
        end
        v = Value(s >> 32)
        if s % UInt32 == h && sameheader(recptr(e, v), w0, w1)
            return v
        end
        i = (i + 1) & t.mask
    end
end
# Whether a record has these fields, whatever is known about its openness.
@inline function sameheader(p::Ptr{UInt8}, w0::UInt64, w1::UInt64)::Bool
    return iszero((load(UInt64, p) ⊻ w0) & ~UInt64(OPENNESS)) && load(UInt64, p, 8) == w1
end
