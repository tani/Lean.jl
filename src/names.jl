# Interned export names. A name is a parent name plus one component, either
# text or a number; names are numbered from 2 in order of first appearance and
# 1 is the anonymous name. Text lives in one byte pool and the table is
# open-addressing, so millions of names allocate nothing per name.
mutable struct NamePool
    parents::Vector{Int32}
    # Offset of the text in `bytes`, or -(value+1) for a numeric component.
    labels::Vector{Int}
    lengths::Vector{Int}
    bytes::Vector{UInt8}
    used::Int
    # Hash tag in the high half, name in the low half; zero is empty.
    slots::Vector{UInt64}
end
function NamePool()
    return NamePool(Int32[0], Int[0], Int[0], Vector{UInt8}(undef, 1 << 12), 0, zeros(UInt64, 1 << 12))
end

struct TextKey
    parent::Int32
    ptr::Ptr{UInt8}
    len::Int
end
struct NumberKey
    parent::Int32
    value::Int
end

const HASH_MUL = 0x9e3779b97f4a7c15
const HASH_SEED = 0xc2b2ae3d27d4eb4f
function mixword(h::UInt64, w::UInt64)
    return ((h ⊻ w) * HASH_MUL) ⊻ (h >> 29)
end
hashtag(h::UInt64)::UInt32 = UInt32((h * HASH_MUL) >> 32)

# The last `n` (1 to 7) bytes at `ptr` as a zero-padded word. The unchecked
# form reads the bytes after the text too, which the import buffer allows.
tailword(ptr::Ptr{UInt8}, n::Int, ::Val{false})::UInt64 = unsafe_load(Ptr{UInt64}(ptr)) & ((UInt64(1) << (8n)) - 1)
function tailword(ptr::Ptr{UInt8}, n::Int, ::Val{true})::UInt64
    w = UInt64(0)
    for j in 0:(n - 1)
        w |= UInt64(unsafe_load(ptr + j)) << (8j)
    end
    return w
end

function texthash(k::TextKey, checked::Val)::UInt32
    h = mixword(HASH_SEED ⊻ UInt64(k.parent), UInt64(k.len))
    i = 0
    while i + 8 <= k.len
        h = mixword(h, unsafe_load(Ptr{UInt64}(k.ptr + i)))
        i += 8
    end
    if i < k.len
        (h = mixword(h, tailword(k.ptr + i, k.len - i, checked)))
    end
    return hashtag(h)
end
function numberhash(k::NumberKey)::UInt32
    return hashtag(mixword(mixword(HASH_SEED ⊻ UInt64(k.parent), UInt64(k.value)), HASH_MUL))
end

function samename(p::NamePool, id::Int, k::TextKey)::Bool
    if !(@inbounds (p.parents[id] == k.parent && p.labels[id] >= 0 && p.lengths[id] == k.len))
        return false
    end
    return GC.@preserve p begin
        offset = @inbounds p.labels[id]
        0 == ccall(:memcmp, Cint, (Ptr{UInt8}, Ptr{UInt8}, Csize_t), pointer(p.bytes, offset + 1), k.ptr, k.len)
    end
end
function samename(p::NamePool, id::Int, k::NumberKey)::Bool
    return @inbounds (p.parents[id] == k.parent && p.labels[id] == -(k.value + 1))
end

# The name with this key, or zero, and the slot where it belongs.
function lookupslot(p::NamePool, tag::UInt32, k)::Tuple{Int, Int}
    mask = length(p.slots) - 1
    i = Int(tag) & mask
    return while true
        s = @inbounds p.slots[i + 1]
        if s == 0
            return (0, i + 1)
        end
        id = Int(s & 0xffffffff)
        if UInt32(s >> 32) == tag && samename(p, id, k)
            return (id, i + 1)
        end
        i = (i + 1) & mask
    end
end

function rehash!(p::NamePool)
    old = p.slots
    p.slots = zeros(UInt64, 2 * length(old))
    mask = length(p.slots) - 1
    for s in old
        if s == 0
            continue
        end
        i = Int(s >> 32) & mask
        while p.slots[i + 1] != 0
            i = (i + 1) & mask
        end
        p.slots[i + 1] = s
    end
    return
end

@inline function insertname!(p::NamePool, slot::Int, tag::UInt32, parent::Int32, label::Int, len::Int)::Int32
    id = length(p.parents) + 1
    push!(p.parents, parent)
    push!(p.labels, label)
    push!(p.lengths, len)
    @inbounds p.slots[slot] = (UInt64(tag) << 32) | UInt64(id)
    if 2 * id > length(p.slots)
        rehash!(p)
    end
    return Int32(id)
end

# Append `len` bytes to the pool and return their offset.
function pooltext!(p::NamePool, ptr::Ptr{UInt8}, len::Int)::Int
    offset = p.used
    if offset + len + 8 > length(p.bytes)
        resize!(p.bytes, max(2 * length(p.bytes), offset + len + 8))
    end
    GC.@preserve p unsafe_copyto!(pointer(p.bytes, offset + 1), ptr, len)
    p.used = offset + len
    return offset
end

# The name `parent.text`; `ptr` must stay valid for the call. `checked` is
# `Val(true)` unless the text is followed by at least seven readable bytes.
@inline function internname!(p::NamePool, parent::Int32, ptr::Ptr{UInt8}, len::Int, checked::Val)::Int32
    key = TextKey(parent, ptr, len)
    tag = texthash(key, checked)
    id, slot = lookupslot(p, tag, key)
    if id != 0
        return Int32(id)
    end
    return insertname!(p, slot, tag, parent, pooltext!(p, ptr, len), len)
end
@inline function internnumber!(p::NamePool, parent::Int32, value::Int)::Int32
    key = NumberKey(parent, value)
    tag = numberhash(key)
    id, slot = lookupslot(p, tag, key)
    if id != 0
        return Int32(id)
    end
    return insertname!(p, slot, tag, parent, -(value + 1), 0)
end
function internname!(p::NamePool, parent::Int32, text::String)
    return GC.@preserve text internname!(p, parent, pointer(text), sizeof(text), Val(true))
end

# Lookups by (parent, component) pair; the anonymous name has no parent.
function Base.get(p::NamePool, key::Tuple{Integer, Union{Int, String}}, default)
    parent, label = key
    id = if label isa String
        k = TextKey(Int32(parent), pointer(label), sizeof(label))
        GC.@preserve label first(lookupslot(p, texthash(k, Val(true)), k))
    else
        if !(label >= 0)
            return default
        end
        k = NumberKey(Int32(parent), label)
        first(lookupslot(p, numberhash(k), k))
    end
    return id == 0 ? default : Int32(id)
end
function Base.getindex(p::NamePool, key::Tuple{Integer, Union{Int, String}})
    id = get(p, key, Int32(0))
    if id == 0
        throw(KeyError(key))
    end
    return id
end
# The parent and component of a name.
function Base.getindex(p::NamePool, id::Integer)::Tuple{Int32, Union{Int, String}}
    label = p.labels[id]
    if label < 0
        return (p.parents[id], -(label + 1))
    end
    return (p.parents[id], String(p.bytes[(label + 1):(label + p.lengths[id])]))
end
