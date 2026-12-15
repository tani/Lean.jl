# Reserved address space for large untraced arrays that only grow.
#
# Growing an ordinary array allocates fresh pages and copies into them, so the
# kernel faults in every page of every intermediate size. A `Space` instead
# reserves one address range up front. Growth makes more of it usable and
# wraps a longer array around the same pages: nothing is copied, pages already
# touched stay mapped, and pages never touched arrive zeroed on first use.
# Arrays below `RESERVE_THRESHOLD` bytes, and platforms without `mmap`, keep
# ordinary arrays.

const RESERVE_THRESHOLD = 1 << 22
const RESERVE_BYTES = 1 << 36
const COMMIT_GRANULE = 1 << 21

@static if Sys.isunix()
    const PROT_NONE = Cint(0)
    const PROT_READ_WRITE = Cint(3)
    # Private anonymous memory, without swap reservation on Linux.
    const MAP_RESERVE = Sys.islinux() ? Cint(0x4022) : Cint(0x1002)
end
const MADV_POPULATE_WRITE = Cint(23)
const MADV_DONTNEED = Cint(4)

# One reserved range. The array that owns it starts at `base`; `usable` bytes
# are readable and writable and `dirty` bytes may hold nonzero data. Ranges
# left behind by relocation stay mapped until the space is finalized, so an
# array taken before growth stays readable.
mutable struct Space
    base::Ptr{Cvoid}
    reserved::Int
    usable::Int
    dirty::Int
    const retired::Vector{Tuple{Ptr{Cvoid}, Int}}
end
function Space()
    space = Space(C_NULL, 0, 0, 0, Tuple{Ptr{Cvoid}, Int}[])
    return finalizer(releasespace!, space)
end

function unmap(p::Ptr{Cvoid}, bytes::Int)
    @static if Sys.isunix()
        ccall(:munmap, Cint, (Ptr{Cvoid}, Csize_t), p, bytes)
    end
    return nothing
end
function releasespace!(space::Space)
    for (p, bytes) in space.retired
        unmap(p, bytes)
    end
    empty!(space.retired)
    if space.base != C_NULL
        unmap(space.base, space.reserved)
        space.base = C_NULL
    end
    return nothing
end

# Map `bytes` of inaccessible address space, or return C_NULL.
function reserverange(bytes::Int)::Ptr{Cvoid}
    @static if Sys.isunix()
        p = ccall(
            :mmap, Ptr{Cvoid}, (Ptr{Cvoid}, Csize_t, Cint, Cint, Cint, Int64),
            C_NULL, bytes, PROT_NONE, MAP_RESERVE, Cint(-1), Int64(0),
        )
        return p == Ptr{Cvoid}(typemax(UInt)) ? C_NULL : p
    else
        return C_NULL
    end
end

# Make the first `bytes` of the space usable; false when the system refuses.
function commit!(space::Space, bytes::Int)::Bool
    if bytes <= space.usable
        return true
    end
    target = min(space.reserved, cld(bytes, COMMIT_GRANULE) * COMMIT_GRANULE)
    @static if Sys.isunix()
        start, count = space.base + space.usable, Csize_t(target - space.usable)
        if ccall(:mprotect, Cint, (Ptr{Cvoid}, Csize_t, Cint), start, count, PROT_READ_WRITE) != 0
            return false
        end
        populate(start, count)
    end
    space.usable = target
    return true
end

# Fault in fresh pages for writing in one call. Tables read a slot before
# writing it, and a first read of an untouched page maps the zero page, so the
# write would fault a second time. Best effort: older kernels refuse the advice.
function populate(start::Ptr{Cvoid}, count::Csize_t)
    @static if Sys.islinux()
        ccall(:madvise, Cint, (Ptr{Cvoid}, Csize_t, Cint), start, count, MADV_POPULATE_WRITE)
    end
    return nothing
end

# The next capacity of a store array of `n` entries. In a space, growth copies
# nothing, so small steps keep the populated tail short. They start once even
# a column of 4-byte handles has its own space.
function nextcapacity(space::Space, n::Int)::Int
    small = (space.base == C_NULL || n < RESERVE_THRESHOLD >> 2)
    return small ? grownsize(n) : n + n >> 3
end

# Move the space to a fresh range of at least `bytes`, holding the bytes of `old`.
function relocate!(space::Space, old::Memory, bytes::Int)::Bool
    reserved = max(RESERVE_BYTES, nextpow(2, 2bytes))
    p = reserverange(reserved)
    if p == C_NULL
        return false
    end
    if space.base != C_NULL
        push!(space.retired, (space.base, space.reserved))
    end
    space.base, space.reserved, space.usable, space.dirty = p, reserved, 0, 0
    if !commit!(space, bytes)
        return false
    end
    if sizeof(old) > 0
        GC.@preserve old ccall(:memcpy, Ptr{Cvoid}, (Ptr{Cvoid}, Ptr{Cvoid}, Csize_t), p, pointer(old), sizeof(old))
    end
    space.dirty = sizeof(old)
    return true
end

# Whether `old` can grow to `bytes` inside the space, relocating it there first.
function placed!(space::Space, old::Memory, bytes::Int)::Bool
    if bytes < RESERVE_THRESHOLD
        return false
    end
    inplace = (space.base != C_NULL && UInt(pointer(old)) == UInt(space.base) && bytes <= space.reserved)
    if !inplace && !relocate!(space, old, bytes)
        return false
    end
    return commit!(space, bytes)
end

# `old` lengthened to `n` entries: its entries are kept and the new ones are zero.
# Within a space the result shares storage with `old`.
function extend(space::Space, old::Memory{T}, n::Int)::Memory{T} where {T}
    bytes = n * sizeof(T)
    if !placed!(space, old, bytes)
        new = Memory{T}(undef, n)
        copyto!(new, 1, old, 1, length(old))
        return zerofill!(new, length(old))
    end
    stale = min(space.dirty, bytes) - sizeof(old)
    if stale > 0
        ccall(:memset, Ptr{Cvoid}, (Ptr{Cvoid}, Cint, Csize_t), space.base + sizeof(old), 0, stale)
    end
    space.dirty = max(space.dirty, bytes)
    return unsafe_wrap(Memory{T}, Ptr{T}(space.base), n; own = false)
end

# `old` lengthened to `n` entries keeping the first `used`; the rest are unspecified.
function lengthened(space::Space, old::Memory{T}, n::Int, used::Integer)::Memory{T} where {T}
    if !placed!(space, old, n * sizeof(T))
        return regrow(old, n, used)
    end
    space.dirty = max(space.dirty, n * sizeof(T))
    return unsafe_wrap(Memory{T}, Ptr{T}(space.base), n; own = false)
end

# A zeroed array of `n` entries replacing `old`, reusing the space's storage
# when `old` lives there. Shrinking keeps the tail's pages for later growth.
function vacated(space::Space, old::Memory{T}, n::Int)::Memory{T} where {T}
    if space.base == C_NULL || UInt(pointer(old)) != UInt(space.base) || n * sizeof(T) > space.usable
        return zeromemory(T, n)
    end
    return zerofill!(unsafe_wrap(Memory{T}, Ptr{T}(space.base), n; own = false))
end

# A copy of `old` in the scratch space, valid until the scratch is next used.
function scratchcopy(scratch::Space, old::Memory{T})::Memory{T} where {T}
    empty = unsafe_wrap(Memory{T}, Ptr{T}(scratch.base), 0; own = false)
    if !placed!(scratch, empty, max(sizeof(old), RESERVE_THRESHOLD))
        return copy(old)
    end
    scratch.dirty = max(scratch.dirty, sizeof(old))
    staged = unsafe_wrap(Memory{T}, Ptr{T}(scratch.base), length(old); own = false)
    return copyto!(staged, 1, old, 1, length(old))
end

# Return a scratch space's pages to the system once its copy is consumed. The
# range stays usable; on Linux it reads as zero afterwards.
function release!(scratch::Space)
    @static if Sys.islinux()
        if scratch.dirty > 0
            ccall(:madvise, Cint, (Ptr{Cvoid}, Csize_t, Cint), scratch.base, scratch.usable, MADV_DONTNEED)
            scratch.dirty = 0
        end
    end
    return nothing
end

# The entries to reinsert and a vacant table of `n` slots for them. A large
# table grows in place, its entries first staged in the scratch space.
function regrown(space::Space, scratch::Space, old::Memory{T}, n::Int) where {T}
    if n * sizeof(T) < RESERVE_THRESHOLD
        return old, zeromemory(T, n)
    end
    staged = scratchcopy(scratch, old)
    new = extend(space, old, n)
    return staged, zerofill!(new, 0, length(old))
end
