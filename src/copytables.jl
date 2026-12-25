# Constant tables and slot layouts of the code in copies.jl.

# A node seen by its operands: each is the first copy of the operand and the
# variables it reads, counted among those of the node.
struct CopySlot
    a::UInt64
    b::UInt64
    id::UInt32
    tag::UInt32
end
# The table of first copies grows with the export up to this size, then forgets entries on collisions.
const COPY_SLOTS = 1 << 25

# Shuffle controls that pack chosen words of a 16-byte block: entry `16c + m` moves the words in the
# bits of `m`, in order, to the places from `c` on and clears the rest. Entry `m` of the table after
# it covers the same words with ones.
function packtables()
    table = Memory{UInt8}(undef, 16 * 96)
    fill!(table, 0x80)
    for c in 0:4, m in 0:15
        to = c
        for i in filter(i -> isodd(m >> i), 0:3)
            if to < 4
                table[256c + 16m + 4to .+ (1:4)] .= UInt8.(4i .+ (0:3))
            end
            to += 1
        end
    end
    for m in 0:15, i in 0:3
        table[1280 + 16m + 4i .+ (1:4)] .= isodd(m >> i) ? 0xff : 0x00
    end
    return table
end
const PACKS = packtables()
const PACK_STRIDE = 256
const COVER_OFFSET = 1280
