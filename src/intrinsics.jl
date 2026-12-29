# Hardware CRC instructions use the raw running state. Julia's CRC32C
# routine complements it at both ends. Feed the low byte first on all CPUs.
# Keep the fallback out of the small hash functions that inline crcstep.
@noinline portablecrc(h, x) = ~Base._crc32c(htol(x), ~h)

@static if isdefinedglobal(Base, Symbol("@cpu_supports"))
    @inline function crcstep(h::UInt32, x::UInt32)::UInt32
        if Base.@cpu_supports x86_64 crc32
            return ccall("llvm.x86.sse42.crc32.32.32", llvmcall, UInt32, (UInt32, UInt32), h, x)
        elseif Base.@cpu_supports aarch64 crc
            return ccall("llvm.aarch64.crc32cw", llvmcall, UInt32, (UInt32, UInt32), h, x)
        end
        return portablecrc(h, x)
    end
    @inline function crcstep(h::UInt32, x::UInt64)::UInt32
        if Base.@cpu_supports x86_64 crc32
            return ccall("llvm.x86.sse42.crc32.64.64", llvmcall, UInt64, (UInt64, UInt64), h, x) % UInt32
        elseif Base.@cpu_supports aarch64 crc
            return ccall("llvm.aarch64.crc32cx", llvmcall, UInt32, (UInt32, UInt64), h, x)
        end
        return portablecrc(h, x)
    end
else
    crcstep(h, x) = portablecrc(h, x)
end

# Combine adjacent Int16 lanes as scale * high + low.
@static if Sys.ARCH === :x86_64 && isdefinedglobal(Base, Symbol("@cpu_supports"))
    @inline function decimalgroups(pairs, scale)
        weights = ntuple(i -> VecElement(Int16(isodd(i) ? scale : 1)), Val(8))
        return ccall(
            "llvm.x86.sse2.pmadd.wd", llvmcall, NTuple{4, VecElement{Int32}},
            (NTuple{8, VecElement{Int16}}, NTuple{8, VecElement{Int16}}), pairs, weights,
        )
    end

    # Each word contains eight zero-padded decimal digits in byte order.
    # Groups of four are at most 9999, so the signed pack never saturates.
    @inline function decimalpair(x::UInt64, y::UInt64)
        if !(Base.@cpu_supports x86_64 ssse3)
            return scalardigits(x), scalardigits(y)
        end
        bytes = reinterpret(NTuple{16, VecElement{UInt8}}, (x, y))
        tens = ntuple(i -> VecElement(Int8(isodd(i) ? 10 : 1)), Val(16))
        pairs = ccall(
            "llvm.x86.ssse3.pmadd.ub.sw.128", llvmcall, NTuple{8, VecElement{Int16}},
            (NTuple{16, VecElement{UInt8}}, NTuple{16, VecElement{Int8}}), bytes, tens,
        )
        groups = decimalgroups(pairs, 100)
        packed = ccall(
            "llvm.x86.sse2.packssdw.128", llvmcall, NTuple{8, VecElement{Int16}},
            (NTuple{4, VecElement{Int32}}, NTuple{4, VecElement{Int32}}), groups, groups,
        )
        ids = decimalgroups(packed, 10000)
        return Int(ids[1].value), Int(ids[2].value)
    end
else
    decimalpair(x, y) = (scalardigits(x), scalardigits(y))
end

# Digit counts of the two fields at `p` and after the six-byte separator,
# with the eight-byte words starting each field.
@static if Sys.ARCH === :x86_64
    # Block padding makes this unaligned 32-byte load valid. Bit i marks a
    # non-digit at offset i. Unsigned subtraction wraps for bytes below '0'.
    @inline function nondigits32(ptr::Ptr{UInt8})
        bytes = unsafe_load(Ptr{NTuple{32, VecElement{UInt8}}}(ptr))
        bits = ntuple(i -> UInt32(bytes[i].value - 0x30 > 0x09) << (i - 1), Val(32))
        return reduce(|, bits)
    end
    @inline function digitfields(base::Ptr{UInt8}, p::Int, ::Val{W}) where {W}
        mask = nondigits32(base + (p - 1))
        na = Int(trailing_zeros(mask))
        nf = Int(trailing_zeros(mask >> (na + T_FN.len)))
        x, y = base + (p - 1), base + (p + na + T_FN.len - 1)
        return (na, nf, load64(x), load64(y))
    end
else
    @inline function digitfields(base::Ptr{UInt8}, p::Int, ::Val{W}) where {W}
        x = base + (p - 1)
        w1 = load64(x)
        a = leadingdigits(w1)
        if W && a == 8 && digit(byteat(base, p + 8))
            a = 9
        end
        y = base + (p + a + T_FN.len - 1)
        w2 = load64(y)
        b = leadingdigits(w2)
        if W && b == 8 && digit(byteat(base, p + a + T_FN.len + 8))
            b = 9
        end
        return (a, b, w1, w2)
    end
end

# Permute the bytes of `x` by the indices in `i`; an index of 0x80 gives zero.
const Vec16 = NTuple{16, VecElement{UInt8}}
@noinline function portableshuffle(x::Vec16, i::Vec16)::Vec16
    return ntuple(j -> VecElement(i[j].value < 0x10 ? x[i[j].value + 1].value : 0x00), Val(16))
end
# The bits of `x` in the places set in `m`, packed together. `x` is a subset of `m`.
# Each set bit of `x` moves to its rank among the set bits of `m`.
@inline function portableextract(x::UInt64, m::UInt64)::UInt64
    r = UInt64(0)
    while !iszero(x)
        b = x & -x
        x ⊻= b
        r |= UInt64(1) << count_ones(m & (b - UInt64(1)))
    end
    return r
end
# BEXT is PEXT on each lane of a scalable vector; lane zero holds the word. The function takes the
# target features of its caller, so it is only reached where they include SVE bit permutation.
const BEXT_IR = """
declare <vscale x 2 x i64> @llvm.aarch64.sve.bext.x.nxv2i64(<vscale x 2 x i64>, <vscale x 2 x i64>)
define i64 @entry(i64 %0, i64 %1) #0 {
  %x = insertelement <vscale x 2 x i64> poison, i64 %0, i64 0
  %m = insertelement <vscale x 2 x i64> poison, i64 %1, i64 0
  %r = call <vscale x 2 x i64> @llvm.aarch64.sve.bext.x.nxv2i64(<vscale x 2 x i64> %x, <vscale x 2 x i64> %m)
  %v = extractelement <vscale x 2 x i64> %r, i64 0
  ret i64 %v
}
attributes #0 = { alwaysinline }
"""
# Apple CPUs lack this feature, and Julia 1.14.0-rc2 aborts in LLVM when it compiles the unused branch
# into the package image ("Scalarization of scalable vectors is not supported").
@static if Sys.ARCH === :aarch64 && !Sys.isapple() && isdefinedglobal(Base, Symbol("@cpu_supports"))
    @inline function extractbits(x::UInt64, m::UInt64)::UInt64
        if Base.@cpu_supports aarch64 "sve-bitperm"
            return Base.llvmcall((BEXT_IR, "entry"), UInt64, Tuple{UInt64, UInt64}, x, m)
        end
        return portableextract(x, m)
    end
elseif isdefinedglobal(Base, Symbol("@cpu_supports"))
    @inline function extractbits(x::UInt64, m::UInt64)::UInt64
        if Base.@cpu_supports x86_64 bmi2
            return ccall("llvm.pext.i64", llvmcall, UInt64, (UInt64, UInt64), x, m)
        end
        return portableextract(x, m)
    end
else
    extractbits(x::UInt64, m::UInt64) = portableextract(x, m)
end
@static if isdefinedglobal(Base, Symbol("@cpu_supports"))
    @inline function shufflebytes(x::Vec16, i::Vec16)::Vec16
        if Base.@cpu_supports x86_64 ssse3
            return ccall("llvm.x86.ssse3.pshuf.b.128", llvmcall, Vec16, (Vec16, Vec16), x, i)
        elseif Base.@cpu_supports aarch64 neon
            return ccall("llvm.aarch64.neon.tbl1.v16i8", llvmcall, Vec16, (Vec16, Vec16), x, i)
        end
        return portableshuffle(x, i)
    end
else
    shufflebytes(x::Vec16, i::Vec16) = portableshuffle(x, i)
end
