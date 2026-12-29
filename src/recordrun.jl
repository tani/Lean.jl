# Dense run loop for canonical lean4export records. Each record verifies
# every byte it consumes; other layouts, sparse numbering and saturated
# supports end the run before any change, so the single-record path and the
# general reader keep their verdicts.

const T_LAMTAIL = Token("lam\":{\"binderInfo\":\"")
const NODE_BYTES = sizeof(Node)

# Node layout: tag, flags, packed and a in the first machine word, b and c in
# the second. All field offsets are even and the array keeps 16-byte strides.
@inline function loadnode(np::Ptr{UInt8}, i::Int)
    return unsafe_load(Ptr{Node}(np + NODE_BYTES * i))
end
@inline function storenode!(np::Ptr{UInt8}, i::Int, n::Node)
    return unsafe_store!(Ptr{Node}(np + NODE_BYTES * i), n)
end
@inline function loadmask(mp::Ptr{UInt8}, i::Int)::UInt64
    return unsafe_load(Ptr{UInt64}(mp + 8 * i))
end
@inline function storemask!(mp::Ptr{UInt8}, i::Int, v::UInt64)
    return unsafe_store!(Ptr{UInt64}(mp + 8 * i), v)
end

@inline wideval(::Val{w}) where {w} = w == 9 ? Val(true) : Val(false)

# Values of an eight-digit (or nine-digit in wide mode) field word, keeping
# the word loaded by `digitfields` when there is no ninth digit to split.
@inline function fieldparts(w::UInt64, ptr::Ptr{UInt8}, n::Int, ::Val{W}) where {W}
    if W && n == 9
        return (load64(ptr + 1) & DIGIT_BITS), (Int(unsafe_load(ptr)) - 48) * 100_000_000
    end
    return (w & DIGIT_BITS) << (8 * (8 - n)), 0
end
# Only the single-word delimiters T_FN and T_IE occur within a dense pair.
@inline function shorttoken(base, p, t)
    return ((load64(base + (p - 1)) ⊻ t.words[1]) & t.masks[1]) == 0
end

# The values `A,"fn":F,"ie":` after `"arg":` and the offset after them, or zeros.
@inline function densefields(base::Ptr{UInt8}, p::Int, wide::Val{W}) where {W}
    na, nf, w1, w2 = digitfields(base, p, wide)
    q = p + na + T_FN.len
    limit = 8 + W
    if !(1 <= na <= limit && 1 <= nf <= limit)
        return (0, 0, 0)
    end
    if !(shorttoken(base, p + na, T_FN) && shorttoken(base, q + nf, T_IE))
        return (0, 0, 0)
    end
    x, y = base + (p - 1), base + (q - 1)
    if ((w1 & 0xff) == 0x30 && na > 1) || ((w2 & 0xff) == 0x30 && nf > 1)
        return (0, 0, 0)
    end
    ax, ah = fieldparts(w1, x, na, wide)
    fx, fh = fieldparts(w2, y, nf, wide)
    a, f = decimalpair(ax, fx)
    return a + ah, f + fh, q + nf + T_IE.len
end

# Match the predicted ID digits at `p` followed by the two `suffix` bytes
# (low byte first); return the offset after them, or zero.
@inline function matchidsuffix(
        base::Ptr{UInt8}, p::Int, prefix::UInt64, lo::Int,
        width::Int, suffix::UInt16
    )::Int
    if width == 9
        if unsafe_load(base + p - 1) != prefix >> 32
            return 0
        end
        prefix &= 0xffffffff
        p += 1
    end
    digits = prefix | (UInt64(@inbounds DECIMAL4[lo + 1]) << 32)
    return matchidword(base + (p - 1), digits, p, width, suffix)
end
@inline function matchidword(q::Ptr{UInt8}, digits::UInt64, p::Int, width::Int, suffix::UInt16)::Int
    if width == 6
        expected = (digits >> 16) | (UInt64(suffix) << 48)
        return load64(q) == expected ? p + 8 : 0
    end
    if width == 7
        expected = (digits >> 8) | (UInt64(suffix & 0xff) << 56)
        if load64(q) != expected || unsafe_load(q + 8) != UInt8(suffix >> 8)
            return 0
        end
        return p + 9
    end
    if load64(q) != digits || ltoh(unsafe_load(Ptr{UInt16}(q + 8))) != suffix
        return 0
    end
    return p + 10
end

# The decimal index at `p` and the offset after it for at most `8 + wide`
# digits, or (0, 0). JSON forbids leading zeroes.
@inline function denseeight(base::Ptr{UInt8}, p::Int, ::Val{W}, x::Int, c::UInt8) where {W}
    if !digit(c)
        return (x, p + 8)
    end
    if !W || digit(byteat(base, p + 9))
        return (0, 0)
    end
    return (10x + Int(c) - 48, p + 9)
end
@inline function denseindex(base::Ptr{UInt8}, p::Int, wide::Val{W}) where {W}
    w = load64(base + (p - 1))
    n = leadingdigits(w)
    if n == 0 || (n > 1 && (w & 0xff) == 0x30)
        return (0, 0)
    end
    if n < 8
        return (swardigits((w & DIGIT_BITS) << (8 * (8 - n))), p + n)
    end
    return denseeight(base, p, wide, swardigits(w & DIGIT_BITS), byteat(base, p + 8))
end

@inline function appflags(f0::UInt64, a0::UInt64)::UInt8
    ff = UInt8((f0 >> 8) & 0xff)
    fa = UInt8((a0 >> 8) & 0xff)
    spine = min(Int(ff >> 3) + 1, SPINE_LIMIT)
    return UInt8((spine << 3) | (ff & fa & CLOSED) | ((ff | fa) & (LEVELDEP | READSZERO)))
end
@inline function appoperand(a0::UInt64)::Int32
    ta = UInt8(a0 & 0xff)
    fa = UInt8((a0 >> 8) & 0xff)
    if ta == 0
        return reinterpret(Int32, UInt32(a0 >> 32)) + Int32(1)
    end
    return CACHED_OPERAND | Int32(fa & (CLOSED | LEVELDEP))
end
@inline function storewords!(np::Ptr{UInt8}, id::Int, w0::UInt64, w1::UInt64)
    p = np + NODE_BYTES * id
    unsafe_store!(Ptr{UInt64}(p), w0)
    return unsafe_store!(Ptr{UInt64}(p + 8), w1)
end
@inline function storeapp!(np::Ptr{UInt8}, mp::Ptr{UInt8}, id::Int, fn::Int, arg::Int)::Bool
    f0 = unsafe_load(Ptr{UInt64}(np + NODE_BYTES * fn))
    a0 = unsafe_load(Ptr{UInt64}(np + NODE_BYTES * arg))
    fm = f0 & 0xffff0000
    pk = max(fm, a0 & 0xffff0000)
    if pk >= 0xfffc0000
        return false
    end
    if (f0 & 0xff) == UInt8(App) && (fm & 0x00030000) < 0x00020000
        unsafe_store!(Ptr{UInt64}(np + NODE_BYTES * fn), f0 + 0x00010000)
    end
    fl = appflags(f0, a0)
    code = appoperand(a0)
    storemask!(mp, id, loadmask(mp, fn) | loadmask(mp, arg))
    w0 = UInt64(UInt8(App)) | UInt64(fl) << 8 | (pk & 0xfffc0000) | UInt64(fn + 1) << 32
    w1 = UInt64(arg + 1) | UInt64(reinterpret(UInt32, code)) << 32
    storewords!(np, id, w0, w1)
    return true
end

@inline function underbinder_mask(mask::UInt64, sup::Int32)::UInt64
    return (mask >> 1) | (UInt64(sup > 64) << 63)
end
@inline function storebinder!(
        np::Ptr{UInt8}, mp::Ptr{UInt8}, id::Int, tag::TermTag,
        type::Int, body::Int
    )::Bool
    dnode = loadnode(np, type)
    bnode = loadnode(np, body)
    dsup = Int32(dnode.packed >> 2)
    bsup = Int32(bnode.packed >> 2)
    if dsup == SUPPORT_SATURATED || bsup == SUPPORT_SATURATED
        return false
    end
    mask = loadmask(mp, type) | underbinder_mask(loadmask(mp, body), bsup)
    sup = max(dsup, bsup - Int32(1))
    dep = (dnode.flags | bnode.flags) & LEVELDEP
    flags = UInt8((sup == 0 ? CLOSED : 0) | dep | (isodd(mask) ? READSZERO : 0))
    storemask!(mp, id, mask)
    storenode!(np, id, Node(tag, flags, packedsupport(sup), Int32(type + 1), Int32(body + 1), Int32(0)))
    return true
end

@inline function leveldependence(e::ExportEnv)::Bool
    hasparams = e.universes.hasparams
    for l in e.levelbuf
        if @inbounds hasparams[l]
            return true
        end
    end
    return false
end
@inline function storeconst!(
        e::ExportEnv, np::Ptr{UInt8}, mp::Ptr{UInt8}, id::Int,
        name::Int, dependsparams::Bool
    )
    lv = levelsid(e, e.levelbuf)
    flags = UInt8(CLOSED | (dependsparams ? LEVELDEP : 0))
    node = Node(ConstTerm, flags, UInt16(0), e.names[name + 1], lv, Int32(0))
    storemask!(mp, id, UInt64(0))
    storenode!(np, id, node)
    return nothing
end

# Offset after `<binderInfo>","body":`, or zero.
@inline function binderkindrun(base::Ptr{UInt8}, p::Int)::Int
    c = byteat(base, p)
    if c == UInt8('d')
        return hastoken(base, p, T_DEFAULT) ? p + T_DEFAULT.len : 0
    end
    if c == UInt8('i')
        if byteat(base, p + 1) == UInt8('m')
            return hastoken(base, p, T_IMPLICIT) ? p + T_IMPLICIT.len : 0
        end
        return hastoken(base, p, T_INST_IMPLICIT) ? p + T_INST_IMPLICIT.len : 0
    end
    if c == UInt8('s') && hastoken(base, p, T_STRICT_IMPLICIT)
        return p + T_STRICT_IMPLICIT.len
    end
    return 0
end
# Match `<binderInfo>","body":B,"name":N,"type":T` and return (B, N, T, offset after T).
@inline function binderfieldsrun(base::Ptr{UInt8}, p::Int, wide::Val{W}) where {W}
    i = binderkindrun(base, p)
    if i == 0
        return (0, 0, 0, 0)
    end
    body, i = denseindex(base, i, wide)
    if i == 0 || load64(base + (i - 1)) != T_NAME.words[1]
        return (0, 0, 0, 0)
    end
    name, i = denseindex(base, i + T_NAME.len, wide)
    if i == 0 || load64(base + (i - 1)) != T_TYPE.words[1]
        return (0, 0, 0, 0)
    end
    typ, i = denseindex(base, i + T_TYPE.len, wide)
    return (body, name, typ, i)
end

@inline function runapp!(
        base::Ptr{UInt8}, np::Ptr{UInt8}, mp::Ptr{UInt8}, p::Int,
        id::Int, prefix::UInt64, first::Int, width::Val{W}
    ) where {W}
    if load64(base + (p - 1)) != T_APP.words[1]
        return 0
    end
    return runappbody!(base, np, mp, p, id, prefix, first, width)
end
@inline function runappbody!(
        base::Ptr{UInt8}, np::Ptr{UInt8}, mp::Ptr{UInt8}, p::Int,
        id::Int, prefix::UInt64, first::Int, width::Val{W}
    ) where {W}
    if ((load64(base + p + 7) ⊻ T_APP.words[2]) & T_APP.masks[2]) != 0
        return 0
    end
    arg, fn, start = densefields(base, p + T_APP.len, wideval(width))
    if start == 0 || max(arg, fn) >= id
        return 0
    end
    q = matchidsuffix(base, start, prefix, id - first, W, 0x0a7d)
    if q == 0
        return 0
    end
    return storeapp!(np, mp, id, fn, arg) ? q : 0
end
@inline function runforall!(
        base::Ptr{UInt8}, np::Ptr{UInt8}, mp::Ptr{UInt8}, p::Int,
        id::Int, prefix::UInt64, first::Int, width::Val{W}, names
    ) where {W}
    if !hastoken(base, p, T_FORALL)
        return 0
    end
    body, name, typ, i = binderfieldsrun(base, p + T_FORALL.len, wideval(width))
    if i == 0 || !hastoken(base, i, T_IE)
        return 0
    end
    q = matchidsuffix(base, i + T_IE.len, prefix, id - first, W, 0x0a7d)
    if q == 0 || max(body, typ) >= id || name >= length(names)
        return 0
    end
    return storebinder!(np, mp, id, Pi, typ, body) ? q : 0
end
@inline function runlam!(
        base::Ptr{UInt8}, np::Ptr{UInt8}, mp::Ptr{UInt8}, p::Int,
        id::Int, prefix::UInt64, first::Int, width::Val{W}, names
    ) where {W}
    if !hastoken(base, p, T_IE_OPEN)
        return 0
    end
    i = matchidsuffix(base, p + T_IE_OPEN.len, prefix, id - first, W, 0x222c)
    if i == 0 || !hastoken(base, i, T_LAMTAIL)
        return 0
    end
    body, name, typ, j = binderfieldsrun(base, i + T_LAMTAIL.len, wideval(width))
    if j == 0 || !hastoken(base, j, T_END2)
        return 0
    end
    if max(body, typ) >= id || name >= length(names)
        return 0
    end
    return storebinder!(np, mp, id, Lam, typ, body) ? j + T_END2.len : 0
end
@inline function consthead!(e::ExportEnv, base, p, width::Val{W}) where {W}
    if !hastoken(base, p, T_CONST)
        return (0, 0, false)
    end
    name, i = denseindex(base, p + T_CONST.len, wideval(width))
    if i == 0 || !hastoken(base, i, T_US)
        return (0, 0, false)
    end
    i = levellist!(e, base, i + T_US.len)
    if i == 0 || !hastoken(base, i, T_IE)
        return (0, 0, false)
    end
    return (name, i + T_IE.len, true)
end
@inline function runconst!(
        e::ExportEnv, np::Ptr{UInt8}, mp::Ptr{UInt8}, base::Ptr{UInt8},
        p::Int, id::Int, prefix::UInt64, first::Int, width::Val{W}
    ) where {W}
    name, start, ok = consthead!(e, base, p, width)
    if !ok
        return 0
    end
    q = matchidsuffix(base, start, prefix, id - first, W, 0x0a7d)
    if q == 0 || name >= length(e.names)
        return 0
    end
    storeconst!(e, np, mp, id, name, leveldependence(e))
    return q
end

@inline function runindexed!(
        e::ExportEnv, base::Ptr{UInt8}, np::Ptr{UInt8}, mp::Ptr{UInt8},
        p::Int, id::Int, prefix::UInt64, first::Int, width::Val{W}
    ) where {W}
    c = byteat(base, p + 3)
    if c == UInt8('e')
        return (runlam!(base, np, mp, p, id, prefix, first, width, e.names), true)
    end
    if c == UInt8('n')
        return (fastname!(e, base, p), false)
    end
    if c == UInt8('l')
        return (fastlevel!(e, base, p), false)
    end
    return (0, false)
end
@inline function nextrecord!(
        e::ExportEnv, base::Ptr{UInt8}, np::Ptr{UInt8}, mp::Ptr{UInt8},
        p::Int, id::Int, prefix::UInt64, first::Int, width::Val{W}
    ) where {W}
    c = byteat(base, p + 2)
    if c == UInt8('a')
        return (runapp!(base, np, mp, p, id, prefix, first, width), true)
    end
    if c == UInt8('f')
        return (runforall!(base, np, mp, p, id, prefix, first, width, e.names), true)
    end
    if c == UInt8('c')
        return (runconst!(e, np, mp, base, p, id, prefix, first, width), true)
    end
    if c == UInt8('i')
        return runindexed!(e, base, np, mp, p, id, prefix, first, width)
    end
    return (0, false)
end
@inline function fillrun!(e::ExportEnv, base, p, last, id, limit, prefix, first, width::Val{W}, np, mp) where {W}
    lines = 0
    while (p <= last && id < limit)
        while (p <= last && id < limit && load64(base + (p - 1)) == T_APP.words[1])
            q = runappbody!(base, np, mp, p, id, prefix, first, width)
            if q == 0
                return p, id, lines
            end
            p, id, lines = q, id + 1, lines + 1
        end
        while (p <= last && id < limit && load64(base + (p - 1)) != T_APP.words[1])
            q, added = nextrecord!(e, base, np, mp, p, id, prefix, first, width)
            if q == 0
                return p, id, lines
            end
            p, id, lines = q, id + (added ? 1 : 0), lines + 1
        end
    end
    return p, id, lines
end

# Run the dense records at `p` until the block ends or a record needs the
# single-record path; node and mask arrays are exact on every return.
@noinline function fastexpressions!(
        e::ExportEnv, base::Ptr{UInt8}, p::Int, last::Int,
        id::Int, width::Val{W}
    ) where {W}
    hi, lo = divrem(id, 10000)
    prefix = appprefix(hi)
    first = id - lo
    nextwidth = W == 6 ? 1_000_000 : W == 7 ? 10_000_000 : W == 8 ? 100_000_000 : 1_000_000_000
    limit = min(first + 10000, nextwidth, id + (last - p + 1) ÷ 18 + 1)
    nodes, masks = e.nodes, e.masks
    resize!(nodes, limit)
    resize!(masks, limit)
    q, count, lines = fillrun!(
        e, base, p, last, id, limit, prefix, first, width, Ptr{UInt8}(e.nodeptr), Ptr{UInt8}(e.maskptr)
    )
    resize!(nodes, count)
    resize!(masks, count)
    return (q, lines)
end
@inline function fastwidth(e::ExportEnv, base::Ptr{UInt8}, p::Int, last::Int, id::Int)
    if id < 1_000_000
        return fastexpressions!(e, base, p, last, id, Val(6))
    end
    if id < 10_000_000
        return fastexpressions!(e, base, p, last, id, Val(7))
    end
    if id < 100_000_000
        return fastexpressions!(e, base, p, last, id, Val(8))
    end
    return fastexpressions!(e, base, p, last, id, Val(9))
end
@noinline function fastrun!(e::ExportEnv, base::Ptr{UInt8}, p::Int, last::Int)::Tuple{Int, Int}
    id = length(e.nodes)
    if !(100_000 <= id < 1_000_000_000) || e.termids.firstgap != typemax(Int32)
        return (p, 0)
    end
    if e.nameids.firstgap != typemax(Int32) || e.levelids.firstgap != typemax(Int32)
        return (p, 0)
    end
    return fastwidth(e, base, p, last, id)
end
