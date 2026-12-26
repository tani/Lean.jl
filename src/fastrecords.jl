# Match the compact records produced by lean4export in place. Each matcher
# takes the buffer address and a one-based record offset. It returns the
# offset after the newline, or zero when the layout or references require
# the general reader, which also reports malformed records.

# A literal of at most 32 bytes, compared a word at a time. The words after the
# literal's end are masked, so the buffer must be readable that far.
struct Token
    words::NTuple{4, UInt64}
    masks::NTuple{4, UInt64}
    len::Int
end
function Token(text::String)
    n = sizeof(text)
    if !(n <= 32)
        throw(ArgumentError("token longer than 32 bytes"))
    end
    function byte(j, full)
        return j <= n ? full : zero(full)
    end
    function word(k)
        return foldr((j, w) -> (w << 8) | byte(j, UInt64(codeunit(text, min(j, n)))), (8k - 7):(8k); init = UInt64(0))
    end
    function mask(k)
        return foldr((j, w) -> (w << 8) | byte(j, UInt64(0xff)), (8k - 7):(8k); init = UInt64(0))
    end
    return Token(ntuple(word, 4), ntuple(mask, 4), n)
end

# Token words and packed decimal groups put the first input byte in the low bits.
@inline function load64(q::Ptr{UInt8})
    return ltoh(unsafe_load(Ptr{UInt64}(q)))
end
@inline function byteat(base::Ptr{UInt8}, p::Int)
    return unsafe_load(base + (p - 1))
end

# Whether token `t` occurs at offset `p`.
@inline function hastoken(base::Ptr{UInt8}, p::Int, t::Token)::Bool
    q = base + (p - 1)
    d = (load64(q) ⊻ t.words[1]) & t.masks[1]
    d |= (load64(q + 8) ⊻ t.words[2]) & t.masks[2]
    d |= (load64(q + 16) ⊻ t.words[3]) & t.masks[3]
    d |= (load64(q + 24) ⊻ t.words[4]) & t.masks[4]
    return d == 0
end

# The number of ASCII digits starting the little-endian word. A carry out of
# a byte only reaches later bytes, after the first non-digit.
@inline function leadingdigits(word::UInt64)::Int
    x = word ⊻ 0x3030303030303030
    nondigit = (x | (x + 0x0606060606060606)) & 0xf0f0f0f0f0f0f0f0
    return trailing_zeros(nondigit) >> 3
end
@inline digit(c::UInt8) = c - 0x30 <= 0x09
# The value of eight decimal digits, one per byte, most significant first.
@inline function scalardigits(digits::UInt64)::Int
    # Form four pairs. Two independent products accumulate the alternating
    # pairs at their decimal weights in the high word, without low-word carry.
    pairs = digits * UInt64(10) + (digits >> 8)
    mask = 0x000000ff000000ff
    odd = (pairs & mask) * ((UInt64(1_000_000) << 32) + UInt64(100))
    even = ((pairs >> 16) & mask) * ((UInt64(10_000) << 32) + UInt64(1))
    return Int((odd + even) >> 32)
end
@inline swardigits(digits::UInt64) = first(decimalpair(digits, UInt64(0)))
const DIGIT_BITS = 0x0f0f0f0f0f0f0f0f

# The decimal index at offset `p` and the offset after it, which is zero when
# no valid index below typemax(Int32) starts there (JSON allows no leading zeros).
@inline function index(base::Ptr{UInt8}, p::Int)::Tuple{Int, Int}
    w = load64(base + (p - 1))
    n = leadingdigits(w)
    if n == 0
        return (0, 0)
    end
    if n > 1 && (w & 0xff) == 0x30
        return (0, 0)
    end
    if n < 8
        return (swardigits((w & DIGIT_BITS) << (8 * (8 - n))), p + n)
    end
    return longindex(base, p + 8, swardigits(w & DIGIT_BITS))
end
# Nine or ten digits: the eight digits before `p` have value `x`.
@noinline function longindex(base::Ptr{UInt8}, p::Int, x::Int)::Tuple{Int, Int}
    d = Int(byteat(base, p)) - 48
    if !(0 <= d <= 9)
        return (x, p)
    end
    x = 10x + d
    d = Int(byteat(base, p + 1)) - 48
    if !(0 <= d <= 9)
        return (x, p + 1)
    end
    x = 10x + d
    d = Int(byteat(base, p + 2)) - 48
    if !(0 <= d <= 9)
        return x < typemax(Int32) ? (x, p + 2) : (0, 0)
    end
    return (0, 0)
end

const POWERS10 = (10, 100, 1000, 10_000, 100_000, 1_000_000, 10_000_000)
# A decimal value of at most eighteen digits and the offset after it, or
# (0, 0). Name components may exceed the Int32 range of export IDs.
@inline function wideindex(base::Ptr{UInt8}, p::Int)::Tuple{Int, Int}
    w = load64(base + (p - 1))
    n = leadingdigits(w)
    if n == 0 || (n > 1 && (w & 0xff) == 0x30)
        return (0, 0)
    end
    if n < 8
        return (swardigits((w & DIGIT_BITS) << (8 * (8 - n))), p + n)
    end
    return widetail(base, p + 8, swardigits(w & DIGIT_BITS))
end
# Up to ten more digits follow the eight digits of value `x` before `p`.
function widetail(base::Ptr{UInt8}, p::Int, x::Int)::Tuple{Int, Int}
    w = load64(base + (p - 1))
    n = leadingdigits(w)
    if n == 0
        return (x, p)
    end
    if n < 8
        return (x * POWERS10[n] + swardigits((w & DIGIT_BITS) << (8 * (8 - n))), p + n)
    end
    return wideends(base, p + 8, x * 100_000_000 + swardigits(w & DIGIT_BITS))
end
# The up to two digits after the sixteen digits of value `x` before `p`.
function wideends(base::Ptr{UInt8}, p::Int, x::Int)::Tuple{Int, Int}
    d = Int(byteat(base, p)) - 48
    if !(0 <= d <= 9)
        return (x, p)
    end
    x = 10x + d
    d = Int(byteat(base, p + 1)) - 48
    if !(0 <= d <= 9)
        return (x, p + 1)
    end
    return byteat(base, p + 2) - 0x30 <= 0x09 ? (0, 0) : (10x + d, p + 2)
end

# Four zero-padded decimal digits packed in input byte order.
const DECIMAL4 = let table = Memory{UInt32}(undef, 10000)
    for x in 0:9999
        a, b = divrem(x, 100)
        c, d = divrem(a, 10)
        e, f = divrem(b, 10)
        table[x + 1] = UInt32(c + 48) | (UInt32(d + 48) << 8) | (UInt32(e + 48) << 16) | (UInt32(f + 48) << 24)
    end
    table
end

const T_APP = Token("{\"app\":{\"arg\":")
const T_FN = Token(",\"fn\":")
const T_IE = Token("},\"ie\":")
const T_END1 = Token("}\n")
const T_END2 = Token("}}\n")
const T_LAM = Token(",\"lam\":{\"binderInfo\":\"")
const T_FORALL = Token("{\"forallE\":{\"binderInfo\":\"")
const T_DEFAULT = Token("default\",\"body\":")
const T_IMPLICIT = Token("implicit\",\"body\":")
const T_INST_IMPLICIT = Token("instImplicit\",\"body\":")
const T_STRICT_IMPLICIT = Token("strictImplicit\",\"body\":")
const T_NAME = Token(",\"name\":")
const T_LETE = Token(",\"letE\":{\"body\":")
const T_NONDEP_FALSE = Token(",\"nondep\":false,\"type\":")
const T_NONDEP_TRUE = Token(",\"nondep\":true,\"type\":")
const T_PROJ = Token(",\"proj\":{\"idx\":")
const T_STRUCT = Token(",\"struct\":")
const T_TYPENAME = Token(",\"typeName\":")
const T_IL = Token("{\"il\":")
const T_SUCC = Token(",\"succ\":")
const T_MAX = Token(",\"max\":[")
const T_IMAX = Token(",\"imax\":[")
const T_PARAM = Token(",\"param\":")
const T_PAIR_END = Token("]}\n")
const T_TYPE = Token(",\"type\":")
const T_IN = Token("{\"in\":")
const T_STR_PRE = Token(",\"str\":{\"pre\":")
const T_STR_KEY = Token(",\"str\":\"")
const T_STR_END = Token("\"}}\n")
const T_NUM_I = Token(",\"num\":{\"i\":")
const T_PRE = Token(",\"pre\":")
const T_IE_OPEN = Token("{\"ie\":")
const T_SORT = Token(",\"sort\":")
const T_BVAR = Token("{\"bvar\":")
const T_IE_KEY = Token(",\"ie\":")
const T_CONST = Token("{\"const\":{\"name\":")
const T_US = Token(",\"us\":[")

# Match a known six- to nine-digit expression ID and the record terminator.
@inline function predictapp(base::Ptr{UInt8}, p::Int, id::Int)::Int
    hi, lo = divrem(id, 10000)
    return matchidsuffix(base, p, appprefix(hi), lo, appdigits(id), 0x0a7d)
end
# Runs never carry past the four low digits. Keep the optional ninth
# digit above the four prefix bytes, separate from the low-digit table.
@inline function appprefix(hi)
    if hi < 10000
        return UInt64(@inbounds DECIMAL4[hi + 1])
    end
    lead, middle = divrem(hi, 10000)
    return UInt64(@inbounds DECIMAL4[middle + 1]) | (UInt64(48 + lead) << 32)
end
@inline function appdigits(id)
    return id < 1_000_000 ? 6 : id < 10_000_000 ? 7 : id < 100_000_000 ? 8 : 9
end

# Positions are valid references to existing, densely numbered objects.
function densename(e::ExportEnv, x::Int)
    return e.nameids.firstgap == typemax(Int32) && x < length(e.names)
end
function denselevel(e::ExportEnv, x::Int)
    return e.levelids.firstgap == typemax(Int32) && x < length(e.levels)
end
# A new expression numbered `id` is the next dense one.
function nextnode(e::ExportEnv, id::Int)
    return e.termids.firstgap == typemax(Int32) && id == length(e.nodes)
end

# Return zero for a missing raw ID; the general reader reports its exact error.
function compactref(items, ids, raw::Int)::Int32
    if raw < ids.firstgap
        return raw < length(items) ? Int32(raw + 1) : Int32(0)
    end
    return get(ids.sparse, Int32(raw), Int32(0))
end
function compactnewnode(e::ExportEnv, id::Int)::Bool
    ids = e.termids
    gap = ids.firstgap
    if gap == typemax(Int32)
        return id >= length(e.nodes)
    end
    return id >= gap && !haskey(ids.sparse, Int32(id))
end

@noinline function sparsebinder!(e::ExportEnv, tag::TermTag, id::Int, name::Int, type::Int, body::Int)::Bool
    if !(compactnewnode(e, id))
        return false
    end
    if !(compactref(e.names, e.nameids, name) != 0)
        return false
    end
    dom = compactref(e.nodes, e.termids, type)
    bod = compactref(e.nodes, e.termids, body)
    if !(dom != 0 && bod != 0)
        return false
    end
    addnode!(e, id, Node(tag, dom, bod))
    return true
end
@noinline function sparseconst!(e::ExportEnv, id::Int, name::Int)::Bool
    if !(compactnewnode(e, id))
        return false
    end
    i = compactref(e.names, e.nameids, name)
    if !(i != 0)
        return false
    end
    addnode!(e, id, Node(ConstTerm, e.names[i], levelsid(e, e.levelbuf)))
    return true
end

# Resolve sparse export IDs without changing the environment on a miss.
@noinline function pushsparseapp!(e::ExportEnv, id::Int, fn::Int, arg::Int)::Bool
    ids = e.termids
    count = length(e.nodes)
    gap = ids.firstgap == typemax(Int32) ? count : Int(ids.firstgap)
    if !(id >= gap && !haskey(ids.sparse, Int32(id)))
        return false
    end
    f = fn < gap ? Int32(fn + 1) : get(ids.sparse, Int32(fn), Int32(0))
    a = arg < gap ? Int32(arg + 1) : get(ids.sparse, Int32(arg), Int32(0))
    if !(f != 0 && a != 0)
        return false
    end
    ids.firstgap = Int32(gap)
    ids.sparse[Int32(id)] = Int32(count + 1)
    facts = applicationfacts!(e, f, a)
    push!(e.nodes, withflags(applicationnode(e, f, a), facts))
    return true
end

@inline function pushapp!(e::ExportEnv, id::Int, fn::Int, arg::Int)::Bool
    if !(nextnode(e, id) && fn < id && arg < id)
        return pushsparseapp!(e, id, fn, arg)
    end
    pushdenseapp!(e, fn, arg)
    return true
end

# Both operands precede the new node. Pack the support and all flags from
# their cached facts; saturated supports sort after every exact one.
@inline function denseapplication(fnode::Node, anode::Node, f::Int32, a::Int32)
    support = max(fnode.packed, anode.packed) & ~UInt16(0x0003)
    spine = min(shortspinelength(fnode) + 0x01, SPINE_LIMIT)
    closed = fnode.flags & anode.flags & CLOSED
    depends = (fnode.flags | anode.flags) & (LEVELDEP | READSZERO)
    return Node(App, (spine << 3) | closed | depends, support, f, a, operandcode(anode))
end

@inline function pushdenseapp!(e::ExportEnv, fn::Int, arg::Int)
    f, a = Int32(fn + 1), Int32(arg + 1)
    @inbounds begin
        fnode, anode = e.nodes[f], e.nodes[a]
        push!(e.masks, e.masks[f] | e.masks[a])
    end
    recordprefix!(e, f, fnode)
    n = denseapplication(fnode, anode, f, a)
    if n.packed == packedsupport(SUPPORT_SATURATED)
        widenapplication!(e, f, a)
    end
    push!(e.nodes, n)
    return nothing
end

# Record the exact support of the application just appended when it saturates.
@noinline function widenapplication!(e::ExportEnv, f::Int32, a::Int32)
    e.widesupports[Int32(length(e.masks))] = max(exprfacts(e, f).support, exprfacts(e, a).support)
    return nothing
end
@inline function trydenseapp!(e::ExportEnv, base::Ptr{UInt8}, start::Int, fn::Int, arg::Int)::Int
    id = length(e.nodes)
    if 100_000 <= id < 1_000_000_000 && e.termids.firstgap == typemax(Int32) && fn < id && arg < id
        j = predictapp(base, start, id)
        if j != 0
            pushdenseapp!(e, fn, arg)
            return j
        end
    end
    return 0
end
# Read an index followed by a fixed token, or return the caller's failure value.
macro indexbefore(base, offset, token, failure)
    return quote
        local b = $(esc(base))
        local p = $(esc(offset))
        local value, i = index(b, p)
        if i == 0
            return $(esc(failure))
        end
        local t = $(esc(token))
        if !hastoken(b, i, t)
            return $(esc(failure))
        end
        (value, i + t.len)
    end
end

# The values `A,"fn":F,"ie":` after `"arg":` and the offset after them, or zeros.
@inline function appfields(base::Ptr{UInt8}, p::Int)::NTuple{3, Int}
    failure = (0, 0, 0)
    arg, i = @indexbefore(base, p, T_FN, failure)
    fn, i = @indexbefore(base, i, T_IE, failure)
    return (arg, fn, i)
end
# The first word of T_APP has already been matched by fastrecord!.
@inline function fastapp!(e::ExportEnv, base::Ptr{UInt8}, p::Int)::Int
    if ((load64(base + p + 7) ⊻ T_APP.words[2]) & T_APP.masks[2]) != 0
        return 0
    end
    arg, fn, start = appfields(base, p + T_APP.len)
    if !(start != 0)
        return 0
    end
    j = trydenseapp!(e, base, start, fn, arg)
    return j != 0 ? j : appwithid!(e, base, start, fn, arg)
end
# The predicted dense ID failed. Check the explicit ID, including sparse numbering.
@noinline function appwithid!(e, base, start, fn, arg)
    id, i = index(base, start)
    if !(i != 0 && hastoken(base, i, T_END1))
        return 0
    end
    return pushapp!(e, id, fn, arg) ? i + T_END1.len : 0
end

# The offset after `<binderInfo>","body":`, or zero.
function binderkind(base::Ptr{UInt8}, p::Int)::Int
    if hastoken(base, p, T_DEFAULT)
        return p + T_DEFAULT.len
    end
    if hastoken(base, p, T_IMPLICIT)
        return p + T_IMPLICIT.len
    end
    if hastoken(base, p, T_INST_IMPLICIT)
        return p + T_INST_IMPLICIT.len
    end
    if hastoken(base, p, T_STRICT_IMPLICIT)
        return p + T_STRICT_IMPLICIT.len
    end
    return 0
end
# Match `<binderInfo>","body":B,"name":N,"type":T` and return (B, N, T, offset after).
@inline function binderfields(base::Ptr{UInt8}, p::Int)::NTuple{4, Int}
    failure = (0, 0, 0, 0)
    i = binderkind(base, p)
    if i == 0
        return failure
    end
    body, i = @indexbefore(base, i, T_NAME, failure)
    name, i = @indexbefore(base, i, T_TYPE, failure)
    type, i = index(base, i)
    return (body, name, type, i)
end
function pushbinder!(e::ExportEnv, tag::TermTag, id::Int, name::Int, type::Int, body::Int)::Bool
    if !(nextnode(e, id) && type < id && body < id && densename(e, name))
        return sparsebinder!(e, tag, id, name, type, body)
    end
    dom, bod = Int32(type + 1), Int32(body + 1)
    d, b = exprfacts(e, dom), exprfacts(e, bod)
    facts =
        ExprFacts(d.mask | underbinder(b), max(d.support, b.support - Int32(1)), d.leveldependent | b.leveldependent)
    pushfacts!(e, facts)
    push!(e.nodes, withflags(Node(tag, dom, bod), facts))
    return true
end
# `{"forallE":{...},"ie":I}` from its first byte.
function fastforall!(e::ExportEnv, base::Ptr{UInt8}, p::Int)::Int
    if !(hastoken(base, p, T_FORALL))
        return 0
    end
    body, name, type, i = binderfields(base, p + T_FORALL.len)
    if !(i != 0 && hastoken(base, i, T_IE))
        return 0
    end
    id, i = index(base, i + T_IE.len)
    if !(i != 0 && hastoken(base, i, T_END1))
        return 0
    end
    return pushbinder!(e, Pi, id, name, type, body) ? i + T_END1.len : 0
end
# The rest of `{"ie":I,"lam":{...}}` after the index.
function fastlam!(e::ExportEnv, base::Ptr{UInt8}, i::Int, id::Int)::Int
    if !(hastoken(base, i, T_LAM))
        return 0
    end
    body, name, type, j = binderfields(base, i + T_LAM.len)
    if !(j != 0 && hastoken(base, j, T_END2))
        return 0
    end
    return pushbinder!(e, Lam, id, name, type, body) ? j + T_END2.len : 0
end
# The rest of `{"ie":I,"sort":L}` after the index.
function fastsort!(e::ExportEnv, base::Ptr{UInt8}, i::Int, id::Int)::Int
    if !(hastoken(base, i, T_SORT))
        return 0
    end
    level, j = index(base, i + T_SORT.len)
    if !(j != 0 && hastoken(base, j, T_END1))
        return 0
    end
    if !(nextnode(e, id) && denselevel(e, level))
        return 0
    end
    addnode!(e, id, Node(SortTerm, e.levels[level + 1]))
    return j + T_END1.len
end
# The rest of `{"ie":I,"letE":{...}}` after the index.
function fastlet!(e::ExportEnv, base::Ptr{UInt8}, i::Int, id::Int)::Int
    if !(hastoken(base, i, T_LETE))
        return 0
    end
    body, name, type, value, j = letfields(base, i + T_LETE.len)
    if !(j != 0 && hastoken(base, j, T_END2))
        return 0
    end
    if !(nextnode(e, id) && body < id && type < id && value < id && densename(e, name))
        return 0
    end
    addnode!(e, id, Node(LetTerm, Int32(type + 1), Int32(value + 1), Int32(body + 1)))
    return j + T_END2.len
end
# The offset after `,"nondep":false` or `,"nondep":true`, or zero.
function nondepend(base::Ptr{UInt8}, i::Int)::Int
    if hastoken(base, i, T_NONDEP_FALSE)
        return i + T_NONDEP_FALSE.len
    end
    if hastoken(base, i, T_NONDEP_TRUE)
        return i + T_NONDEP_TRUE.len
    end
    return 0
end
# Match `B,"name":N,"nondep":false,"type":T,"value":V` and return its values and the offset after.
function letfields(base::Ptr{UInt8}, p::Int)::NTuple{5, Int}
    failure = (0, 0, 0, 0, 0)
    body, i = @indexbefore(base, p, T_NAME, failure)
    name, i = index(base, i)
    if i == 0
        return failure
    end
    i = nondepend(base, i)
    if i == 0
        return failure
    end
    type, i = @indexbefore(base, i, T_VALUE, failure)
    value, i = index(base, i)
    return (body, name, type, value, i)
end
# The rest of `{"ie":I,"proj":{"idx":N,"struct":S,"typeName":T}}` after the index.
# The values `N,"struct":S,"typeName":T}}` after `"idx":` and the offset after `}}`, or zeros.
function projfields(base::Ptr{UInt8}, p::Int)::NTuple{4, Int}
    failure = (0, 0, 0, 0)
    idx, j = @indexbefore(base, p, T_STRUCT, failure)
    source, j = @indexbefore(base, j, T_TYPENAME, failure)
    typename, j = @indexbefore(base, j, T_END2, failure)
    return (idx, source, typename, j)
end
function fastproj!(e::ExportEnv, base::Ptr{UInt8}, i::Int, id::Int)::Int
    if !(hastoken(base, i, T_PROJ))
        return 0
    end
    idx, source, typename, j = projfields(base, i + T_PROJ.len)
    if !(j != 0)
        return 0
    end
    if !(nextnode(e, id) && source < id && densename(e, typename))
        return 0
    end
    addnode!(e, id, Node(Proj, e.names[typename + 1], Int32(idx), Int32(source + 1)))
    return j
end
function fastie!(e::ExportEnv, base::Ptr{UInt8}, p::Int)::Int
    if !(hastoken(base, p, T_IE_OPEN))
        return 0
    end
    id, i = index(base, p + T_IE_OPEN.len)
    if i == 0
        return 0
    end
    c = byteat(base, i + 2)
    if c == UInt8('l')
        return byteat(base, i + 3) == UInt8('a') ? fastlam!(e, base, i, id) : fastlet!(e, base, i, id)
    end
    if c == UInt8('p')
        return fastproj!(e, base, i, id)
    end
    return fastsort!(e, base, i, id)
end

# Level records append the next dense level. Each one resolves its operands
# through dense references only; anything else uses the general reader.
function fastsucc!(e::ExportEnv, base::Ptr{UInt8}, i::Int)::Int
    if !(hastoken(base, i, T_SUCC))
        return 0
    end
    a, j = index(base, i + T_SUCC.len)
    if !(j != 0 && hastoken(base, j, T_END1) && denselevel(e, a))
        return 0
    end
    push!(e.levels, universe!(e.universes, LSucc, e.levels[a + 1]))
    return j + T_END1.len
end
function fastpair!(e::ExportEnv, base::Ptr{UInt8}, i::Int, tag::LevelTag, open::Token)::Int
    if !(hastoken(base, i, open))
        return 0
    end
    a, j = index(base, i + open.len)
    if !(j != 0 && byteat(base, j) == UInt8(','))
        return 0
    end
    b, j = index(base, j + 1)
    if !(j != 0 && hastoken(base, j, T_PAIR_END) && denselevel(e, a) && denselevel(e, b))
        return 0
    end
    push!(e.levels, universe!(e.universes, tag, e.levels[a + 1], e.levels[b + 1]))
    return j + T_PAIR_END.len
end
function fastparam!(e::ExportEnv, base::Ptr{UInt8}, i::Int)::Int
    if !(hastoken(base, i, T_PARAM))
        return 0
    end
    n, j = index(base, i + T_PARAM.len)
    if !(j != 0 && hastoken(base, j, T_END1) && densename(e, n))
        return 0
    end
    push!(e.levels, universe!(e.universes, LParam, e.names[n + 1]))
    return j + T_END1.len
end
function fastlevel!(e::ExportEnv, base::Ptr{UInt8}, p::Int)::Int
    if !(hastoken(base, p, T_IL))
        return 0
    end
    id, i = index(base, p + T_IL.len)
    if !(i != 0 && e.levelids.firstgap == typemax(Int32) && id == length(e.levels))
        return 0
    end
    c = byteat(base, i + 2)
    if c == UInt8('s')
        return fastsucc!(e, base, i)
    end
    if c == UInt8('p')
        return fastparam!(e, base, i)
    end
    if c == UInt8('m')
        return fastpair!(e, base, i, LMax, T_MAX)
    end
    return fastpair!(e, base, i, LIMax, T_IMAX)
end

function fastbvar!(e::ExportEnv, base::Ptr{UInt8}, p::Int)::Int
    if !(hastoken(base, p, T_BVAR))
        return 0
    end
    n, i = index(base, p + T_BVAR.len)
    if !(i != 0 && hastoken(base, i, T_IE_KEY))
        return 0
    end
    id, i = index(base, i + T_IE_KEY.len)
    if !(i != 0 && hastoken(base, i, T_END1))
        return 0
    end
    if !(nextnode(e, id))
        return 0
    end
    addnode!(e, id, Node(Bound, Int32(n)))
    return i + T_END1.len
end

# The universe list `[a,b,...]` after `"us":[` collected into `e.levelbuf`;
# returns the offset after the closing bracket, or zero.
function levelindex(e::ExportEnv, x::Int, ::Val{true})
    return x < length(e.levels) ? x + 1 : 0
end
function levelindex(e::ExportEnv, x::Int, ::Val{false})
    return Int(compactref(e.levels, e.levelids, x))
end

@inline function levellist!(e::ExportEnv, base::Ptr{UInt8}, p::Int)::Int
    empty!(e.levelbuf)
    if byteat(base, p) == UInt8(']')
        return p + 1
    end
    return if e.levelids.firstgap == typemax(Int32)
        levellist!(e, base, p, Val(true))
    else
        levellist!(e, base, p, Val(false))
    end
end

@inline function pushlevel!(e::ExportEnv, base::Ptr{UInt8}, p::Int, dense::Val)::Int
    x, p = index(base, p)
    if !(p != 0)
        return 0
    end
    i = levelindex(e, x, dense)
    if !(i != 0)
        return 0
    end
    push!(e.levelbuf, e.levels[i])
    return p
end

function levellist!(e::ExportEnv, base::Ptr{UInt8}, p::Int, dense::Val)::Int
    return while true
        p = pushlevel!(e, base, p, dense)
        if !(p != 0)
            return 0
        end
        c = byteat(base, p)
        if c == UInt8(']')
            return p + 1
        end
        if !(c == UInt8(','))
            return 0
        end
        p += 1
    end
end

@inline function constfields(e::ExportEnv, base::Ptr{UInt8}, p::Int)::NTuple{3, Int}
    name, i = index(base, p)
    if !(i != 0 && hastoken(base, i, T_US))
        return (0, 0, 0)
    end
    i = levellist!(e, base, i + T_US.len)
    if !(i != 0 && hastoken(base, i, T_IE))
        return (0, 0, 0)
    end
    id, i = index(base, i + T_IE.len)
    if !(i != 0 && hastoken(base, i, T_END1))
        return (0, 0, 0)
    end
    return (name, id, i)
end

@inline function fastconst!(e::ExportEnv, base::Ptr{UInt8}, p::Int)::Int
    if !(hastoken(base, p, T_CONST))
        return 0
    end
    name, id, i = constfields(e, base, p + T_CONST.len)
    if !(i != 0)
        return 0
    end
    if !(nextnode(e, id) && densename(e, name))
        return sparseconst!(e, id, name) ? i + T_END1.len : 0
    end
    addnode!(e, id, Node(ConstTerm, e.names[name + 1], levelsid(e, e.levelbuf)))
    return i + T_END1.len
end

@inline function zerobytes(x::UInt64)::UInt64
    return (x - 0x0101010101010101) & ~x
end
# High bit set in each byte of `w` that is a quote, backslash, control or non-ASCII byte.
@inline function specialbytes(w::UInt64)::UInt64
    special = zerobytes(w ⊻ 0x2222222222222222) | zerobytes(w ⊻ 0x5c5c5c5c5c5c5c5c)
    special |= (w - 0x2020202020202020) & ~w
    special |= w
    return special & 0x8080808080808080
end
# The length of the unescaped UTF-8 text at `p` before its closing quote,
# or -1 for escapes, invalid Unicode or control bytes.
function textlength(base::Ptr{UInt8}, p::Int)::Int
    n = 0
    return while true
        special = specialbytes(load64(base + (p - 1 + n)))
        if special != 0
            i = n + (trailing_zeros(special) >> 3)
            c = byteat(base, p + i)
            if c == 0x22
                return i
            end
            return c >= 0x80 ? utf8textlength(base, p, i) : -1
        end
        n += 8
    end
end
# The prefix is ASCII. Validate the unescaped suffix within the input block.
@noinline function utf8textlength(base::Ptr{UInt8}, p::Int, first::Int)::Int
    n = first
    return while true
        c = byteat(base, p + n)
        if c == 0x22
            bytes = unsafe_wrap(Vector{UInt8}, base + (p - 1 + first), n - first)
            return isvalid(String, bytes) ? n : -1
        end
        if (c < 0x20 || c == 0x5c)
            return -1
        end
        n += 1
    end
end
function pushname!(e::ExportEnv, id::Int, name::Int32)::Bool
    if !(e.nameids.firstgap == typemax(Int32) && id == length(e.names))
        return false
    end
    push!(e.names, name)
    return true
end
# The rest of `{"in":I,"str":{"pre":P,"str":"..."}}` after `"str":"`.
@inline function fasttext!(e::ExportEnv, base::Ptr{UInt8}, p::Int, id::Int, parent::Int)::Int
    n = textlength(base, p)
    if !(n >= 0 && hastoken(base, p + n, T_STR_END) && densename(e, parent))
        return 0
    end
    name = internname!(e.parts, e.names[parent + 1], base + (p - 1), n, Val(false))
    return pushname!(e, id, name) ? p + n + T_STR_END.len : 0
end
# The rest of `{"in":I,"num":{"i":V,"pre":P}}` after `"i":`.
@inline function fastnumber!(e::ExportEnv, base::Ptr{UInt8}, p::Int, id::Int)::Int
    value, i = wideindex(base, p)
    if !(i != 0 && hastoken(base, i, T_PRE))
        return 0
    end
    parent, i = denseindex(base, i + T_PRE.len, Val(true))
    if !(i != 0 && hastoken(base, i, T_END2))
        return 0
    end
    if !(densename(e, parent))
        return 0
    end
    name = internnumber!(e.parts, e.names[parent + 1], value)
    return pushname!(e, id, name) ? i + T_END2.len : 0
end
function fastname!(e::ExportEnv, base::Ptr{UInt8}, p::Int)::Int
    if !(hastoken(base, p, T_IN))
        return 0
    end
    id, i = denseindex(base, p + T_IN.len, Val(true))
    if !(i != 0 && e.nameids.firstgap == typemax(Int32) && id == length(e.names))
        return 0
    end
    if hastoken(base, i, T_STR_PRE)
        parent, j = denseindex(base, i + T_STR_PRE.len, Val(true))
        if !(j != 0 && hastoken(base, j, T_STR_KEY))
            return 0
        end
        return fasttext!(e, base, j + T_STR_KEY.len, id, parent)
    end
    return hastoken(base, i, T_NUM_I) ? fastnumber!(e, base, i + T_NUM_I.len, id) : 0
end

# The record is `{"i?":...`; dispatch on its second key letter.
@inline function fastindexed!(e::ExportEnv, base::Ptr{UInt8}, p::Int)::Int
    c = byteat(base, p + 3)
    if c == UInt8('n')
        return fastname!(e, base, p)
    end
    return c == UInt8('l') ? fastlevel!(e, base, p) : fastie!(e, base, p)
end

# Dispatch on the first key of the record.
@inline function fastrecord!(e::ExportEnv, base::Ptr{UInt8}, p::Int)::Int
    word = load64(base + p - 1)
    if word == T_APP.words[1]
        return fastapp!(e, base, p)
    end
    c = UInt8((word >> 16) & 0xff)
    if c == UInt8('i')
        return fastindexed!(e, base, p)
    end
    if c == UInt8('f')
        return fastforall!(e, base, p)
    end
    if c == UInt8('c')
        return fastconst!(e, base, p)
    end
    if c == UInt8('b')
        return fastbvar!(e, base, p)
    end
    return 0
end

# The common theorem, definition and opaque layouts store up to eight raw
# universe parameter IDs inline. Other layouts use the general reader.
const T_THM = Token("{\"thm\":{\"all\":[")
const T_DEF = Token("{\"def\":{\"all\":[")
const T_OPAQUE = Token("{\"opaque\":{\"all\":[")
const T_HINTS = Token("],\"hints\":")
const T_ABBREV = Token("\"abbrev\",\"levelParams\":[")
const T_OPAQUE_HINT = Token("\"opaque\",\"levelParams\":[")
const T_REGULAR = Token("{\"regular\":")
const T_REGULAR_END = Token("},\"levelParams\":[")
const T_SAFE = Token("],\"isUnsafe\":false")
const T_LEVELPARAMS = Token(",\"levelParams\":[")
const T_PARAMS = Token("],\"levelParams\":[")
const T_THM_NAME = Token("],\"name\":")
const T_THM_TYPE = Token(",\"type\":")
const T_SAFE_TYPE = Token(",\"safety\":\"safe\",\"type\":")
const T_VALUE = Token(",\"value\":")

# A constant whose layout proves it safe. `hint` is the definition's unfolding
# height (see `hintheight`) and zero for theorems and opaque constants.
struct ConstantFields
    allid::Int32
    params::NTuple{8, Int32}
    nparams::Int
    name::Int32
    type::Int32
    value::Int32
    hint::Int
end

function theoremparams(base::Ptr{UInt8}, p::Int)
    params = ntuple(_ -> Int32(0), Val(8))
    if byteat(base, p) == UInt8(']')
        return params, 0, p
    end
    return collectparams(base, p, params)
end

function collectparams(base::Ptr{UInt8}, p::Int, params::NTuple{8, Int32})
    n = 0
    while n < 8
        x, p = index(base, p)
        if !(p != 0)
            return params, n, 0
        end
        n += 1
        params = Base.setindex(params, Int32(x), n)
        c = byteat(base, p)
        if c == UInt8(']')
            return params, n, p
        end
        if !(c == UInt8(','))
            return params, n, 0
        end
        p += 1
    end
    return params, n, 0
end

# Match `],"name":N<typetoken>T,"value":V}}` and return (N, T, V, offset after) or zeros.
function constanttail(base::Ptr{UInt8}, i::Int, typetoken::Token)::NTuple{4, Int}
    if !(hastoken(base, i, T_THM_NAME))
        return (0, 0, 0, 0)
    end
    id, i = index(base, i + T_THM_NAME.len)
    if !(i != 0 && hastoken(base, i, typetoken))
        return (0, 0, 0, 0)
    end
    ty, i = index(base, i + typetoken.len)
    if !(i != 0 && hastoken(base, i, T_VALUE))
        return (0, 0, 0, 0)
    end
    val, i = index(base, i + T_VALUE.len)
    if !(i != 0 && hastoken(base, i, T_END2))
        return (0, 0, 0, 0)
    end
    return (id, ty, val, i)
end

# Rejected sentinel of `constantbody`: a negative parameter count.
const NO_CONSTANT = ConstantFields(0, ntuple(_ -> Int32(0), Val(8)), -1, 0, 0, 0, 0)

# The universe parameters and the name/type/value tail of a constant whose
# parameter list starts at `p`, or `NO_CONSTANT`.
function constantbody(base::Ptr{UInt8}, p::Int, typetoken::Token, allid::Int, hint::Int)::ConstantFields
    params, nparams, i = theoremparams(base, p)
    if !(i != 0)
        return NO_CONSTANT
    end
    id, ty, val, i = constanttail(base, i, typetoken)
    if !(i != 0)
        return NO_CONSTANT
    end
    return ConstantFields(Int32(allid), params, nparams, Int32(id), Int32(ty), Int32(val), hint)
end

function fasttheorem!(f::F, e::ExportEnv, base::Ptr{UInt8}, p::Int)::Bool where {F}
    if !(hastoken(base, p, T_THM))
        return false
    end
    allid, i = index(base, p + T_THM.len)
    if !(i != 0 && hastoken(base, i, T_PARAMS))
        return false
    end
    fields = constantbody(base, i + T_PARAMS.len, T_THM_TYPE, allid, 0)
    if fields.nparams < 0
        return false
    end
    f(e, "thm", fields)
    return true
end

# The unfolding height of the hint after `"hints":` and the offset after the
# following `"levelParams":[`, or zeros.
function hintfields(base::Ptr{UInt8}, p::Int)::Tuple{Int, Int}
    if hastoken(base, p, T_ABBREV)
        return (typemax(Int), p + T_ABBREV.len)
    end
    if hastoken(base, p, T_OPAQUE_HINT)
        return (0, p + T_OPAQUE_HINT.len)
    end
    if !(hastoken(base, p, T_REGULAR))
        return (0, 0)
    end
    height, i = index(base, p + T_REGULAR.len)
    return (i != 0 && hastoken(base, i, T_REGULAR_END)) ? (height + 1, i + T_REGULAR_END.len) : (0, 0)
end

function fastdef!(f::F, e::ExportEnv, base::Ptr{UInt8}, p::Int)::Bool where {F}
    if !(hastoken(base, p, T_DEF))
        return false
    end
    allid, i = index(base, p + T_DEF.len)
    if !(i != 0 && hastoken(base, i, T_HINTS))
        return false
    end
    hint, i = hintfields(base, i + T_HINTS.len)
    if !(i != 0)
        return false
    end
    fields = constantbody(base, i, T_SAFE_TYPE, allid, hint)
    if fields.nparams < 0
        return false
    end
    f(e, "def", fields)
    return true
end

function fastopaque!(f::F, e::ExportEnv, base::Ptr{UInt8}, p::Int)::Bool where {F}
    if !(hastoken(base, p, T_OPAQUE))
        return false
    end
    allid, i = index(base, p + T_OPAQUE.len)
    if !(i != 0 && hastoken(base, i, T_SAFE))
        return false
    end
    if !(hastoken(base, i + T_SAFE.len, T_LEVELPARAMS))
        return false
    end
    fields = constantbody(base, i + T_SAFE.len + T_LEVELPARAMS.len, T_THM_TYPE, allid, 0)
    if fields.nparams < 0
        return false
    end
    f(e, "opaque", fields)
    return true
end

# Whether a compact constant record at `p` was recognized and passed to `f`.
function fastdeclaration!(f::F, e::ExportEnv, base::Ptr{UInt8}, p::Int)::Bool where {F}
    c = byteat(base, p + 2)
    if c == UInt8('t')
        return fasttheorem!(f, e, base, p)
    end
    if c == UInt8('d')
        return fastdef!(f, e, base, p)
    end
    if c == UInt8('o')
        return fastopaque!(f, e, base, p)
    end
    return false
end
