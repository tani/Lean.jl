@enum TermTag::UInt8 Bound SortTerm ConstTerm App Lam Pi LetTerm Proj NatLit StrLit Annot
# `flags` caches the facts the evaluator reads on every visit; see `nodeflags`.
struct Node
    tag::TermTag
    flags::UInt8
    # Low two bits: function-position references, saturated at two. High
    # fourteen bits: the expression's support, saturated at `SUPPORT_SATURATED`.
    packed::UInt16
    a::Int32
    b::Int32
    c::Int32
end
function Node(tag, flags, a, b, c)
    return Node(tag, flags, 0, a, b, c)
end
function Node(tag, a, b = 0)
    return Node(tag, a, b, 0)
end
function Node(tag, a, b, c)
    return Node(tag, 0x00, a, b, c)
end

# The facts used together during checking. Bit i of `mask` records whether
# de Bruijn index i occurs; `support` is one more than the largest index that
# occurs, so zero means closed. The export stores only the mask per
# expression; the node holds the support and level dependence, see `exprfacts`.
struct ExprFacts
    mask::UInt64
    support::Int32
    leveldependent::Bool
end
# Node flags: closed, depends on universe parameters, reads de Bruijn index 0.
const CLOSED = 0x01
const LEVELDEP = 0x02
const READSZERO = 0x04
# The top five bits store the application spine length, saturated at 31.
const SPINE_LIMIT = 0x1f
function shortspinelength(n::Node)
    return n.flags >> 3
end
function nodeflags(f::ExprFacts)
    return (f.support == 0 ? CLOSED : 0x00) | (f.leveldependent ? LEVELDEP : 0x00) | (isodd(f.mask) ? READSZERO : 0x00)
end
const SUPPORT_SATURATED = 0x3fff
function packedsupport(support::Integer)::UInt16
    return UInt16(min(support, SUPPORT_SATURATED)) << 2
end
function usecount(n::Node)
    return n.packed & 0x0003
end
# The support, exact below `SUPPORT_SATURATED`; comparisons with constants up
# to that bound need no further lookup.
function nodesupport(n::Node)::Int32
    return n.packed >> 2
end
function withflags(n::Node, f::ExprFacts)
    return Node(n.tag, n.flags | nodeflags(f), n.packed | packedsupport(f.support), n.a, n.b, n.c)
end
function isclosed(n::Node)
    return !iszero(n.flags & CLOSED)
end
function leveldependent(n::Node)
    return !iszero(n.flags & LEVELDEP)
end
function readszero(n::Node)
    return !iszero(n.flags & READSZERO)
end

# `height` orders lazy delta unfolding: zero for opaque hints, the regular
# height plus one, or typemax for abbreviations. `body` is zero when the
# constant does not unfold.
struct Declaration
    paramsid::Int32
    ty::Int32
    body::Int32
    height::Int
end
function Declaration(p, t, b)
    return Declaration(p, t, b, 0)
end
struct ComputationRule
    nfields::Int
    rhs::Int32
    ctorparams::Int
    minor::Int
    # Each recursive call uses this field as major premise at the same
    # parameters and motive. More general calls use the verified RHS.
    recursivefields::Union{Nothing, Vector{Int}}
end
struct RecInfo
    nparams::Int
    nmotives::Int
    nindices::Int
    nminors::Int
    k::Bool
    rules::Dict{Int32, ComputationRule}
end
struct StructInfo
    ctor::Int32
    nparams::Int
    nfields::Int
    indexed::Bool
    recursive::Bool
    # A proposition that eliminates into every sort, so all its fields are proofs.
    proofeta::Bool
end
# Kernel name IDs are dense even when the external export uses sparse IDs.
# A direct lookup avoids hashing on each delta, projection and recursor step.
struct NameTable{T}
    slots::Vector{Union{Nothing, T}}
end
function NameTable{T}() where {T}
    return NameTable{T}(Union{Nothing, T}[])
end
function Base.get(t::NameTable, id, default)
    if !(1 <= id <= length(t.slots))
        return default
    end
    value = @inbounds t.slots[id]
    return isnothing(value) ? default : value
end
function Base.haskey(t::NameTable, id)
    return !isnothing(get(t, id, nothing))
end
function Base.getindex(t::NameTable{T}, id) where {T}
    value = get(t, id, nothing)
    if isnothing(value)
        throw(KeyError(id))
    end
    return value::T
end
function Base.setindex!(t::NameTable{T}, value::T, id) where {T}
    if id > length(t.slots)
        n = length(t.slots)
        resize!(t.slots, max(id, 2n, 16))
        fill!(@view(t.slots[(n + 1):end]), nothing)
    end
    return t.slots[id] = value
end

# Keep the direct index untraced for sparse tables with pointer-bearing entries.
struct PooledTable{T}
    positions::Vector{Int32}
    items::Vector{T}
end
function PooledTable{T}() where {T}
    return PooledTable{T}(Int32[], T[])
end
function Base.get(t::PooledTable, id, default)
    if !(1 <= id <= length(t.positions))
        return default
    end
    i = @inbounds t.positions[id]
    return iszero(i) ? default : @inbounds t.items[i]
end
function Base.haskey(t::PooledTable, id)
    return 1 <= id <= length(t.positions) && !iszero(@inbounds t.positions[id])
end
function Base.getindex(t::PooledTable, id)
    if !(haskey(t, id))
        throw(KeyError(id))
    end
    return @inbounds t.items[t.positions[id]]
end
function Base.setindex!(t::PooledTable{T}, value::T, id) where {T}
    if id > length(t.positions)
        n = length(t.positions)
        resize!(t.positions, max(id, 2n, 16))
        fill!(@view(t.positions[(n + 1):end]), Int32(0))
    end
    i = t.positions[id]
    if iszero(i)
        push!(t.items, value)
        t.positions[id] = Int32(length(t.items))
    else
        t.items[i] = value
    end
    return value
end

# Exports normally allocate sequential IDs. Preserve direct indexing until
# the first gap, then map subsequent IDs into the same compact node arrays.
mutable struct ExportIDs
    firstgap::Int32
    sparse::Dict{Int32, Int32}
end
function ExportIDs()
    return ExportIDs(typemax(Int32), Dict{Int32, Int32}())
end

const ALPHA_EVAL = UInt8(0)
const ALPHA_INFER = UInt8(1)
const ALPHA_CHECK = UInt8(2)
const ALPHA_JUDGMENT_SLOTS = 1 << 20

struct AlphaJudgmentKey
    shape::Int32
    sub::Int32
    mode::UInt8
end

struct AlphaJudgmentEntry
    key::AlphaJudgmentKey
    id::Int32
    env::Env
    value::Value
end

# Direct-mapped and allocated only by durable (non-scratch) tables when a shape is eligible.
mutable struct AlphaJudgmentCache
    entries::Memory{AlphaJudgmentEntry}
end
function AlphaJudgmentCache()
    return AlphaJudgmentCache(Memory{AlphaJudgmentEntry}(undef, 0))
end
function clear!(cache::AlphaJudgmentCache)
    return (zerofill!(cache.entries); nothing)
end

# Semantic caches. Every table can be emptied between declarations without
# changing a verdict; `resetvalues!` does so when they grow large.
struct ValueTables
    evals::Memo{Entry}
    heads::ScopeWindow
    agrees::ScopeWindow
    closures::ScopeWindow
    alpha::AlphaJudgmentCache
    envs::EnvTable
    trims::TrimWindow
    spines::SpineTable
    consts::Memo{ScopeSlot}
    projs::Memo{Entry}
    sorts::Memo{ScopeSlot}
    nats::Memo{ScopeSlot}
    rules::Memo{Entry}
    verdicts::Memo{Entry}
    failures::Memo{Entry}
    insts::ScopeWindow
    locals::Memo{Entry}
    checked::Memo{Entry}
    inferred::Memo{Entry}
    inferagrees::ScopeWindow
end
# Capacity, in slots, of every sized table in a `ValueTables`.
const DURABLE_SIZES = (
    evals = 1 << 17,
    heads = 1 << 20,
    agrees = 1 << 22,
    closures = 1 << 18,
    envs = 1 << 16,
    trims = 1 << 16,
    spines = 1 << 14,
    consts = 1 << 14,
    projs = 1 << 12,
    sorts = 1 << 8,
    nats = 1 << 10,
    rules = 1 << 10,
    verdicts = 1 << 14,
    failures = 1 << 10,
    insts = 1 << 22,
    locals = 1 << 10,
    checked = 1 << 15,
    inferred = 1 << 15,
    inferagrees = 1 << 22,
)
# Scratch tables are cleared after every inductive or quotient group.
const SCRATCH_SIZES = (
    evals = 1 << 11,
    heads = 1 << 10,
    agrees = 1 << 12,
    closures = 1 << 10,
    envs = 1 << 16,
    trims = 1 << 10,
    spines = 1 << 11,
    consts = 1 << 9,
    projs = 1 << 9,
    sorts = 1 << 8,
    nats = 1 << 6,
    rules = 1 << 6,
    verdicts = 1 << 10,
    failures = 1 << 6,
    insts = 1 << 11,
    locals = 1 << 8,
    checked = 1 << 10,
    inferred = 1 << 7,
    inferagrees = 1 << 10,
)
# The evaluation caches, in the field order of `ValueTables`.
function evaltables(sizes)
    return (
        Memo(sizes.evals),
        ScopeWindow(sizes.heads),
        ScopeWindow(sizes.agrees),
        ScopeWindow(sizes.closures),
        AlphaJudgmentCache(),
        EnvTable(sizes.envs),
        TrimWindow(sizes.trims),
        SpineTable(sizes.spines),
    )
end
# The checking memos, in the field order of `ValueTables`.
function checkingmemos(sizes)
    return (
        Memo{ScopeSlot}(sizes.consts),
        Memo(sizes.projs),
        Memo{ScopeSlot}(sizes.sorts),
        Memo{ScopeSlot}(sizes.nats),
        Memo(sizes.rules),
        Memo(sizes.verdicts),
        Memo(sizes.failures),
        ScopeWindow(sizes.insts),
        Memo(sizes.locals),
        Memo(sizes.checked),
        Memo(sizes.inferred),
        ScopeWindow(sizes.inferagrees),
    )
end
function ValueTables(sizes)
    return ValueTables(evaltables(sizes)..., checkingmemos(sizes)...)
end
# Allocate wide, direct-mapped caches only once the live semantic store has
# grown. Tiny streams and the isolated scratch store keep small windows.
const INITIAL_WINDOWS = (heads = 1 << 14, agrees = 1 << 16, insts = 1 << 16, inferagrees = 1 << 16)
function ValueTables()
    return ValueTables(merge(DURABLE_SIZES, INITIAL_WINDOWS))
end

# These four windows contain optional exact-key hits. Discarding them leaves
# every handle valid, including those in the interning and proof tables.
function widenwindows(t::ValueTables)
    fields = ntuple(Val(fieldcount(ValueTables))) do i
        name = fieldname(ValueTables, i)
        return haskey(INITIAL_WINDOWS, name) ? ScopeWindow(DURABLE_SIZES[name]) : getfield(t, i)
    end
    return ValueTables(fields...)
end
function scratchtables()
    return ValueTables(SCRATCH_SIZES)
end
# Empty the keyed memos; `clear!` continues with the scope-keyed tables.
function clearmemos!(t::ValueTables)
    clear!(t.evals)
    clear!(t.rules)
    clear!(t.sorts)
    clear!(t.nats)
    clear!(t.checked)
    clear!(t.inferred)
    clear!(t.trims)
    clear!(t.consts)
    clear!(t.projs)
    clear!(t.verdicts)
    clear!(t.failures)
    return clear!(t.locals)
end
function clearscopes!(t::ValueTables)
    clear!(t.heads)
    clear!(t.agrees)
    clear!(t.closures)
    clear!(t.alpha)
    clear!(t.inferagrees)
    clear!(t.envs)
    clear!(t.insts)
    return clear!(t.spines)
end
function clear!(t::ValueTables)
    clearmemos!(t)
    return clearscopes!(t)
end
# Recycle the keyed memos; `recycle!` continues with the scope-keyed tables.
function recyclememos!(t::ValueTables)
    recycle!(t.evals)
    recycle!(t.rules)
    recycle!(t.sorts)
    recycle!(t.nats)
    recycle!(t.checked)
    recycle!(t.inferred)
    recycle!(t.consts)
    recycle!(t.projs)
    recycle!(t.verdicts)
    recycle!(t.failures)
    return recycle!(t.locals)
end
function recyclescopes!(t::ValueTables)
    clear!(t.heads)
    clear!(t.agrees)
    clear!(t.closures)
    clear!(t.alpha)
    clear!(t.trims)
    clear!(t.inferagrees)
    clear!(t.envs)
    clear!(t.insts)
    return recycle!(t.spines)
end
# Empty scratch tables after a group; see `recycle!` for a single table.
function recycle!(t::ValueTables)
    recyclememos!(t)
    return recyclescopes!(t)
end

# Interned lists of Int32 values. `lists[id]` is the list with identifier `id`
# and identifier 1 is the empty list. The open-addressing table stores only
# identifiers, so it adds no traced objects and never allocates to look up.
mutable struct ListTable
    slots::Vector{Int32}
end
function ListTable()
    return ListTable(zeros(Int32, 1 << 8))
end
function listhash(list::Union{Vector{Int32}, Tuple{Int32}})::UInt64
    h = UInt64(length(list)) * 0x9e3779b97f4a7c15
    for x in list
        h = (h ⊻ (x % UInt32)) * 0xff51afd7ed558ccd
        h ⊻= h >> 32
    end
    return h
end
function samelist(a::Vector{Int32}, b::Union{Vector{Int32}, Tuple{Int32}})::Bool
    if !(length(a) == length(b))
        return false
    end
    @inbounds for i in eachindex(a)
        if !(a[i] == b[i])
            return false
        end
    end
    return true
end
# The identifier of `list`; a vector copy is added when it is new, so callers
# may pass a scratch buffer or a singleton tuple.
function internlist!(t::ListTable, lists::Vector{Vector{Int32}}, list::Union{Vector{Int32}, Tuple{Int32}})::Int32
    if isempty(list)
        return Int32(1)
    end
    slots = t.slots
    mask = length(slots) - 1
    i = Int(listhash(list) & mask) + 1
    while true
        id = @inbounds slots[i]
        if id == 0
            return newlist!(t, lists, list, i)
        end
        if samelist(@inbounds(lists[id]), list)
            return id
        end
        i = (i & mask) + 1
    end
    return
end
@noinline function newlist!(
        t::ListTable,
        lists::Vector{Vector{Int32}},
        list::Union{Vector{Int32}, Tuple{Int32}},
        slot::Int,
    )::Int32
    push!(lists, collect(list))
    id = Int32(length(lists))
    t.slots[slot] = id
    if 2 * length(lists) > length(t.slots)
        growlists!(t, lists)
    end
    return id
end
function growlists!(t::ListTable, lists::Vector{Vector{Int32}})
    slots = zeros(Int32, 2 * length(t.slots))
    mask = length(slots) - 1
    for id in 2:length(lists)
        i = Int(listhash(lists[id]) & mask) + 1
        while slots[i] != 0
            i = (i & mask) + 1
        end
        slots[i] = Int32(id)
    end
    return t.slots = slots
end

struct AlphaShape
    shape::Int32
    slots::Vector{Int32}
end

# Syntax-only cache: node IDs and their operands are append-only in an export.
mutable struct AlphaCache
    nodes::Dict{Int32, AlphaShape}
    keys::ListTable
    keylists::Vector{Vector{Int32}}
    cells::Int
    # Walk roots whose bounded build failed; filled lazily, never beyond ALPHA_FAILED_LIMIT.
    failed::Set{Int32}
end
function AlphaCache()
    return AlphaCache(Dict{Int32, AlphaShape}(), ListTable(), [Int32[]], 0, Set{Int32}())
end

Base.@kwdef mutable struct ExportEnv
    const nameids::ExportIDs = ExportIDs()
    const levelids::ExportIDs = ExportIDs()
    const termids::ExportIDs = ExportIDs()
    const masks::Vector{UInt64} = UInt64[]
    # Supports of the rare expressions whose support saturates `Node.packed`.
    const widesupports::Dict{Int32, Int32} = Dict{Int32, Int32}()
    const nodes::Vector{Node} = Node[]
    const alphacache::AlphaCache = AlphaCache()
    # Syntax-only dependency windows; independent of semantic store epochs.
    const dependencywindows::Dict{Tuple{Int32, Int}, UInt64} = Dict{Tuple{Int32, Int}, UInt64}()
    const names::Vector{Int32} = Int32[1]
    const parts::NamePool = NamePool()
    const fingerprints::Dict{Int32, String} = Dict()
    const levels::Vector{Int32} = [ZERO]
    const universes::Universes = Universes()
    const arguments::Vector{Vector{Int32}} = [Int32[]]
    const levelbuf::Vector{Int32} = Int32[]
    const parambuf::Vector{Int32} = Int32[]
    const argids::ListTable = ListTable()
    const literals::Vector{String} = String[]
    const numbers::Dict{Int32, Union{UInt64, BigInt}} = Dict()
    const declarations::NameTable{Declaration} = NameTable{Declaration}()
    const recursors::PooledTable{RecInfo} = PooledTable{RecInfo}()
    const structures::NameTable{StructInfo} = NameTable{StructInfo}()
    const families::PooledTable{Tuple{Int, Int, Vector{Int32}}} = PooledTable{Tuple{Int, Int, Vector{Int32}}}()
    # Inductive family, parameter count and field count of each constructor.
    const constructors::NameTable{NTuple{3, Int32}} = NameTable{NTuple{3, Int32}}()
    # Irrelevant-argument masks by head constant and argument count, see `irrelevantargs`.
    const irrelevant::Memo{ScopeSlot} = Memo{ScopeSlot}(1 << 10)
    # Declaration-derived non-proof tests and temporary argument-probe backoff.
    const typeformers::Memo{ScopeSlot} = Memo{ScopeSlot}(1 << 10)
    const probepenalty::Vector{UInt32} = UInt32[]
    nat::NTuple{3, Int32} = (0, 0, 0)
    bools::NTuple{3, Int32} = (0, 0, 0)
    # Once `ite` matches upstream: `(ite, Decidable.isFalse, Decidable.isTrue)` constructors,
    # or `(ite, Decidable.intro, 0)` when `Decidable` is a structure over `Bool`.
    ite::NTuple{3, Int32} = (0, 0, 0)
    const quot::Dict{String, Int32} = Dict()
    # Quot.mk, Quot.lift and Quot.ind once declared.
    quotmk::Int32 = 0
    quotlift::Int32 = 0
    quotind::Int32 = 0
    const native::PooledTable{Symbol} = PooledTable{Symbol}()
    const intnative::PooledTable{Symbol} = PooledTable{Symbol}()
    intctors::NTuple{2, Int32} = (0, 0)
    const stringops::Vector{Int32} = Int32[]
    # Interned universe data shared by every value.
    const substitutions::Memo{ScopeSlot} = Memo{ScopeSlot}(1 << 12)
    const substs::Vector{Subst} = [Subst(NOLEVELS, NOLEVELS)]
    const levelinsts::Memo{Entry} = Memo(1 << 12)
    const parameterlists::ListTable = ListTable()
    const parameterlistsbyid::Vector{Vector{Int32}} = [NOLEVELS]
    store::Store = Store()
    tables::ValueTables = ValueTables()
    # Inductive and quotient groups own their values and never publish handles.
    const scratch::ValueTables = scratchtables()
    const scratchstore::Store = Store(1 << 12)
    # Staging area for rehashing large tables in place.
    const rehash::Space = Space()
    # Checking state.
    const stack::Stack{Value} = Stack{Value}()
    const exprstack::Stack{Int32} = Stack{Int32}()
    depth::Int = 0
    fuel::Int = 0
    alpha::Bool = false
    itehead::Int32 = 0
    probefuel::Int = -1
    # A second congruence probe may compare projection wrappers before their arguments.
    projectionretry::Bool = false
    samefuel::Int = 0
    paramsid::Int32 = 1
    params::Vector{Int32} = NOLEVELS
    nomemo::Bool = false
    # Constants of unsafe or partial declarations, which no safe declaration may use.
    const unsafenames::Set{Int32} = Set{Int32}()
    deferred::String = ""
end

@inline function exprfacts(e::ExportEnv, id::Integer)::ExprFacts
    n = @inbounds e.nodes[id]
    packed = n.packed >> 2
    support = packed == SUPPORT_SATURATED ? widesupport(e, id) : Int32(packed)
    return ExprFacts(@inbounds(e.masks[id]), support, leveldependent(n))
end
@noinline widesupport(e::ExportEnv, id::Integer)::Int32 = e.widesupports[Int32(id)]
# Record the facts of the next expression; its node must carry them in `withflags`.
function pushfacts!(e::ExportEnv, f::ExprFacts)
    push!(e.masks, f.mask)
    if f.support >= SUPPORT_SATURATED
        e.widesupports[Int32(length(e.masks))] = f.support
    end
    return f
end

function declparams(e::ExportEnv, d::Declaration)
    return @inbounds e.parameterlistsbyid[d.paramsid]
end
