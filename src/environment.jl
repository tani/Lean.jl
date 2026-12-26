@enum TermTag::UInt8 Bound SortTerm ConstTerm App Lam Pi LetTerm Proj NatLit StrLit Annot BytesLit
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
# Most expressions an export may hold.
const NODE_LIMIT = 1 << 30
# Syntax IDs were validated at import.
@inline termnode(e, id::Integer)::Node = unsafe_load(e.nodeptr, id % UInt32)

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
    projections::Bool
    eta::Bool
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

# The parts of a value store. The one in use has them in fields of the same
# names of `ExportEnv`, see `usestore!`. The arrays of values, environments and
# arguments are shared: each store owns a range of handles and offsets in them.
mutable struct Store
    # The handles of a store follow this one, for values and environments alike.
    const base::Int32
    # Last value and environment, and the last ones that leave room for another.
    count::Int32
    valuelimit::Int32
    nenvs::Int32
    envlimit::Int32
    # Used and usable slots of the argument pool.
    nargs::Int
    poollimit::Int
    recspace::Space
    envspace::Space
    argspace::Space
    interned::Table{UInt64}
    scopes::Table{UInt32}
    # Results by expression and scope, results of closed expressions, and Pi instantiations.
    open::Table{OpenSlot}
    wideopen::Table{OpenSlot}
    closed::Table{ScopeSlot}
    insts::Table{ScopeSlot}
    # Settled conversions, and pairs that comparing arguments did not settle.
    verdicts::Table{PairSlot}
    failures::Table{PairSlot}
    bignats::Vector{BigInt}
end

# Table sizes in slots. A durable store starts small and widens its caches once it has grown.
const DURABLE_SIZES = (
    values = 1 << 15, scopes = 1 << 15, open = 1 << 14, wideopen = 1 << 14,
    terms = 1 << 14, pairs = 1 << 14,
)
const WIDE_SIZES = (open = 1 << 23, wideopen = 1 << 22, terms = 1 << 21, pairs = 1 << 22)
const SCRATCH_SIZES = (
    values = 1 << 11, scopes = 1 << 11, open = 1 << 10, wideopen = 1 << 10,
    terms = 1 << 10, pairs = 1 << 9,
)
# Values that a durable store holds before its caches are widened.
const WIDENING_COUNT = 1 << 17
const SHRINK_FACTOR = 8
# Handles 1 and 2 are the sentinels.
const SENTINELS = Int32(2)
# The last handle that leaves room for another one, in the array and in the table that interns them.
function handlelimit(base::Int32, space::Space, bytes::Int, table::Table)::Int32
    return base + Int32(min(space.usable ÷ bytes - SENTINELS - 1, capacity(table) >> 1))
end
# Store `i` of two in the shared arrays, counted from zero.
function Store(arrays::NTuple{3, Space}, i::Int, sizes)
    base = Int32(i * VALUE_LIMIT) + SENTINELS
    recspace, envspace, argspace = map(whole -> subspace(whole, i, 2), arrays)
    foreach(space -> ensure!(space, COMMIT_GRANULE), (recspace, envspace, argspace))
    for v in 1:SENTINELS
        store!(recspace.base + REC_BYTES * v, Rec(KSENTINEL | FLAG_SHUT, 0))
    end
    interned, scopes = Table{UInt64}(sizes.values), Table{UInt32}(sizes.scopes)
    return Store(
        base, base, handlelimit(base, recspace, REC_BYTES, interned),
        base, handlelimit(base, envspace, ENV_BYTES, scopes),
        i * POOL_LIMIT, i * POOL_LIMIT + argspace.usable ÷ sizeof(Value), recspace, envspace, argspace,
        interned, scopes, Table{OpenSlot}(sizes.open), Table{OpenSlot}(sizes.wideopen),
        Table{ScopeSlot}(sizes.terms), Table{ScopeSlot}(sizes.terms),
        Table{PairSlot}(sizes.pairs), Table{PairSlot}(sizes.pairs), BigInt[],
    )
end
function sharedarrays()
    limits = (VALUE_LIMIT * REC_BYTES, VALUE_LIMIT * ENV_BYTES, POOL_LIMIT * sizeof(Value))
    return map(bytes -> Space(2 * bytes, 0), limits)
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
    return while true
        id = @inbounds slots[i]
        if id == 0
            return newlist!(t, lists, list, i)
        end
        if samelist(@inbounds(lists[id]), list)
            return id
        end
        i = (i & mask) + 1
    end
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

# Working storage of case selection, see caseselect.jl.
# An operand is a positive value handle or a negative index into `thunks`. A scope is a nonnegative
# environment handle or a negative index into `links`. Neither kind of index outlives its selection.
struct Thunk
    id::Int32
    scope::Int32
    sub::Int32
    value::Value
end
struct ScopeLink
    head::Int32
    tail::Int32
end
struct Selector
    thunks::Stack{Thunk}
    links::Stack{ScopeLink}
    # Pending operands, the next one on top.
    operands::Stack{Int32}
    # Operands needed before a constant selects, by name: -1 for never and 0 for unknown.
    arities::Vector{Int32}
end
Selector() = Selector(Stack{Thunk}(), Stack{ScopeLink}(), Stack{Int32}(), Int32[])

Base.@kwdef mutable struct ExportEnv
    renovation::Bool = false
    const nameids::ExportIDs = ExportIDs()
    const levelids::ExportIDs = ExportIDs()
    const termids::ExportIDs = ExportIDs()
    # Expressions by ID with their variable masks and first copies, see `addcopies!`.
    # The addresses never change, so readers of single elements use them directly.
    const nodes::Column{Node} = Column{Node}(NODE_LIMIT)
    const masks::Column{UInt64} = Column{UInt64}(NODE_LIMIT)
    const reps::Column{UInt32} = Column{UInt32}(NODE_LIMIT)
    const nodeptr::Ptr{Node} = nodes.ptr
    const maskptr::Ptr{UInt64} = masks.ptr
    const repptr::Ptr{UInt32} = reps.ptr
    copies::Table{CopySlot} = Table{CopySlot}(1 << 12)
    const packs::Ptr{UInt8} = pointer(PACKS)
    # Supports of the rare expressions whose support saturates `Node.packed`.
    const widesupports::Dict{Int32, Int32} = Dict{Int32, Int32}()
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
    # Type, body and parameters of recently checked declarations.
    const validated::Table{OpenSlot} = Table{OpenSlot}(1 << 16)
    const declarations::NameTable{Declaration} = NameTable{Declaration}()
    const recursors::PooledTable{RecInfo} = PooledTable{RecInfo}()
    const structures::NameTable{StructInfo} = NameTable{StructInfo}()
    const mutuals::Dict{Int32, Vector{Int32}} = Dict{Int32, Vector{Int32}}()
    const families::PooledTable{Tuple{Int, Int, Vector{Int32}}} = PooledTable{Tuple{Int, Int, Vector{Int32}}}()
    # Inductive family, parameter count and field count of each constructor.
    const constructors::NameTable{NTuple{3, Int32}} = NameTable{NTuple{3, Int32}}()
    # Irrelevant-argument masks by head constant and argument count, see `irrelevantargs`.
    const irrelevant::Memo = Memo()
    # Declaration-derived non-proof tests and temporary argument-probe backoff.
    const typeformers::Memo = Memo()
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
    const substitutions::Memo = Memo()
    const substs::Vector{Subst} = [Subst(NOLEVELS, NOLEVELS)]
    const levelinsts::Memo = Memo()
    const parameterlists::ListTable = ListTable()
    const parameterlistsbyid::Vector{Vector{Int32}} = [NOLEVELS]

    # Value records, environments and arguments by handle or offset. They never move.
    const arrays::NTuple{3, Space} = sharedarrays()
    const recs::Ptr{UInt8} = arrays[1].base
    const envs::Ptr{UInt8} = arrays[2].base
    const args::Ptr{Value} = Ptr{Value}(arrays[3].base)
    const durable::Store = Store(arrays, 0, DURABLE_SIZES)
    const scratch::Store = Store(arrays, 1, SCRATCH_SIZES)
    # The parts of the store in use, see `Store`.
    base::Int32 = durable.base
    count::Int32 = durable.count
    valuelimit::Int32 = durable.valuelimit
    nenvs::Int32 = durable.nenvs
    envlimit::Int32 = durable.envlimit
    nargs::Int = durable.nargs
    poollimit::Int = durable.poollimit
    recspace::Space = durable.recspace
    envspace::Space = durable.envspace
    argspace::Space = durable.argspace
    interned::Table{UInt64} = durable.interned
    scopes::Table{UInt32} = durable.scopes
    open::Table{OpenSlot} = durable.open
    wideopen::Table{OpenSlot} = durable.wideopen
    closed::Table{ScopeSlot} = durable.closed
    insts::Table{ScopeSlot} = durable.insts
    verdicts::Table{PairSlot} = durable.verdicts
    failures::Table{PairSlot} = durable.failures
    bignats::Vector{BigInt} = durable.bignats
    scratching::Bool = false

    # Checking state.
    const stack::Stack{Value} = Stack{Value}()
    const exprstack::Stack{Int32} = Stack{Int32}()
    const selector::Selector = Selector()
    # The types of the open binders, outermost first.
    const scope::Memory{Value} = Memory{Value}(undef, SCOPE_LIMIT)
    depth::Int = 0
    fuel::Int = 0
    # Set once a declaration has used up its first steps.
    expensive::Bool = false
    itehead::Int32 = 0
    # Instance probes are skipped unless this is positive, see `iteinstanceprobe`.
    itecredit::Int = 0
    probefuel::Int = -1
    # A second congruence probe may compare projection wrappers before their arguments.
    projectionretry::Bool = false
    paramsid::Int32 = 1
    params::Vector{Int32} = NOLEVELS
    nomemo::Bool = false
    # Constants of unsafe or partial declarations, which no safe declaration may use.
    const unsafenames::Set{Int32} = Set{Int32}()
    deferred::String = ""
end
# Copy the parts of the store in use to `store` or back.
@generated function keepstore!(store::Store, e::ExportEnv)
    names = filter(!=(:base), fieldnames(Store))
    return Expr(:block, (:(store.$name = e.$name) for name in names)..., :nothing)
end
@generated function usestore!(e::ExportEnv, store::Store)
    return Expr(:block, (:(e.$name = store.$name) for name in fieldnames(Store))..., :nothing)
end

# Make room for more values, in the array and in the table that interns them.
@noinline function growvalues!(e::ExportEnv)
    used = Int(e.count - e.base)
    if 2 * (used + 1) > capacity(e.interned)
        growinterned!(e)
    end
    ensure!(e.recspace, (used + 2 + SENTINELS) * REC_BYTES)
    e.valuelimit = handlelimit(e.base, e.recspace, REC_BYTES, e.interned)
    return nothing
end
@noinline function growenvs!(e::ExportEnv)
    used = Int(e.nenvs - e.base)
    if 2 * (used + 1) > capacity(e.scopes)
        growscopes!(e, e.base)
    end
    ensure!(e.envspace, (used + 2 + SENTINELS) * ENV_BYTES)
    e.envlimit = handlelimit(e.base, e.envspace, ENV_BYTES, e.scopes)
    return nothing
end
# The first slot of the argument pool that belongs to the store in use.
@inline argstart(e::ExportEnv)::Int = Int((Ptr{Value}(e.argspace.base) - e.args) ÷ sizeof(Value)) % Int
@noinline function growargs!(e::ExportEnv, n::Int)
    start = argstart(e)
    ensure!(e.argspace, (e.nargs - start + n) * sizeof(Value))
    e.poollimit = start + e.argspace.usable ÷ sizeof(Value)
    return nothing
end

# Forget every value of the store in use, with its caches.
function emptystore!(e::ExportEnv)
    foreach(clear!, (e.interned, e.scopes))
    foreach(clear!, (e.open, e.wideopen, e.closed, e.insts, e.verdicts, e.failures))
    e.count, e.nenvs, e.nargs = e.base, e.base, argstart(e)
    empty!(e.bignats)
    return nothing
end
# Replace the tables of the store in use that outgrew their first sizes, so that later users do not clear them.
function shrinktables!(e::ExportEnv, sizes)
    if capacity(e.interned) > SHRINK_FACTOR * sizes.values
        release!(e.interned)
        e.interned = Table{UInt64}(sizes.values)
        e.valuelimit = handlelimit(e.base, e.recspace, REC_BYTES, e.interned)
    end
    if capacity(e.scopes) > SHRINK_FACTOR * sizes.scopes
        release!(e.scopes)
        e.scopes = Table{UInt32}(sizes.scopes)
        e.envlimit = handlelimit(e.base, e.envspace, ENV_BYTES, e.scopes)
    end
    return nothing
end
# Replace the caches of the store in use by wide ones.
function widencaches!(e::ExportEnv)
    foreach(release!, (e.open, e.wideopen, e.closed, e.insts, e.verdicts, e.failures))
    e.open, e.wideopen = Table{OpenSlot}(WIDE_SIZES.open), Table{OpenSlot}(WIDE_SIZES.wideopen)
    e.closed, e.insts = Table{ScopeSlot}(WIDE_SIZES.terms), Table{ScopeSlot}(WIDE_SIZES.terms)
    e.verdicts, e.failures = Table{PairSlot}(WIDE_SIZES.pairs), Table{PairSlot}(WIDE_SIZES.pairs)
    return nothing
end

@inline function exprfacts(e::ExportEnv, id::Integer)::ExprFacts
    n = termnode(e, id)
    packed = n.packed >> 2
    support = packed == SUPPORT_SATURATED ? widesupport(e, id) : Int32(packed)
    return ExprFacts(unsafe_load(e.maskptr, id), support, leveldependent(n))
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
