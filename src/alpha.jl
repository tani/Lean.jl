# Canonicalize free variables by first occurrence, retaining the original
# indices separately. A zero in a child mapping denotes that child's binder;
# all other entries are one-based positions in the parent's free slots.
function alpha_children(n::Node)
    return if n.tag == App
        ((n.a, false), (n.b, false))
    elseif (n.tag == Lam || n.tag == Pi)
        ((n.a, false), (n.b, true))
    elseif n.tag == LetTerm
        ((n.a, false), (n.b, false), (n.c, true))
    elseif n.tag == Proj
        ((n.c, false),)
    elseif n.tag == Annot
        ((n.a, false),)
    else
        ()
    end
end

# Both the walk and the stored syntax are bounded. Failure is only a missed
# optimization; callers must use their ordinary comparison in that case.
const ALPHA_WALK_LIMIT = 20_000
const ALPHA_WORK_LIMIT = 120_000
const ALPHA_NODE_LIMIT = 1_000_000
const ALPHA_CELL_LIMIT = 12_000_000

mutable struct AlphaBudget
    walk::Int
    cells::Int
end

# Postorder traversal over the expression DAG; cached children need no work.
function alpha_build!(e::ExportEnv, root::Int32, budget::AlphaBudget)::Union{Nothing, AlphaShape}
    cache = e.alphacache
    stack = Tuple{Int32, Bool}[(root, false)]
    while !isempty(stack)
        budget.walk -= 1
        if budget.walk < 0
            return nothing
        end
        if !alpha_visit!(e, cache, stack, budget)
            return nothing
        end
    end
    return cache.nodes[root]
end

# Visit one stack entry; false when a size limit was exceeded.
function alpha_visit!(e::ExportEnv, cache::AlphaCache, stack, budget::AlphaBudget)::Bool
    id, ready = pop!(stack)
    if haskey(cache.nodes, id)
        return true
    end
    n = @inbounds e.nodes[id]
    children = alpha_children(n)
    if !ready && !isempty(children)
        queue_alpha_children!(stack, cache, id, children)
        return true
    end
    return cache_alpha_node!(cache, id, n, children, budget)
end

# Leave the parent behind the children it still needs.
function queue_alpha_children!(stack, cache::AlphaCache, id::Int32, children)
    push!(stack, (id, true))
    for (child, _) in children
        if !(haskey(cache.nodes, child))
            push!(stack, (child, false))
        end
    end
    return nothing
end

# Store the exact key and the original slot indices for a visited node.
function cache_alpha_node!(cache::AlphaCache, id::Int32, n::Node, children, budget::AlphaBudget)::Bool
    if length(cache.nodes) >= ALPHA_NODE_LIMIT
        return false
    end
    slots = Int32[]
    key = Int32[Int32(n.tag)]
    if !append_alpha_key!(cache, n, children, key, slots, budget)
        return false
    end
    return cache_alpha_shape!(cache, id, key, slots)
end

# The node's own fields followed by its children's translated shapes.
function append_alpha_key!(cache::AlphaCache, n::Node, children, key, slots, budget::AlphaBudget)::Bool
    if n.tag == Bound
        push!(slots, n.a)
        return true
    end
    if isempty(children)
        append!(key, (n.a, n.b, n.c))
        return true
    end
    if n.tag == Proj
        append!(key, (n.a, n.b))
    end
    for (child, binder) in children
        if !(append_alpha_child!(key, slots, cache.nodes[child], binder, budget))
            return false
        end
    end
    return true
end

# Translate the child's canonical slot positions into its parent's.
function append_alpha_child!(key, slots, shape::AlphaShape, binder::Bool, budget::AlphaBudget)::Bool
    push!(key, shape.shape, Int32(length(shape.slots)))
    for index in shape.slots
        budget.cells -= length(slots) + 1
        if budget.cells < 0
            return false
        end
        if binder && index == 0
            push!(key, Int32(0))
            continue
        end
        push!(key, Int32(alpha_slot_position!(slots, index - Int32(binder))))
    end
    return true
end

# One-based position of a parent slot, appending it on first occurrence.
function alpha_slot_position!(slots, slot::Int32)
    pos = findfirst(==(slot), slots)
    if isnothing(pos)
        push!(slots, slot)
        pos = length(slots)
    end
    return pos
end

# Charge even potentially new keys against the cap before interning.
function cache_alpha_shape!(cache::AlphaCache, id::Int32, key, slots)::Bool
    if cache.cells + length(key) + length(slots) > ALPHA_CELL_LIMIT
        return false
    end
    previous = length(cache.keylists)
    shapeid = internlist!(cache.keys, cache.keylists, key)
    cache.cells += length(slots)
    if length(cache.keylists) != previous
        (cache.cells += length(key))
    end
    cache.nodes[id] = AlphaShape(shapeid, slots)
    return true
end

# Exact shapes if available within the attempt's work budget.
function alphashapes(e::ExportEnv, a::Int32, b::Int32)
    cache = e.alphacache.nodes
    x, y = get(cache, a, nothing), get(cache, b, nothing)
    if isnothing(x) || isnothing(y)
        budget = AlphaBudget(ALPHA_WALK_LIMIT, ALPHA_WORK_LIMIT)
        if isnothing(x)
            (x = alpha_build!(e, a, budget))
        end
        if isnothing(x)
            return nothing, nothing
        end
        if isnothing(y)
            (y = alpha_build!(e, b, budget))
        end
    end
    return x, y
end

const ALPHA_FAILED_LIMIT = 1 << 15

# A declaration enables these caches after its first fuel stage.
alphaactive(e::ExportEnv)::Bool = e.alpha

function enterexpensive!(e::ExportEnv)::Nothing
    e.alpha = true
    e.itehead = e.ite[1]
    e.fuel = DECLARATION_FUEL - ALPHA_ADAPTIVE_STEPS
    return nothing
end

function projectionalpha(alpha::Bool, credit::Int)::Bool
    return alpha || credit <= ALPHA_PROBE_FUEL
end

# Proactive discovery: only outside probes, after the adaptive threshold, and
# never again for a root whose bounded walk failed.
function alphadiscover!(e::ExportEnv, id::Int32)::Union{Nothing, AlphaShape}
    cache = e.alphacache
    if e.probefuel >= 0
        return nothing
    end
    if length(cache.failed) >= ALPHA_FAILED_LIMIT
        return nothing
    end
    if id in cache.failed
        return nothing
    end
    shape = alpha_build!(e, id, AlphaBudget(ALPHA_WALK_LIMIT, ALPHA_WORK_LIMIT))
    if isnothing(shape)
        push!(cache.failed, id)
    end
    return shape
end

# Only syntax already canonicalized by comparison is eligible: interning a
# closure must not initiate a potentially expensive shape traversal.
function internclosure!(e::ExportEnv, r::Rec)::Value
    return alphaactive(e) ? canonicalclosure!(e, r) : newvalue!(e, r)
end

@noinline function canonicalclosure!(e::ExportEnv, r::Rec)::Value
    if (e.tables === e.scratch || e.nomemo)
        return newvalue!(e, r)
    end
    if isclosed(@inbounds e.nodes[r.a])
        return newvalue!(e, r)
    end
    shape = get(e.alphacache.nodes, r.a, nothing)
    if isnothing(shape)
        return newvalue!(e, r)
    end
    binder = r.kind == KBINDER
    h = closurefingerprint(e, r, shape, binder)
    if isnothing(h)
        return newvalue!(e, r)
    end
    return reuseclosure!(e, r, shape, h, binder)
end

# Share an exactly matching closure from the window, else intern and record it.
function reuseclosure!(e::ExportEnv, r::Rec, shape::AlphaShape, h::UInt64, binder::Bool)::Value
    window = e.tables.closures
    candidate = Value(memoget(window, h, h))
    if !isnone(candidate) && matchesclosure(e, r, shape, rec(e, candidate), binder)
        return candidate
    end
    value = newvalue!(e, r)
    scopeput!(window, h, h, word(value))
    return value
end

# The fingerprint includes the binder position and the handles in capture order.
function closurefingerprint(e::ExportEnv, r::Rec, shape::AlphaShape, binder::Bool)::Union{Nothing, UInt64}
    env = Env(r.c)
    n = envsize(e, env)
    flags = Int32(r.kind) | (Int32(r.pi) << 8) | (Int32(r.typed) << 9)
    h = mix(mix(UInt64(0xffffffff), nodeword(shape.shape, r.d)), nodeword(r.b, flags))
    for slot in shape.slots
        if binder && slot == 0
            h = mix(h, UInt64(0))
        else
            index = slot - Int32(binder)
            if !(inenv(index, n))
                return nothing
            end
            h = mix(h, word(envget(e, env, index)))
        end
    end
    return h
end

# Reuse is exact even when distinct closures hash to the same entry.
function matchesclosure(e::ExportEnv, r::Rec, shape::AlphaShape, old::Rec, binder::Bool)::Bool
    if !(old.kind == r.kind && old.pi == r.pi && old.typed == r.typed && old.b == r.b && old.d == r.d)
        return false
    end
    other = get(e.alphacache.nodes, old.a, nothing)
    if isnothing(other)
        return false
    end
    return shape.shape == other.shape && closurecaptures(e, shape, other, Env(r.c), Env(old.c), binder)
end

# A hash only locates a candidate. Check binder positions and every actual
# capture, including bounds, before reusing its semantic value.
function closurecaptures(e::ExportEnv, a::AlphaShape, b::AlphaShape, env::Env, other::Env, binder::Bool)::Bool
    if !(length(a.slots) == length(b.slots))
        return false
    end
    if !(0 <= ordinal(other) <= e.store.nenvs)
        return false
    end
    n, m = envsize(e, env), envsize(e, other)
    for (i, j) in zip(a.slots, b.slots)
        if !slotscapture(e, env, other, n, m, i, j, binder)
            return false
        end
    end
    return true
end

# One pair of canonical slots: binder positions must agree, captures must be equal.
function slotscapture(e::ExportEnv, env::Env, other::Env, n, m, i::Int32, j::Int32, binder::Bool)::Bool
    if binder && (i == 0 || j == 0)
        return i == j
    end
    x, y = i - Int32(binder), j - Int32(binder)
    return inenv(x, n) && inenv(y, m) && envget(e, env, x) == envget(e, other, y)
end

# The fingerprint selects a slot; the stored shape, mode, substitution, and
# ordered captures decide whether the previous judgment can be reused.
function alphalookup(e::ExportEnv, id::Int32, env::Env, sub::Int32, mode)
    emptykey = AlphaJudgmentKey(0, 0, 0)
    if (e.nomemo || e.tables === e.scratch || isclosed(@inbounds e.nodes[id]))
        return NONE, emptykey, 0
    end
    shape = alphashape!(e, id)
    if isnothing(shape)
        return NONE, emptykey, 0
    end
    key = AlphaJudgmentKey(shape.shape, sub, UInt8(mode))
    h = judgmentcapturehash(e, key, shape, env)
    if isnothing(h)
        return NONE, emptykey, 0
    end
    value, slot = alphajudgmentslot(e, key, shape, env, h)
    return value, key, slot
end

# The cached shape, discovering it when the adaptive policy allows.
function alphashape!(e::ExportEnv, id::Int32)::Union{Nothing, AlphaShape}
    shape = get(e.alphacache.nodes, id, nothing)
    if isnothing(shape)
        return alphadiscover!(e, id)
    end
    return shape
end

# Raw captures are checked before hashing so invalid scopes cannot hit the cache.
function judgmentcapturehash(e::ExportEnv, key::AlphaJudgmentKey, shape::AlphaShape, env::Env)
    h = mix(mix(UInt64(0xffffffff), nodeword(key.shape, key.sub)), UInt64(key.mode))
    n = envsize(e, env)
    for index in shape.slots
        if !(inenv(index, n))
            return nothing
        end
        h = mix(h, word(envget(e, env, index)))
    end
    return h
end

# Allocate the table on first use and distinguish equality from hash collisions.
function alphajudgmentslot(e::ExportEnv, key::AlphaJudgmentKey, shape::AlphaShape, env::Env, h::UInt64)
    cache = e.tables.alpha
    if isempty(cache.entries)
        cache.entries = zeromemory(AlphaJudgmentEntry, ALPHA_JUDGMENT_SLOTS)
    end
    slot = Int(h & UInt64(ALPHA_JUDGMENT_SLOTS - 1)) + 1
    entry = @inbounds cache.entries[slot]
    if !isnone(entry.value) && entry.key == key
        other = get(e.alphacache.nodes, entry.id, nothing)
        if !isnothing(other) && closurecaptures(e, shape, other, env, entry.env, false)
            return entry.value, slot
        end
    end
    return NONE, slot
end

function alpharemember!(e::ExportEnv, key::AlphaJudgmentKey, slot::Int, id::Int32, env::Env, value::Value)::Value
    if slot != 0
        @inbounds e.tables.alpha.entries[slot] = AlphaJudgmentEntry(key, id, env, value)
    end
    return value
end
