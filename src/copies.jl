# Copies among the loaded terms, and what the variables of a term stand for.
#
# A term under other binders is written with other variable numbers, so an
# export holds many nodes that are one term up to numbering. Two nodes are
# copies when they are equal up to an order-preserving renaming of their loose
# variables, binder names and infos aside. A copy means what the first one
# means once each variable, in order, has the value that the copy reads there,
# so the results for both are kept under the first one.

# `e.reps` holds for each node the first node known to be a copy of it. Its top
# bit marks a node whose variables are not looked up by value: there are more
# than four, or the mask is not exact.
const WIDE = UInt32(1) << 31
# The mask of a node is exact, also under one more binder, when no variable number exceeds 62.
const MASK_BITS = 63
# The most loose variables that a node with copies may read: a rank has 31 bits, one for a binder's variable.
const RANKED_LIMIT = 30

@inline nodemask(e::ExportEnv, id::Int32)::UInt64 = unsafe_load(e.maskptr, id % UInt32)
@inline firstcopy(e::ExportEnv, id::Int32)::UInt32 = unsafe_load(e.repptr, id % UInt32)
exactmask(n::Node)::Bool = nodesupport(n) <= MASK_BITS

# Which of the variables `m`, counted in order, `x` reads. `x` is a subset of `m`; reading all of
# a nonempty `m` has its own code.
const ALL_READ = UInt64(0xffffffff)
@inline function ranks(x::UInt64, m::UInt64)::UInt64
    return (m != 0 && x == m) ? ALL_READ : extractbits(x, m)
end
@inline function operandpart(e::ExportEnv, child::Int32, m::UInt64)::UInt64
    return UInt64(firstcopy(e, child)) | ranks(nodemask(e, child), m) << 32
end
# Both parts of a node with loose variables `m`, or nothing for a node that is only a copy of itself.
@inline function copyparts(e::ExportEnv, n::Node, m::UInt64)::Union{Nothing, NTuple{2, UInt64}}
    if n.tag == App
        return operandpart(e, n.a, m), operandpart(e, n.b, m)
    elseif n.tag == Lam || n.tag == Pi
        # The binder's own variable is the body's first.
        return operandpart(e, n.a, m), operandpart(e, n.b, m << 1 | 1)
    elseif n.tag == Proj
        return operandpart(e, n.c, m), nodeword(n.a, n.b)
    elseif n.tag == Bound
        # Not zero, which marks a vacant slot.
        return UInt64(1), UInt64(0)
    end
    return nothing
end
# A `let` has three operands. The first two stand as the first node known with both of them.
# That entry cannot be taken for one of a whole `let`: an operand's part has the `WIDE` bit or ranks, and
# the bare number of a node has neither.
function letparts!(e::ExportEnv, id::Int32, n::Node, m::UInt64)::NTuple{2, UInt64}
    first = findcopy!(e.copies, id, n.tag, operandpart(e, n.a, m), operandpart(e, n.b, m))
    return UInt64(first), operandpart(e, n.c, m << 1 | 1)
end
@inline copyslot(t::Table{CopySlot}, tag::UInt32, a::UInt64, b::UInt64) = slotat(t, mix(mix(UInt64(tag), a), b))
# The first copy of node `id`, which is recorded as one if there is none yet. An entry lost to a
# collision only makes a later copy count as a first one.
@inline function findcopy!(t::Table{CopySlot}, id::Int32, tag::TermTag, a::UInt64, b::UInt64)::UInt32
    p = copyslot(t, UInt32(tag), a, b)
    x = unsafe_load(p)
    if x.a == a && x.b == b && x.tag == UInt32(tag)
        return x.id
    end
    unsafe_store!(p, CopySlot(a, b, id % UInt32, UInt32(tag)))
    return id % UInt32
end
@inline function representative!(e::ExportEnv, id::Int32)::UInt32
    n = termnode(e, id)
    if isclosed(n)
        return closedrepresentative(e, id, n)
    end
    m = nodemask(e, id)
    c = count_ones(m)
    if !exactmask(n) || c > RANKED_LIMIT
        return id % UInt32 | WIDE
    end
    parts = n.tag == LetTerm ? letparts!(e, id, n, m) : copyparts(e, n, m)
    if isnothing(parts)
        return c > 4 ? id % UInt32 | WIDE : id % UInt32
    end
    return findcopy!(e.copies, id, n.tag, parts[1], parts[2]) | (c > 4 ? WIDE : UInt32(0))
end
# A closed node is a copy of a closed node with the same first-copy operands: it has no loose variables.
@inline function closedrepresentative(e::ExportEnv, id::Int32, n::Node)::UInt32
    parts = n.tag == LetTerm ? letparts!(e, id, n, UInt64(0)) : copyparts(e, n, UInt64(0))
    if isnothing(parts)
        return id % UInt32 | WIDE
    end
    return findcopy!(e.copies, id, n.tag, parts[1], parts[2]) | WIDE
end
# Replace the table of first copies by one for `n` slots, keeping what entries fit.
@noinline function growcopies!(e::ExportEnv, n::Int)
    old = e.copies
    new = Table{CopySlot}(n)
    for i in UInt64(0):old.mask
        x = unsafe_load(slotptr(old, i))
        if !iszero(x.id)
            unsafe_store!(copyslot(new, x.tag, x.a, x.b), x)
        end
    end
    release!(old)
    e.copies = new
    return nothing
end
# Extend `e.reps` to every node there is. Operands precede the nodes that use them.
@noinline function addcopies!(e::ExportEnv)
    done, count = length(e.reps), length(e.nodes)
    wanted = min(nextpow(2, 2count + 1), COPY_SLOTS)
    if wanted > capacity(e.copies)
        growcopies!(e, min(4wanted, COPY_SLOTS))
    end
    resize!(e.reps, count)
    for i in (done + 1):count
        unsafe_store!(e.repptr, representative!(e, i % Int32), i)
    end
    return nothing
end

# Copies that `e.reps` misses, because a node in the term reads variables beyond the mask or too many
# to rank. Finding them takes longer, so only expensive declarations do, one node at a time.

# Wide lookups that an expensive declaration does before it looks for these copies. Most finish sooner,
# and looking costs them more than it saves.
const FAR_WAIT = 1_000_000
@inline function needsfar!(e::ExportEnv, id::Int32)::Bool
    if !e.expensive
        return false
    elseif e.farwait > 0
        e.farwait -= 1
        return false
    end
    return !hasranks(e, id)
end
# Whether `e.reps` compares all of a term.
hasranks(e::ExportEnv, id::Int32)::Bool = get!(() -> newhasranks(e, id), e.hasranks, id)
function newhasranks(e::ExportEnv, id::Int32)::Bool
    n = termnode(e, id)
    if !(isclosed(n) || exactmask(n) && count_ones(nodemask(e, id)) <= RANKED_LIMIT)
        return false
    end
    return all(part -> hasranks(e, part[1]), operands(n))
end
# The operands of a node, each with whether it is under the node's binder.
function operands(n::Node)
    if n.tag == App
        return ((n.a, false), (n.b, false))
    elseif n.tag == Lam || n.tag == Pi
        return ((n.a, false), (n.b, true))
    elseif n.tag == LetTerm
        return ((n.a, false), (n.b, false), (n.c, true))
    elseif n.tag == Proj
        return ((n.c, false),)
    end
    return n.tag == Annot ? ((n.a, false),) : ()
end
function farcopy!(e::ExportEnv, id::Int32)::FarCopy
    n = termnode(e, id)
    if isclosed(n)
        return FarCopy(firstcopy(e, id) % Int32, Int32[])
    elseif n.tag == Bound
        return FarCopy(Int32(0), Int32[n.a])
    end
    return get!(() -> newfarcopy!(e, id, n), e.farcopies, id)
end
# A shape names the first copy of each operand, and which of the node's variables the operand reads.
function newfarcopy!(e::ExportEnv, id::Int32, n::Node)::FarCopy
    parts = [(farcopy!(e, child), binder) for (child, binder) in operands(n)]
    slots = sort!(unique!(Int32[i - binder for (part, binder) in parts for i in part.slots if i >= binder]))
    shape = n.tag == Proj ? Int32[Int32(n.tag), n.a, n.b] : Int32[Int32(n.tag)]
    for (part, binder) in parts
        push!(shape, part.first, length(part.slots))
        # Rank zero is the binder's own variable.
        append!(shape, (i < binder ? 0 : searchsortedfirst(slots, i - binder) for i in part.slots))
    end
    return FarCopy(get!(e.farshapes, shape, id), slots)
end
# The first copy of `id`, and a scope with only the values that `id` reads in `env`. Both are exact,
# so two terms with the same pair have the same value.
function farscope!(e::ExportEnv, id::Int32, env::Env)::Tuple{Int32, Env}
    copy = farcopy!(e, id)
    scope = EMPTY
    for i in Iterators.reverse(copy.slots)
        scope = pushenv(e, scope, envget(e, env, i))
    end
    return copy.first, scope
end

@inline function packwords(near::Ptr{UInt8}, control::Ptr{UInt8})
    return reinterpret(NTuple{2, UInt64}, shufflebytes(load(Vec16, near), load(Vec16, control)))
end
# The values that `env` has in the slots `m`, one to four of them, in order and with zeros after them.
@inline function readvalues(e::ExportEnv, env::Env, m::UInt64)::NTuple{2, UInt64}
    p = envptr(e, env)
    while iszero(m & 15)
        p = envptr(e, load(Env, p, ENV_FAR))
        m >>= 4
    end
    lo, hi = packwords(p, e.packs + 16 * (m & 15))
    c = count_ones(m & 15)
    m >>= 4
    while !iszero(m)
        p = envptr(e, load(Env, p, ENV_FAR))
        x, y = packwords(p, e.packs + PACK_STRIDE * c + 16 * (m & 15))
        lo, hi = lo | x, hi | y
        c += count_ones(m & 15)
        m >>= 4
    end
    return lo, hi
end
# Extend the hash `h` by the values that `env` has in the slots `m`.
function hashvalues(e::ExportEnv, env::Env, m::UInt64, h::UInt64)::UInt64
    p = envptr(e, env)
    while !iszero(m)
        g = m & 15
        while !iszero(g)
            h = UInt64(crcstep(h % UInt32, load(UInt32, p, 4 * trailing_zeros(g))))
            g &= g - 1
        end
        p = envptr(e, load(Env, p, ENV_FAR))
        m >>= 4
    end
    return h
end

# Whether two environments hold the same values in the slots named by `m`.
@inline function agree(e::ExportEnv, a::Env, b::Env, m::UInt64)::Bool
    while (a != b && !iszero(m))
        p, q = envptr(e, a), envptr(e, b)
        x, y, c = load(EnvRec, p).near, load(EnvRec, q).near, e.packs + COVER_OFFSET + 16 * (m & 15)
        if !iszero((x[1] ⊻ y[1]) & load(UInt64, c) | (x[2] ⊻ y[2]) & load(UInt64, c, 8))
            return false
        end
        a, b = load(Env, p, ENV_FAR), load(Env, q, ENV_FAR)
        m >>= 4
    end
    return true
end
# Whether the slots `ma` of `a` hold, in order, what the as many slots `mb` of `b` do.
@inline function samevalues(e::ExportEnv, a::Env, ma::UInt64, b::Env, mb::UInt64)::Bool
    return ma == mb ? agree(e, a, b, ma) : samemoved(e, a, ma, b, mb)
end
@noinline function samemoved(e::ExportEnv, a::Env, ma::UInt64, b::Env, mb::UInt64)::Bool
    # Mostly the same slots, further in for one of the two.
    i, j = trailing_zeros(ma), trailing_zeros(mb)
    if ma >> i == mb >> j
        return agree(e, envdrop(e, a, i), envdrop(e, b, j), ma >> i)
    end
    while (!iszero(ma) && !iszero(mb))
        if envget(e, a, trailing_zeros(ma) % Int32) != envget(e, b, trailing_zeros(mb) % Int32)
            return false
        end
        ma &= ma - 1
        mb &= mb - 1
    end
    return ma == mb
end

# Closures. A closure stands for its binder expression in its environment, and
# is interned by what it means: the first copy of the expression, the
# substitution and the captured values. It keeps the expression and the
# environment that it was first made with.
@inline function closurehash(e::ExportEnv, tags::UInt32, id::Int32, env::Env, sub::Int32)::UInt32
    q = firstcopy(e, id)
    h = mix(UInt64(tags), UInt64(q) | UInt64(sub % UInt32) << 32)
    n = termnode(e, id)
    if isclosed(n)
        return h % UInt32
    end
    return (exactmask(n) ? hashvalues(e, env, nodemask(e, id), h) : mix(h, word(env))) % UInt32
end
# Whether closure `v` is the one that these parts describe.
function sameclosure(e::ExportEnv, v::Value, tags::UInt32, id::Int32, env::Env, sub::Int32)::Bool
    r = rec(e, v)
    if r.flags & ~OPENNESS != tags || bindersub(e, v) != sub || firstcopy(e, r.a) != firstcopy(e, id)
        return false
    end
    n = termnode(e, id)
    if isclosed(n)
        return true
    end
    return exactmask(n) ? samevalues(e, Env(r.c), nodemask(e, r.a), env, nodemask(e, id)) : Env(r.c) == env
end
@noinline function internclosure!(e::ExportEnv, tags::UInt32, id::Int32, env::Env, sub::Int32)::Value
    h = closurehash(e, tags, id, env, sub)
    t = e.interned
    i = UInt64(h) & t.mask
    while true
        s = unsafe_load(slotptr(t, i))
        if iszero(s)
            scope = isclosed(termnode(e, id)) ? EMPTY : env
            return addvalue!(e, i, h, Rec(tags, id, Int32(0), ordinal(scope)), sub)
        end
        if s % UInt32 == h && sameclosure(e, Value(s >> 32), tags, id, env, sub)
            return Value(s >> 32)
        end
        i = (i + 1) & t.mask
    end
    return
end
# Whether a closure captures a value that can mention a free local.
function capturesopen(e::ExportEnv, r::Rec)::Bool
    n = termnode(e, r.a)
    m = isclosed(n) ? UInt64(0) : exactmask(n) ? nodemask(e, r.a) : typemax(UInt64)
    env = Env(r.c)
    while (!iszero(m) && !isempty(env))
        if isodd(m) && !isnone(envhead(e, env)) && isopen(e, envhead(e, env))
            return true
        end
        env = envtail(e, env)
        m = exactmask(n) ? m >> 1 : m
    end
    return false
end
