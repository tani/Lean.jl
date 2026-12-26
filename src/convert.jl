# Definitional equality. Interned values make most comparisons a handle
# test; settled pairs are remembered in a verdict table.

# Steps a same-head argument probe may take before both sides unfold.
const PROBE_BUDGET = 16384
# A bounded probe counts its steps in `fuel`; this sentinel marks it without
# presenting a positive probe credit to the evaluator.
const PROBE_HIDDEN = -2

orderedpair(a::Value, b::Value)::UInt64 = ordinal(a) < ordinal(b) ? PairKey(a, b) : PairKey(b, a)

@inline function defeqdistinct(e::ExportEnv, t::Value, s::Value)::Bool
    key = orderedpair(t, s)
    known = fetchflag(e.verdicts, key)
    return known >= 0 ? known == 1 : defeqmiss(e, t, s, key)
end
@noinline function defeqmiss(e::ExportEnv, t::Value, s::Value, key::UInt64)::Bool
    tick!(e)
    q = quick(e, t, s)
    r = q >= 0 ? q == 1 : defeqcore(e, t, s)
    keep = r || !islambda(e, t) && !islambda(e, s)
    if keep && !e.nomemo
        storeflag!(e.verdicts, key, r)
    end
    return r
end
function samelevels(e::ExportEnv, a::Int32, b::Int32)
    return a == b || unequallists(e, a, b)
end
@noinline unequallists(e::ExportEnv, a::Int32, b::Int32) = samelevels(e, levellist(e, a), levellist(e, b))
function samelevels(e::ExportEnv, a::Vector{Int32}, b::Vector{Int32})
    return length(a) == length(b) && all(i -> ueq(e.universes, a[i], b[i]), eachindex(a))
end
function sameconst(e::ExportEnv, a::Rec, b::Rec)
    return a.a == b.a && samelevels(e, a.b, b.b)
end
# Level and literal comparisons that need tables run out of line.
function samelevel(e::ExportEnv, a::Int32, b::Int32)
    return a == b || levelsequal(e, a, b)
end
@noinline levelsequal(e::ExportEnv, a::Int32, b::Int32) = ueq(e.universes, a, b)
@noinline sameliteral(e::ExportEnv, a::Value, b::Value) = literal(e, a) == literal(e, b)
# Numerals of either representation with the same number.
@noinline samenat(e::ExportEnv, a::Value, b::Value) = isnat(e, a) && isnat(e, b) && natval(e, a) == natval(e, b)

# Cached weak-head reductions are definitionally equal to their inputs, so a
# match settles equality; missing or unequal cached forms remain inconclusive.
function cachedwhnfequal(e::ExportEnv, t::Value, s::Value)::Bool
    if !(isapp(e, t) && isapp(e, s))
        return false
    end
    a, b = getwhnf(e, t), getwhnf(e, s)
    return !isnone(a) && (a == s || a == b) || !isnone(b) && b == t
end
# Cached reducts are definitionally equal to their inputs. If they are unary
# applications of the identical head, equal arguments prove equality by
# congruence. Only cached positive matches count; all other cases fall back.
function cachedunary(e::ExportEnv, t::Value, s::Value)::Bool
    a, b = getwhnf(e, t), getwhnf(e, s)
    if isnone(a) || isnone(b) || !(isapp(e, a) && isapp(e, b))
        return false
    end
    if nargs(e, a) != 1 || nargs(e, b) != 1 || apphead(e, a) != apphead(e, b)
        return false
    end
    x, y = argument(e, a, 1), argument(e, b, 1)
    return x == y || cachedwhnfequal(e, x, y)
end

@inline function defeqquickcore(e::ExportEnv, t::Value, s::Value)::Bool
    q = quick(e, t, s)
    return q >= 0 ? q == 1 : defeqcore(e, t, s)
end
function defeqcore(e::ExportEnv, t::Value, s::Value)::Bool
    rt, rs = rec(e, t), rec(e, s)
    if rt.kind == KAPP && rs.kind == KAPP
        m = appmatch(e, t, s, rt, rs)
        if m >= 0
            return m == 1
        end
        if cachedwhnfequal(e, t, s) || (e.projectionretry && e.probefuel > 1 && projectionfirst(e, t, s))
            return true
        end
        if m == -1 && probeargs(e, t, s)
            return true
        end
    end
    p = typeformer(e, t) ? -1 : proofirrelevant(e, t, s)
    return p >= 0 ? p == 1 : defeqreduced(e, t, s)
end
binaryapp(e::ExportEnv, v::Value, head::Value)::Bool =
    isapp(e, v) && nargs(e, v) == 2 && apphead(e, v) == head

# Compare long left-associated applications from their shared base outwards.
# Each right argument then gets its own conversion check. Failure only means
# the caller must fall back to probing or unfolding the original terms.
function foldcongruent(e::ExportEnv, t::Value, s::Value)::Bool
    head = apphead(e, t)
    pairs = Tuple{Value, Value}[]
    while t != s
        if !(binaryapp(e, t, head) && binaryapp(e, s, head))
            return false
        end
        tick!(e)
        push!(pairs, (argument(e, t, 2), argument(e, s, 2)))
        t, s = argument(e, t, 1), argument(e, s, 1)
    end
    for (a, b) in Iterators.reverse(pairs)
        if !(@defeq(e, a, b))
            return false
        end
    end
    return true
end
# Classify a pair of applications with equal argument counts: 1 equal, 0
# unequal inductive family applications that cannot reduce, -1 a same-head
# unfoldable pair that argument congruence may settle, -2 unknown.
function appmatch(e::ExportEnv, t::Value, s::Value, rt::Rec, rs::Rec)::Int
    if rt.count != rs.count
        return -2
    end
    hr, hs = rec(e, Value(rt.a)), rec(e, Value(rs.a))
    if !(hr.kind == KCONST && hs.kind == KCONST && hr.a == hs.a && samelevels(e, hr.b, hs.b))
        return -2
    end
    if deltaheight(e, Value(rt.a)) >= 0
        return -1
    end
    eq = @argseq(e, t, s)
    return (eq || haskey(e.families, hr.a)) ? answer(eq) : -2
end
function defeqreduced(e::ExportEnv, t::Value, s::Value)::Bool
    tn, sn = whnfcore(e, t), whnfcore(e, s)
    if tn != t || sn != s
        q = quick(e, tn, sn)
        if q >= 0
            return q == 1
        end
    end
    code, ts, ss = lazydelta(e, tn, sn)
    if !(code == STUCK)
        return code == SETTLED_EQUAL
    end
    return defeqstuck(e, ts, ss)
end
# `lazydelta` passes forms already reduced by `whnfcore`.
function defeqstuck(e::ExportEnv, t::Value, s::Value)::Bool
    rt, rs = rec(e, t), rec(e, s)
    if rt.kind == KCONST && rs.kind == KCONST && sameconst(e, rt, rs)
        return true
    end
    if rt.kind == KPROJ && rs.kind == KPROJ && rt.a == rs.a && rt.b == rs.b && @defeq(e, Value(rt.c), Value(rs.c))
        return true
    end
    if rt.kind == KAPP && rs.kind == KAPP && @defeqapp(e, t, s)
        return true
    end
    if (rt.kind == KBINDER || rs.kind == KBINDER) && (eta(e, t, s) || eta(e, s, t))
        return true
    end
    if (rt.kind == KAPP || rs.kind == KAPP) && (etastruct(e, t, s) || etastruct(e, s, t))
        return true
    end
    r = stringexpand(e, t, s)
    return r >= 0 ? r == 1 : ((e.renovation && partialeta(e, t, s)) || unitlike(e, t, s))
end
# Answers of the partial tests below: -1 for unknown, else 0 or 1.
answer(r::Bool)::Int = Int(r)
@cycleinline function quickrec(e::ExportEnv, t::Value, s::Value)::Int
    rt, rs = rec(e, t), rec(e, s)
    k = rt.kind
    if k == KBINDER && rs.kind == KBINDER && rt.pi == rs.pi
        return answer(defeqbinder(e, t, s))
    end
    if !(k == rs.kind)
        return (isnat(e, t) && isnat(e, s)) ? answer(samenat(e, t, s)) : -1
    end
    return quicklit(e, t, s, rt, rs, k)
end
function quick(e::ExportEnv, t::Value, s::Value)::Int
    if t == s
        return 1
    end
    return @quickrec(e, t, s)
end
function quicklit(e::ExportEnv, t::Value, s::Value, rt::Rec, rs::Rec, k)::Int
    if k == KSORT
        return answer(samelevel(e, rt.a, rs.a))
    end
    if k in (KNAT, KBIGNAT)
        return answer(samenat(e, t, s))
    end
    if k == KSTR
        return answer(sameliteral(e, t, s))
    end
    return -1
end
function defeqbinder(e::ExportEnv, t::Value, s::Value)::Bool
    depth = e.depth
    r = defeqbinders(e, t, s)
    e.depth = depth
    return r
end

function defeqbinders(e::ExportEnv, t::Value, s::Value)::Bool
    while true
        rt, rs = rec(e, t), rec(e, s)
        if !(rt.kind == KBINDER && rs.kind == KBINDER && rt.pi == rs.pi)
            return @defeq(e, t, s)
        end
        td, sd = @binderdom(e, t), @binderdom(e, s)
        if !(td == sd || defeqdistinct(e, td, sd))
            return false
        end
        if bindersub(e, t) == bindersub(e, s) && samebinderbodies(e, rt, rs)
            return true
        end
        x = openbodies!(e, t, s, sd)
        t, s = enter(e, t, x), enter(e, s, x)
    end
    return
end
# Whether two binders of one domain have the same body in scopes that agree on what it captures.
function samebinderbodies(e::ExportEnv, rt::Rec, rs::Rec)::Bool
    t, s = termnode(e, rt.a).b, termnode(e, rs.a).b
    if rt.typed != rs.typed || firstcopy(e, t) != firstcopy(e, s)
        return false
    end
    n = termnode(e, t)
    if isclosed(n)
        return true
    end
    a, b = nodemask(e, t), nodemask(e, s)
    # Slot zero is the binder itself, not a captured value.
    return exactmask(n) && isodd(a) == isodd(b) && samevalues(e, Env(rt.c), a >> 1, Env(rs.c), b >> 1)
end
# The local under which two binder bodies are compared, or a placeholder when neither reads it.
function openbodies!(e::ExportEnv, t::Value, s::Value, dom::Value)::Value
    return (readsarg(e, t) || readsarg(e, s)) ? openbinder!(e, dom) : UNUSED
end

# Whether the head's declared type shows `v` is a type, hence not a proof.
function typeformer(e::ExportEnv, v::Value)::Bool
    k = kind(e, v)
    if k in (KSORT, KNAT, KBIGNAT, KSTR)
        return true
    end
    if k == KBINDER
        return rec(e, v).pi
    end
    return typeformerdecl(e, v, k)
end
function typeformerdecl(e::ExportEnv, v::Value, k)::Bool
    head = headval(e, v)
    if !(isconst(e, head))
        return false
    end
    return nonproofhead(e, constname(e, head), k == KAPP ? nargs(e, v) : 0)
end
# Only a positive syntactic result is cached; declarations can be installed incrementally.
function nonproofhead(e::ExportEnv, name::Int32, count::Int)::Bool
    d = get(e.declarations, name, nothing)
    if isnothing(d)
        return false
    end
    key = nodeword(name, Int32(count))
    if !iszero(memoget(e.typeformers, key))
        return true
    end
    if !declaresnonproof(e, d, count)
        return false
    end
    memoput!(e.typeformers, key, UInt64(1))
    return true
end
function declaresnonproof(e::ExportEnv, d::Declaration, count::Int)::Bool
    id, binders = d.ty, 0
    while e.nodes[id].tag == Pi
        id, binders = e.nodes[id].b, binders + 1
    end
    return binders >= count && (e.nodes[id].tag == SortTerm || positivetype(e, d.ty, binders, id))
end
# A constant or telescope variable whose type ends in a positive sort denotes data.
function positivetype(e::ExportEnv, ty::Int32, binders::Int, id::Int32)::Bool
    k = 0
    n = e.nodes[id]
    while n.tag == App
        k += 1
        n = e.nodes[n.a]
    end
    if n.tag == ConstTerm
        return positivesort(e, n.a, k)
    end
    return n.tag == Bound && n.a < binders && positivetail(e, binderdomain(e, ty, binders - 1 - n.a), k)
end
function binderdomain(e::ExportEnv, ty::Int32, skip::Int)::Int32
    for _ in 1:skip
        ty = e.nodes[ty].b
    end
    return e.nodes[ty].a
end
# Whether `k` arguments to the constant `name` leave a sort above Prop.
function positivesort(e::ExportEnv, name::Int32, k::Int)::Bool
    d = get(e.declarations, name, nothing)
    return !isnothing(d) && positivetail(e, d.ty, k)
end
function positivetail(e::ExportEnv, ty::Int32, k::Int)::Bool
    for _ in 1:k
        m = e.nodes[ty]
        if !(m.tag == Pi)
            return false
        end
        ty = m.b
    end
    m = e.nodes[ty]
    return m.tag == SortTerm && positivelevel(e, m.a)
end
function positivelevel(e::ExportEnv, id::Int32)::Bool
    n = e.universes.nodes[id]
    return n.tag == LSucc ||
        (n.tag == LMax && (positivelevel(e, n.a) || positivelevel(e, n.b))) ||
        (n.tag == LIMax && positivelevel(e, n.b))
end
function proofirrelevant(e::ExportEnv, t::Value, s::Value)::Int
    tt = valuetype(e, t)
    if !(isprop(e, tt))
        return -1
    end
    return answer(@defeq(e, tt, valuetype(e, s)))
end

# Inside an existing bounded probe, compare selected fields before the
# arguments of their common projection wrapper. A failed attempt is unknown.
function projectionfirst(e::ExportEnv, t::Value, s::Value)::Bool
    if e.fuel <= 1 || !(projectionwrapper(e, t, s))
        return false
    end
    return projectionprobe(e, t, s)
end
function projectionprobe(e::ExportEnv, t::Value, s::Value)::Bool
    # Reserve the enclosing probe's remaining steps for its original
    # congruence comparison if projection reduction cannot settle the pair.
    credit, itehead = e.probefuel, e.itehead
    stack, exprs = length(e.stack), length(e.exprstack)
    return @boundedprobe e min(e.fuel - 1, 512) min(credit - 1, 8) begin
        e.itehead = (e.expensive || credit <= SMALL_CREDIT) ? e.ite[1] : Int32(0)
        try
            projectioncompare(e, t, s)
        catch err
            if !(err isa ProbeExhausted)
                rethrow()
            end
            truncate!(e.stack, stack)
            truncate!(e.exprstack, exprs)
            false
        finally
            e.itehead = itehead
        end
    end
end
function projectioncompare(e::ExportEnv, t::Value, s::Value)::Bool
    u, v = unfold(e, t), unfold(e, s)
    if isnone(u) || isnone(v) || !(kind(e, u) == KPROJ || kind(e, v) == KPROJ)
        return false
    end
    a, b = whnfcore(e, u), whnfcore(e, v)
    if a == t && b == s
        return false
    end
    return a == b || defeqdistinct(e, a, b)
end
function projectionwrapper(e::ExportEnv, t::Value, s::Value)::Bool
    if !(isapp(e, t) && isapp(e, s) && sameheadconsts(e, t, s))
        return false
    end
    name = constname(e, apphead(e, t))
    d = get(e.declarations, name, nothing)
    if isnothing(d) || unreadable(e, name, d)
        return false
    end
    id, _ = leadinglambdas(e, d.body, nargs(e, t))
    return e.nodes[id].tag == Proj
end

# Applications of one unfoldable constant are equal when their arguments
# are; a bounded probe tries that before unfolding.
function sameheadprobe(e::ExportEnv, t::Value, s::Value)::Bool
    if !(isapp(e, t) && isapp(e, s))
        return false
    end
    if !(nargs(e, t) == nargs(e, s))
        return false
    end
    if !sameheadconsts(e, t, s)
        return false
    end
    return probeargs(e, t, s)
end
function sameheadconsts(e::ExportEnv, t::Value, s::Value)::Bool
    th, sh = apphead(e, t), apphead(e, s)
    if !(isconst(e, th) && isconst(e, sh))
        return false
    end
    if !(constname(e, th) == constname(e, sh))
        return false
    end
    if !(deltaheight(e, th) >= 0 && samelevels(e, constlevels(e, th), constlevels(e, sh)))
        return false
    end
    return true
end
function probeargs(e::ExportEnv, t::Value, s::Value)::Bool
    if e.probefuel >= 0 || e.probefuel == PROBE_HIDDEN
        return @argseq(e, t, s)
    end
    key = orderedpair(t, s)
    if !e.projectionretry && fetchflag(e.failures, key) >= 0
        return false
    end
    if cachedunary(e, t, s)
        return true
    end
    return probeargsmiss(e, t, s, key)
end
@inline function probeargsmiss(e::ExportEnv, t::Value, s::Value, key::UInt64)::Bool
    if e.fuel > 1 && probeskipped(e, constname(e, apphead(e, t))) && boundedunfoldcompare(e, t, s)
        return true
    end
    r = probe(e, t, s)
    if r == 0 && !e.nomemo
        storeflag!(e.failures, key, true)
    end
    return r == 1 || (r < 0 && foldcongruent(e, t, s))
end
# A learned penalty changes the order, not whether congruence is attempted.
# Bound unfolding so a skipped probe cannot consume the enclosing check's fuel.
function boundedunfoldcompare(e::ExportEnv, t::Value, s::Value)::Bool
    stack, exprs = length(e.stack), length(e.exprstack)
    return @boundedprobe e min(e.fuel ÷ 2, PROBE_BUDGET) e.fuel begin
        try
            defeqreduced(e, t, s)
        catch err
            truncate!(e.stack, stack)
            truncate!(e.exprstack, exprs)
            if !(err isa ProbeExhausted)
                rethrow()
            end
            false
        end
    end
end

# Only an exhausted argument probe gets a second chance with projection-first.
function probe(e::ExportEnv, t::Value, s::Value)::Int
    r = e.fuel <= 1 ? -1 : probeattemptbounded(e, t, s, PROBE_HIDDEN)
    if r >= 0 || e.fuel <= 1
        return r
    end
    name = constname(e, apphead(e, t))
    penalizeprobes!(e, name, UInt32(128))
    e.projectionretry = true
    try
        r = probeattempt(e, t, s)
        if r < 0
            penalizeprobes!(e, name, UInt32(2048))
        end
        return r
    finally
        e.projectionretry = false
    end
end
function penalizeprobes!(e::ExportEnv, name::Int32, count::UInt32)
    penalties = e.probepenalty
    if name > length(penalties)
        append!(penalties, zeros(UInt32, max(Int(name) - length(penalties), length(penalties), 1 << 10)))
    end
    penalties[name] = max(penalties[name], count)
    return nothing
end
function probeskipped(e::ExportEnv, name::Int32)::Bool
    penalties = e.probepenalty
    if name > length(penalties) || iszero(@inbounds penalties[name])
        return false
    end
    penalties[name] -= UInt32(1)
    return true
end

# Return -1 on exhaustion; both attempts spend fuel from the enclosing check.
# Comparing projections first needs a positive credit, so this attempt does not run hidden.
function probeattempt(e::ExportEnv, t::Value, s::Value)::Int
    if e.fuel <= 1
        return -1
    end
    return probeattemptbounded(e, t, s, e.fuel)
end
function probeattemptbounded(e::ExportEnv, t::Value, s::Value, probecredit::Int)::Int
    outer, depth, credit = e.fuel, e.depth, e.probefuel
    budget = min(outer - 1, PROBE_BUDGET)
    e.fuel, e.probefuel = budget, probecredit
    r = probecompare(e, t, s)
    e.fuel = outer - (budget - e.fuel)
    e.probefuel, e.depth = credit, depth
    return r
end
@noinline function probecompare(e::ExportEnv, t::Value, s::Value)::Int
    stack, exprs = length(e.stack), length(e.exprstack)
    try
        return answer(@argseq(e, t, s))
    catch err
        truncate!(e.stack, stack)
        truncate!(e.exprstack, exprs)
        if !(err isa ProbeExhausted)
            rethrow()
        end
        return -1
    end
end
# Only the first arguments can be skipped; the mask is stored shifted left beside a presence bit.
const IRRELEVANT_LIMIT = 63
# Bit i-1 marks argument i of the application `t` as irrelevant to equality of applications
# of its head constant: a proof, or an argument that the unfolded body never reads.
function irrelevantargs(e::ExportEnv, t::Value)::UInt64
    r = rec(e, t)
    return irrelevantargs(e, Value(r.a), r.count)
end
function irrelevantargs(e::ExportEnv, head::Value, count::Integer)::UInt64
    if !(isconst(e, head))
        return UInt64(0)
    end
    name = constname(e, head)
    key = nodeword(name, Int32(count))
    known = memoget(e.irrelevant, key)
    if !(iszero(known))
        return known >> 1
    end
    return rememberirrelevant!(e, name, Int(count), key)
end
function rememberirrelevant!(e::ExportEnv, name::Int32, count::Int, key::UInt64)::UInt64
    d = get(e.declarations, name, nothing)
    if isnothing(d)
        return UInt64(0)
    end
    mask = computeirrelevant(e, name, d, count)
    memoput!(e.irrelevant, key, mask << 1 | UInt64(1))
    return mask
end
function computeirrelevant(e::ExportEnv, name::Int32, d::Declaration, count::Int)::UInt64
    proofs, reads = proofargs(e, d, count)
    unread = unreadargs(e, name, d, count)
    return (unread & ~comparedargs(proofs, unread, reads)) | proofs
end
# Arguments that must still be compared so that the proofs skipped for their type have equal types: those the
# domain of such a proof reads. A proof that is itself needed passes the requirement on to its own domain.
function comparedargs(proofs::UInt64, unread::UInt64, reads::Vector{UInt64})::UInt64
    need = UInt64(0)
    for i in (length(reads) - 1):-1:0
        bit = UInt64(1) << i
        if iszero(proofs & bit)
            continue
        end
        if (iszero(unread & bit) || !iszero(need & bit))
            (need |= reads[i + 1])
        end
    end
    return need
end
# Arguments bound by the leading lambdas of the body that no later subterm reads.
function unreadargs(e::ExportEnv, name::Int32, d::Declaration, count::Int)::UInt64
    if unreadable(e, name, d)
        return UInt64(0)
    end
    id, bound = leadinglambdas(e, d.body, min(count, IRRELEVANT_LIMIT))
    f = exprfacts(e, id)
    if f.support > 64
        return UInt64(0)
    end
    skip = UInt64(0)
    for i in 0:(bound - 1)
        if iszero((f.mask >> (bound - 1 - i)) & 1)
            (skip |= UInt64(1) << i)
        end
    end
    return skip
end
unreadable(e::ExportEnv, name::Int32, d::Declaration)::Bool =
    d.body == 0 || haskey(e.native, name) || haskey(e.intnative, name)
function leadinglambdas(e::ExportEnv, id::Int32, limit::Int)
    bound = 0
    while (bound < limit && e.nodes[id].tag == Lam)
        id, bound = e.nodes[id].b, bound + 1
    end
    return id, bound
end
# Arguments whose declared domain is a proposition, and for each argument the earlier ones its domain reads.
function proofargs(e::ExportEnv, d::Declaration, count::Int)::Tuple{UInt64, Vector{UInt64}}
    id, skip = d.ty, UInt64(0)
    doms, reads = Int32[], UInt64[]
    for i in 0:(min(count, IRRELEVANT_LIMIT) - 1)
        n = e.nodes[id]
        if !(n.tag == Pi)
            break
        end
        if propdomain(e, n.a, doms)
            (skip |= UInt64(1) << i)
        end
        push!(reads, bitreverse(e.masks[n.a]) >> (64 - i))
        push!(doms, n.a)
        id = n.b
    end
    return skip, reads
end
# Whether the type expression `id` is syntactically a proposition. `doms` holds the enclosing binder domains.
function propdomain(e::ExportEnv, id::Int32, doms::Vector{Int32})::Bool
    mark = length(doms)
    n = e.nodes[id]
    while n.tag == Pi
        push!(doms, n.a)
        id = n.b
        n = e.nodes[id]
    end
    k = 0
    while n.tag == App
        k += 1
        n = e.nodes[n.a]
    end
    r = propresult(e, n, k, doms)
    if !r && n.tag == ConstTerm
        r = wrapperprop(e, id, n, k, doms)
    end
    resize!(doms, mark)
    return r
end
# Whether a definition whose body is a lambda chain returning one of its
# arguments, applied to enough arguments to return it, is thereby a
# proposition; `optParam` and `autoParam` are the common cases.
function wrapperprop(e::ExportEnv, id::Int32, n::Node, k::Int, doms::Vector{Int32})::Bool
    h, m = wrapperargument(e, id, n, k)
    return (h != 0 && propresult(e, e.nodes[h], m, doms))
end
function wrapperbody(e::ExportEnv, d::Declaration)::Tuple{Int32, Int}
    body, lam = d.body, 0
    b = e.nodes[body]
    while b.tag == Lam
        body, lam = b.b, lam + 1
        b = e.nodes[body]
    end
    return (lam > 0 && b.tag == Bound && b.a < lam) ? (Int32(lam - Int(b.a)), lam) : (Int32(0), 0)
end
function argumentnode(e::ExportEnv, id::Int32, k::Int, target::Int32)::Int32
    cur = id
    for _ in (k - target):-1:1
        cur = e.nodes[cur].a
    end
    return e.nodes[cur].b
end
function flattenarg(e::ExportEnv, arg::Int32)::Tuple{Int32, Int}
    a = e.nodes[arg]
    m = 0
    while a.tag == App
        m += 1
        arg = a.a
        a = e.nodes[arg]
    end
    return (arg, m)
end
function wrapperargument(e::ExportEnv, id::Int32, n::Node, k::Int)::Tuple{Int32, Int}
    d = n.tag == ConstTerm ? get(e.declarations, n.a, nothing) : nothing
    if isnothing(d) || d.body == 0
        return (Int32(0), 0)
    end
    target, lam = wrapperbody(e, d)
    if !(target != 0 && k >= lam)
        return (Int32(0), 0)
    end
    arg, m = flattenarg(e, argumentnode(e, id, k, target))
    return (arg, m + k - lam)
end
# Whether applying the head `n` to `k` arguments yields a sort that is zero.
function propresult(e::ExportEnv, n::Node, k::Int, doms::Vector{Int32})::Bool
    ty = Int32(0)
    if n.tag == ConstTerm
        d = get(e.declarations, n.a, nothing)
        if !(isnothing(d))
            (ty = d.ty)
        end
    elseif n.tag == Bound && n.a < length(doms)
        ty = doms[length(doms) - n.a]
    end
    for _ in 1:k
        if ty == 0
            return false
        end
        m = e.nodes[ty]
        ty = m.tag == Pi ? m.b : Int32(0)
    end
    return ty != 0 && e.nodes[ty].tag == SortTerm && zerolevel(e, e.nodes[ty].a)
end
function zerolevel(e::ExportEnv, id::Int32)::Bool
    n = e.universes.nodes[id]
    return n.tag == LZero ||
        (n.tag == LMax && zerolevel(e, n.a) && zerolevel(e, n.b)) ||
        (n.tag == LIMax && zerolevel(e, n.b))
end

function natpred(e::ExportEnv, v::Value, r::Rec)::Value
    if r.kind in (KNAT, KBIGNAT)
        n = natval(e, v)
        return iszero(n) ? NONE : mknat(e, n - 1)
    end
    if !(r.kind == KAPP && r.count == 1)
        return NONE
    end
    head = rec(e, Value(r.a))
    return (head.kind == KCONST && head.a == e.nat[3]) ? argument(e, v, 1) : NONE
end
function iszeronat(e::ExportEnv, v::Value, r::Rec)
    return r.kind in (KNAT, KBIGNAT) ? iszero(natval(e, v)) : (r.kind == KCONST && r.a == e.nat[2] && e.nat[2] != 0)
end
function offset(e::ExportEnv, t::Value, s::Value)::Int
    if first(e.nat) == 0
        return -1
    end
    rt = rec(e, t)
    if iszeronat(e, t, rt) && iszeronat(e, s, rec(e, s))
        return 1
    end
    a = natpred(e, t, rt)
    if isnone(a)
        return -1
    end
    b = natpred(e, s, rec(e, s))
    return isnone(b) ? -1 : answer(@defeq(e, a, b))
end
# Outcomes of `lazydelta`: settled either way, or stuck at a pair without
# delta steps.
const SETTLED_DIFFERENT = Int8(0)
const SETTLED_EQUAL = Int8(1)
const STUCK = Int8(2)
# Internal step result: no verdict yet, keep unfolding.
const UNFOLDED = Int8(3)
settled(r::Int, t::Value, s::Value)::Tuple{Int8, Value, Value} = (r == 1 ? SETTLED_EQUAL : SETTLED_DIFFERENT, t, s)
# Abbreviations are cheap to unfold and need not be remembered.
function pastform(v::Value, h::Int, previous::Value)
    return h == typemax(Int) ? previous : v
end
function lazydelta(e::ExportEnv, t::Value, s::Value)
    return lazydeltain(e, t, s, (t, s))
end
function lazydeltain(e::ExportEnv, t::Value, s::Value, roots::Tuple{Value, Value})::Tuple{Int8, Value, Value}
    pt, ps = NONE, NONE
    return while true
        r = @deltaarithmetic(e, t, s)
        if r >= 0
            return settled(r, t, s)
        end
        code, t, s, pt, ps = deltastep(e, t, s, pt, ps, roots)
        if code != UNFOLDED
            return code, t, s
        end
        q = quick(e, t, s)
        if q >= 0
            return settled(q, t, s)
        end
    end
end
function deltastep(e::ExportEnv, t::Value, s::Value, pt::Value, ps::Value, roots::Tuple{Value, Value})
    ht, hs = deltaheight(e, t), deltaheight(e, s)
    if @metpast(e, t, s, pt, ps)
        return SETTLED_EQUAL, t, s, pt, ps
    end
    if ht < 0 && hs < 0
        return STUCK, t, s, pt, ps
    end
    if ht < 0 && isnone(pt) && !naturalvalue(e, t)
        return UNFOLDED, t, whnf(e, s), pt, ps
    end
    if hs < 0 && isnone(ps) && !naturalvalue(e, s)
        return UNFOLDED, whnf(e, t), s, pt, ps
    end
    return deltaadvance(e, t, s, pt, ps, ht, hs, roots)
end
function deltaadvance(
        e::ExportEnv,
        t::Value,
        s::Value,
        pt::Value,
        ps::Value,
        ht::Int,
        hs::Int,
        roots::Tuple{Value, Value},
    )
    if ht > hs
        pt, t = pastform(t, ht, pt), unfoldcore(e, t)
        return UNFOLDED, t, s, pt, ps
    elseif hs > ht
        ps, s = pastform(s, hs, ps), unfoldcore(e, s)
        return UNFOLDED, t, s, pt, ps
    end
    code, t, s = unfoldpair(e, t, s, roots)
    return code == STUCK ? UNFOLDED : code, t, s, pt, ps
end

# A reduction may reach the other side's original form after that side has
# already unfolded. Check for this before forcing its next reduction.
function unfoldpair(e::ExportEnv, t::Value, s::Value, roots::Tuple{Value, Value})::Tuple{Int8, Value, Value}
    if sameheadprobe(e, t, s)
        return SETTLED_EQUAL, t, s
    end
    t = unfoldcore(e, t)
    if (t == roots[2] || sameheadprobe(e, t, roots[2]))
        return SETTLED_EQUAL, t, s
    end
    s = unfoldcore(e, s)
    code = (s == roots[1] || sameheadprobe(e, s, roots[1])) ? SETTLED_EQUAL : STUCK
    return code, t, s
end
# A numeral or a Nat constructor application.
function naturalvalue(e::ExportEnv, v::Value)::Bool
    if isnat(e, v)
        return true
    end
    h = headval(e, v)
    return isconst(e, h) && (constname(e, h) == e.nat[2] || constname(e, h) == e.nat[3])
end
# Whether a side can take part in the natural arithmetic shortcuts: a numeral,
# zero, a successor, or an application of a native binary operator or power.
@inline function natish(e::ExportEnv, r::Rec)::Bool
    k = r.kind
    if k == KNAT || k == KBIGNAT
        return true
    end
    if k == KCONST
        return r.a == e.nat[2]
    end
    if !(k == KAPP)
        return false
    end
    h = rec(e, Value(r.a))
    if !(h.kind == KCONST)
        return false
    end
    return h.a == e.nat[3] || (r.count == 2 && haskey(e.native, h.a))
end
function closednat(e::ExportEnv, t::Value, s::Value)::Int
    if !(natish(e, rec(e, t)) || natish(e, rec(e, s)))
        return -1
    end
    if (isopen(e, t) || isopen(e, s))
        return -1
    end
    if (iszeronat(e, t, rec(e, t)) && positivepower(e, s)) || (iszeronat(e, s, rec(e, s)) && positivepower(e, t))
        return 0
    end
    tv = reducenat(e, t)
    if !(isnone(tv))
        return answer(defeqquickcore(e, tv, s))
    end
    sv = reducenat(e, s)
    return isnone(sv) ? -1 : answer(defeqquickcore(e, t, sv))
end

function eta(e::ExportEnv, t::Value, s::Value)::Bool
    if !(islambda(e, t))
        return false
    end
    if islambda(e, s)
        return false
    end
    p = whnf(e, valuetype(e, s))
    if !(ispi(e, p))
        return false
    end
    return etabody(e, t, s, p)
end
function etabody(e::ExportEnv, t::Value, s::Value, p::Value)::Bool
    td, pd = @binderdom(e, t), @binderdom(e, p)
    if !(td == pd || @defeq(e, td, pd))
        return false
    end
    depth = e.depth
    x = openbinder!(e, pd)
    r = @defeq(e, enter(e, t, x), applyval(e, s, x))
    e.depth = depth
    return r
end
function structlike(st::Union{Nothing, StructInfo})
    return !isnothing(st) && st.eta
end
function etastruct(e::ExportEnv, t::Value, s::Value)::Bool
    if !(isapp(e, s))
        return false
    end
    head = apphead(e, s)
    if !(isconst(e, head))
        return false
    end
    info = get(e.constructors, constname(e, head), nothing)
    if isnothing(info)
        return false
    end
    family, np, nf = info
    if !(structlike(get(e.structures, family, nothing)) && nargs(e, s) == np + nf)
        return false
    end
    return etastructfields(e, t, s, family, np, nf)
end
function etastructfields(e::ExportEnv, t::Value, s::Value, family, np, nf)::Bool
    if !(@defeq(e, valuetype(e, t), valuetype(e, s)))
        return false
    end
    for i in 1:nf
        if !(@defeq(e, mkproj(e, family, Int32(i - 1), t), argument(e, s, np + i)))
            return false
        end
    end
    return true
end
function stringexpand(e::ExportEnv, t::Value, s::Value)::Int
    if isstring(e, t) && !isstring(e, s)
        return answer(defeqquickcore(e, expandstring(e, literal(e, t)), s))
    end
    if isstring(e, s) && !isstring(e, t)
        return answer(defeqquickcore(e, t, expandstring(e, literal(e, s))))
    end
    return -1
end
# The result type node of a declaration after `count` leading binders, or zero
# when the declaration has fewer.
function resultnode(e::ExportEnv, ty::Int32, count::Integer)::Int32
    id = ty
    for _ in 1:count
        n = e.nodes[id]
        if !(n.tag == Pi)
            return 0
        end
        id = n.b
    end
    return id
end
# Whether result type node `id` cannot reduce to a fieldless structure type:
# its head is a sort, a function type, or an inductive family or axiom that
# does not unfold.
function nonunitresult(e::ExportEnv, id::Int32)::Bool
    n = e.nodes[id]
    if n.tag == Pi || n.tag == SortTerm
        return true
    end
    while n.tag == App
        n = e.nodes[n.a]
    end
    if !(n.tag == ConstTerm)
        return false
    end
    name = n.a
    st = get(e.structures, name, nothing)
    if !isnothing(st) && structlike(st) && st.nfields == 0
        return false
    end
    d = get(e.declarations, name, nothing)
    return !isnothing(d) && (haskey(e.families, name) || d.body == 0)
end
# Whether `t`, an application of a constant, can have a type whose head is a
# structure without fields, judged from the head's declared result type.
# Renovated exports also count function types and structures with fields.
function couldbeunitlike(e::ExportEnv, rt::Rec)::Bool
    if e.renovation || rt.kind != KAPP
        return true
    end
    hr = rec(e, Value(rt.a))
    d = hr.kind == KCONST ? get(e.declarations, hr.a, nothing) : nothing
    if isnothing(d)
        return true
    end
    id = resultnode(e, d.ty, rt.count)
    return iszero(id) || !nonunitresult(e, id)
end
# Values of a structure type without fields are all equal.
function unitlike(e::ExportEnv, t::Value, s::Value)::Bool
    if !couldbeunitlike(e, rec(e, t))
        return false
    end
    tt = whnf(e, valuetype(e, t))
    if e.renovation
        return unitliketype(e, tt) && @defeq(e, tt, valuetype(e, s))
    end
    head = headval(e, tt)
    if !(isconst(e, head))
        return false
    end
    st = get(e.structures, constname(e, head), nothing)
    if !(structlike(st) && st.nfields == 0)
        return false
    end
    return @defeq(e, tt, valuetype(e, s))
end

# Unit-like Pi codomains and dependent fields are tested under fresh locals.
function unitliketype(e, ty)::Bool
    tick!(e)
    ty = whnf(e, ty)
    while ispi(e, ty)
        ty = whnf(e, enter(e, ty, mkvar(e, 0, binderdom(e, ty))))
    end
    return unitlikefields(e, ty)
end

function unitlikefields(e, ty)::Bool
    h = headval(e, ty)
    if !(isconst(e, h))
        return false
    end
    st = get(e.structures, constname(e, h), nothing)
    if isnothing(st)
        return false
    end
    if !(st.eta && nargs(e, ty) == st.nparams)
        return false
    end
    ctor = consttype(e, mkconst(e, st.ctor, constlevels(e, h)))
    cur = entercontainerparams(e, ctor, arguments(e, ty))
    return unitliketelescope(e, cur, st.nfields)
end

function unitliketelescope(e, cur, count)::Bool
    for _ in 1:count
        dom = binderdom(e, cur)
        if !(isprop(e, dom) || unitliketype(e, dom))
            return false
        end
        cur = enter(e, cur, mkvar(e, 0, dom))
    end
    return true
end

# Compare partially applied constructors and recursors pointwise up to saturation.
function etaarity(e, v)
    h = headval(e, v)
    if !(isconst(e, h))
        return 0
    end
    id = constname(e, h)
    c = get(e.constructors, id, nothing)
    if !isnothing(c)
        family, np, nf = c
        if !(structlike(get(e.structures, family, nothing)))
            return 0
        end
        return np + nf - nargs(e, v)
    end
    return recursorarity(e, id, v)
end

function recursorarity(e, id, v)
    r = get(e.recursors, id, nothing)
    if isnothing(r)
        return 0
    end
    if !(length(r.rules) == 1)
        return 0
    end
    family = e.constructors[first(keys(r.rules))][1]
    if !(r.k || structlike(get(e.structures, family, nothing)))
        return 0
    end
    return r.nparams + r.nmotives + r.nminors + r.nindices + 1 - nargs(e, v)
end

function partialeta(e, t, s)::Bool
    if !(max(etaarity(e, t), etaarity(e, s)) > 0)
        return false
    end
    a, b = whnf(e, valuetype(e, t)), whnf(e, valuetype(e, s))
    if !(ispi(e, a) && ispi(e, b))
        return false
    end
    dom = binderdom(e, a)
    if !(@defeq(e, dom, binderdom(e, b)))
        return false
    end
    depth = e.depth
    x = openbinder!(e, dom)
    result = @defeq(e, applyval(e, t, x), applyval(e, s, x))
    e.depth = depth
    return result
end

# A positive base raised to any natural exponent cannot be zero.
function positivepower(e, v)
    if !(isapp(e, v) && nargs(e, v) == 2)
        return false
    end
    h = apphead(e, v)
    if !(isconst(e, h) && get(e.native, constname(e, h), :none) == :pow)
        return false
    end
    base = numberhead(e, argument(e, v, 1))
    return !isnothing(base) && base > 0
end
