# Definitional equality. Interned values make most comparisons a handle
# test; settled pairs are remembered in a verdict table.

# Steps a same-head argument probe may take before both sides unfold.
const PROBE_BUDGET = 16384
# Nodes a structural comparison may visit before it gives up.
const SAME_FUEL = 512

orderedpair(a::Value, b::Value)::Key = ordinal(a) < ordinal(b) ? PairKey(a, b) : PairKey(b, a)

@noinline function defeqdistinct(e::ExportEnv, t::Value, s::Value)::Bool
    key = orderedpair(t, s)
    h = keyhash(key)
    known = getflag(e, Val(:verdicts), key, h)
    if known >= 0
        return known == 1
    end
    tick!(e)
    e.samefuel = SAME_FUEL
    r = sameconversion(e, t, s) || defeqcore(e, t, s)
    keep = r || !islambda(e, t) && !islambda(e, s)
    if keep && !e.nomemo
        putflag!(e, Val(:verdicts), key, h, r)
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

# Conversion can reuse positive verdicts for nested application arguments;
# structural-only callers continue to use `same`.
function sameconversion(e::ExportEnv, a::Value, b::Value)::Bool
    if e.samefuel <= 0
        return false
    end
    ra, rb = rec(e, a), rec(e, b)
    if ra.kind != KAPP || rb.kind != KAPP
        return same(e, a, b)
    end
    e.samefuel -= 1
    return @samespine(e, ra, rb, true)
end
function sameconversionarg(e::ExportEnv, a::Value, b::Value)::Bool
    if !(isapp(e, a) && isapp(e, b))
        return same(e, a, b)
    end
    if e.samefuel <= 0
        return false
    end
    key = orderedpair(a, b)
    if getflag(e, Val(:verdicts), key, keyhash(key)) == 1
        e.samefuel -= 1
        return true
    end
    return sameconversion(e, a, b)
end

# Bounded structural equality. False means unknown.
function same(e::ExportEnv, a::Value, b::Value)::Bool
    if a == b
        return true
    end
    if e.samefuel <= 0
        return false
    end
    e.samefuel -= 1
    ra, rb = rec(e, a), rec(e, b)
    k = ra.kind
    if !(k == rb.kind)
        return samenat(e, a, b)
    end
    return samekind(e, a, b, ra, rb, k)
end
function samekind(e::ExportEnv, a::Value, b::Value, ra::Rec, rb::Rec, k)::Bool
    if k == KAPP
        return @samespine(e, ra, rb, false)
    end
    if k == KCONST
        return sameconst(e, ra, rb)
    end
    if k == KSORT
        return samelevel(e, ra.a, rb.a)
    end
    if k in (KNAT, KBIGNAT)
        return samenat(e, a, b)
    end
    return samelit(e, a, b, ra, rb, k)
end
function samelit(e::ExportEnv, a::Value, b::Value, ra::Rec, rb::Rec, k)::Bool
    if k == KSTR
        return sameliteral(e, a, b)
    end
    if k == KPROJ
        return ra.a == rb.a && ra.b == rb.b && same(e, Value(ra.c), Value(rb.c))
    end
    if k == KBINDER
        return @samebinder(e, ra, rb)
    end
    if k == KDELAYED
        return ra.a == rb.a && ra.d == rb.d && sameenv(e, Env(ra.c), Env(rb.c))
    end
    return false
end
function sameenv(e::ExportEnv, a::Env, b::Env)::Bool
    while a != b
        if !(!isempty(a) && !isempty(b))
            return false
        end
        ra, rb = envrec(e, a), envrec(e, b)
        if !(ra.head == rb.head || same(e, ra.head, rb.head))
            return false
        end
        a, b = ra.tail, rb.tail
    end
    return true
end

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

function defeqcore(e::ExportEnv, t::Value, s::Value)::Bool
    q = quick(e, t, s)
    if q >= 0
        return q == 1
    end
    if cachedwhnfequal(e, t, s) || (e.projectionretry && e.probefuel > 1 && projectionfirst(e, t, s))
        return true
    end
    if sameheadprobe(e, t, s)
        return true
    end
    if !typeformer(e, t)
        p = proofirrelevant(e, t, s)
        if p >= 0
            return p == 1
        end
    end
    return defeqreduced(e, t, s)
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
    if rt.kind == KCONST && rs.kind == KCONST
        if sameconst(e, rt, rs)
            return true
        end
    elseif rt.kind == KPROJ && rs.kind == KPROJ
        if rt.a == rs.a && rt.b == rs.b && @defeq(e, Value(rt.c), Value(rs.c))
            return true
        end
    end
    if (@defeqapp(e, t, s) || eta(e, t, s) || eta(e, s, t) || etastruct(e, t, s) || etastruct(e, s, t))
        return true
    end
    r = stringexpand(e, t, s)
    if r >= 0
        return r == 1
    end
    return unitlike(e, t, s)
end
# Answers of the partial tests below: -1 for unknown, else 0 or 1.
answer(r::Bool)::Int = Int(r)
function quick(e::ExportEnv, t::Value, s::Value)::Int
    if t == s
        return 1
    end
    if isdelayed(e, t)
        return quick(e, @force(e, t), s)
    end
    if isdelayed(e, s)
        return quick(e, t, @force(e, s))
    end
    return quickrec(e, t, s)
end
function quickrec(e::ExportEnv, t::Value, s::Value)::Int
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

# A syntactic alpha match can avoid entering the bodies once their domains
# have been checked. Failure is only inconclusive: the ordinary comparison
# still handles definitionally equal, but differently shaped, bodies.
function alignedbinderbodies(e::ExportEnv, a::Rec, b::Rec)::Bool
    if (e.tables === e.scratch || e.nomemo)
        return false
    end
    if !(alphaactive(e))
        return false
    end
    if !(a.typed == b.typed && a.d == b.d)
        return false
    end
    if !alignedsupport(e, a, b)
        return false
    end
    return alignedshapes(e, a, b)
end
function alignedsupport(e::ExportEnv, a::Rec, b::Rec)::Bool
    if a.a == b.a
        return true
    end
    return max(nodesupport(@inbounds e.nodes[a.a]), nodesupport(@inbounds e.nodes[b.a])) > 16
end
function alignedshapes(e::ExportEnv, a::Rec, b::Rec)::Bool
    p, q = alphashapes(e, a.a, b.a)
    if isnothing(p)
        return false
    end
    if isnothing(q)
        return false
    end
    if !(p.shape == q.shape && length(p.slots) == length(q.slots))
        return false
    end
    return alignedcaptures(e, Env(a.c), Env(b.c), p, q)
end

# Slot zero is the binder being compared, not a captured value.
function alignedcaptures(e::ExportEnv, ea::Env, eb::Env, p::AlphaShape, q::AlphaShape)::Bool
    na, nb = envsize(e, ea), envsize(e, eb)
    work = 0
    for (i, j) in zip(p.slots, q.slots)
        work += Int(i) + Int(j)
        if !(work <= 16384)
            return false
        end
        if !alignedslot(e, ea, eb, na, nb, i, j)
            return false
        end
    end
    return true
end
function alignedslot(e::ExportEnv, ea::Env, eb::Env, na, nb, i, j)::Bool
    if iszero(i) || iszero(j)
        return i == j
    end
    if !(inenv(i - 1, na) && inenv(j - 1, nb))
        return false
    end
    x, y = envget(e, ea, i - 1), envget(e, eb, j - 1)
    return x == y || same(e, x, y)
end

function defeqbinders(e::ExportEnv, t::Value, s::Value)::Bool
    while bothbinders(e, t, s)
        rt, rs = rec(e, t), rec(e, s)
        td, sd = @force(e, Value(rt.b)), @force(e, Value(rs.b))
        if !(td == sd || @defeq(e, td, sd))
            return false
        end
        if samebinderbodies(e, rt, rs)
            return true
        end
        x = binderfresh(e, rt, rs, sd)
        e.depth += 1
        t, s = enter(e, t, x), enter(e, s, x)
    end
    return @defeq(e, t, s)
end
bothbinders(e::ExportEnv, t::Value, s::Value)::Bool = isbinder(e, t) && isbinder(e, s) && rec(e, t).pi == rec(e, s).pi
function samebinderbodies(e::ExportEnv, rt::Rec, rs::Rec)::Bool
    if rt.a == rs.a && rt.typed == rs.typed && rt.d == rs.d && rt.c == rs.c
        return true
    end
    return alignedbinderbodies(e, rt, rs)
end
function binderfresh(e::ExportEnv, rt::Rec, rs::Rec, sd::Value)::Value
    reads = readszero(e.nodes[rt.a]) || readszero(e.nodes[rs.a])
    return reads ? binderlocal(e, sd) : UNUSED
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
    h = scopehash(key)
    if !iszero(memoget(e.typeformers, key, h))
        return true
    end
    if !declaresnonproof(e, d, count)
        return false
    end
    if memoput!(e.typeformers, key, h, UInt64(1))
        growfield!(e, Val(:typeformers))
    end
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
    credit, alpha, itehead = e.probefuel, e.alpha, e.itehead
    stack, exprs = length(e.stack), length(e.exprstack)
    return @boundedprobe e min(e.fuel - 1, 512) min(credit - 1, 8) begin
        e.alpha = projectionalpha(alpha, credit)
        e.itehead = e.alpha ? e.ite[1] : Int32(0)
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
            e.alpha, e.itehead = alpha, itehead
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
    key = orderedpair(t, s)
    h = keyhash(key)
    # A previous inconclusive argument probe must not block the projection retry.
    if !e.projectionretry && getflag(e, Val(:failures), key, h) >= 0
        return false
    end
    if e.probefuel >= 0
        return @argseq(e, t, s)
    elseif cachedunary(e, t, s)
        return true
    end
    if e.fuel > 1 && probeskipped(e, constname(e, apphead(e, t))) && boundedunfoldcompare(e, t, s)
        return true
    end
    r = probe(e, t, s)
    if r == 0 && !e.nomemo
        putflag!(e, Val(:failures), key, h, true)
    end
    return r == 1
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
    r = probeattempt(e, t, s)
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
function probeattempt(e::ExportEnv, t::Value, s::Value)::Int
    if e.fuel <= 1
        return -1
    end
    return probeattemptbounded(e, t, s)
end
function probeattemptbounded(e::ExportEnv, t::Value, s::Value)::Int
    stack, exprs = length(e.stack), length(e.exprstack)
    return @boundedprobe e min(e.fuel - 1, PROBE_BUDGET) e.fuel begin
        try
            answer(@argseq(e, t, s))
        catch err
            truncate!(e.stack, stack)
            truncate!(e.exprstack, exprs)
            if !(err isa ProbeExhausted)
                rethrow()
            end
            -1
        end
    end
end
# Only the first arguments can be skipped; the mask is stored shifted left beside a presence bit.
const IRRELEVANT_LIMIT = 63
# Bit i-1 marks argument i of the application `t` as irrelevant to equality of applications
# of its head constant: a proof, or an argument that the unfolded body never reads.
function irrelevantargs(e::ExportEnv, t::Value)::UInt64
    head = apphead(e, t)
    if !(isconst(e, head))
        return UInt64(0)
    end
    name, count = constname(e, head), nargs(e, t)
    key = nodeword(name, Int32(count))
    h = scopehash(key)
    known = memoget(e.irrelevant, key, h)
    if !(iszero(known))
        return known >> 1
    end
    return rememberirrelevant!(e, name, count, key, h)
end
function rememberirrelevant!(e::ExportEnv, name::Int32, count::Int, key::UInt64, h::UInt64)::UInt64
    d = get(e.declarations, name, nothing)
    if isnothing(d)
        return UInt64(0)
    end
    mask = computeirrelevant(e, name, d, count)
    if memoput!(e.irrelevant, key, h, mask << 1 | UInt64(1))
        growfield!(e, Val(:irrelevant))
    end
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
    resize!(doms, mark)
    return r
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
    if !(r.kind == KAPP && r.c == 1)
        return NONE
    end
    head = rec(e, Value(r.a))
    return (head.kind == KCONST && head.a == e.nat[3]) ? (@inbounds e.store.args[r.b + 1]) : NONE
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
    while true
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
    return
end
function deltastep(e::ExportEnv, t::Value, s::Value, pt::Value, ps::Value, roots::Tuple{Value, Value})
    ht, hs = deltaheight(e, t), deltaheight(e, s)
    if @metpast(e, t, s, pt, ps)
        return SETTLED_EQUAL, t, s, pt, ps
    end
    if ht < 0 && hs < 0
        return STUCK, t, s, pt, ps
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
function closednat(e::ExportEnv, t::Value, s::Value)::Int
    if (isopen(e, t) || isopen(e, s))
        return -1
    end
    tv = reducenat(e, t)
    if !(isnone(tv))
        return answer(defeqcore(e, tv, s))
    end
    sv = reducenat(e, s)
    return isnone(sv) ? -1 : answer(defeqcore(e, t, sv))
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
    td = @force(e, binderdom(e, t))
    pd = binderdom(e, p)
    if !(td == pd || @defeq(e, td, pd))
        return false
    end
    depth = e.depth
    x = binderlocal(e, pd)
    e.depth += 1
    r = @defeq(e, enter(e, t, x), applyval(e, s, x))
    e.depth = depth
    return r
end
function structlike(st::Union{Nothing, StructInfo})
    return !isnothing(st) && !st.indexed && !st.recursive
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
        return answer(defeqcore(e, expandstring(e, literal(e, t)), s))
    end
    if isstring(e, s) && !isstring(e, t)
        return answer(defeqcore(e, t, expandstring(e, literal(e, s))))
    end
    return -1
end
# Values of a structure type without fields are all equal.
function unitlike(e::ExportEnv, t::Value, s::Value)::Bool
    tt = whnf(e, valuetype(e, t))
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
function compareval(e::ExportEnv, a::Value, b::Value, _ = 0)
    return @defeq(e, a, b)
end
