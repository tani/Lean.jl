# Weak head reduction. `whnfcore` performs iota, projection and quotient
# steps; `whnf` adds delta unfolding and closed Nat arithmetic. Results are
# memoized in the value store's memo columns.

# Raised when a bounded probe runs out of steps; the probe answers false.
struct ProbeExhausted <: Exception end

# Run a probe with its own budget while charging consumed steps to its caller.
macro boundedprobe(env, budget, credit, body)
    return quote
        local probeenv = $(esc(env))
        local outer, depth, savedcredit = probeenv.fuel, probeenv.depth, probeenv.probefuel
        local probebudget = $(esc(budget))
        local probecredit = $(esc(credit))
        local marks = selectormarks(probeenv.selector)
        probeenv.fuel, probeenv.probefuel = probebudget, probecredit
        try
            $(esc(body))
        finally
            truncate!(probeenv.selector, marks)
            probeenv.fuel = outer - (probebudget - probeenv.fuel)
            probeenv.probefuel, probeenv.depth = savedcredit, depth
        end
    end
end

function tick!(e::ExportEnv)
    e.fuel -= 1
    if !(e.fuel > 0)
        if e.probefuel == PROBE_HIDDEN
            throw(ProbeExhausted())
        end
        outoffuel(e)
    end
    return nothing
end
function outoffuel(e::ExportEnv)
    if e.probefuel >= 0
        throw(ProbeExhausted())
    end
    if !e.expensive
        return enterexpensive!(e)
    end
    return decline("conversion step limit")
end

# The reduct of an application headed by a recursor or a projection, or NONE.
@cycleinline function appcore(e::ExportEnv, v::Value)::Value
    known = getcore(e, v)
    if !(isnone(known))
        return known
    end
    head = Value(rec(e, v).a)
    hr = rec(e, head)
    step = NONE
    if hr.kind == KCONST
        code = ordinal(getcore(e, head))
        step = (code == 0 || code == 1) ? reducerec(e, head, hr.a, v) : NONE
    elseif hr.kind == KPROJ
        f = projcore(e, head)
        step = f == head ? NONE : applyspine(e, f, v)
    end
    result = isnone(step) ? v : whnfcore(e, step)
    return e.nomemo ? result : setcore!(e, v, result)
end
function whnfcore(e::ExportEnv, v::Value)::Value
    k = kind(e, v)
    if k == KAPP
        return @appcore(e, v)
    end
    if k == KPROJ
        return projcore(e, v)
    end
    return v
end
function projcore(e::ExportEnv, v::Value)::Value
    known = getcore(e, v)
    if !(isnone(known))
        return known
    end
    field = reduceproj(e, projname(e, v), projindex(e, v), projsource(e, v))
    result = isnone(field) ? v : whnfcore(e, field)
    if !(e.nomemo)
        setcore!(e, v, result)
    end
    return result
end
function reduceproj(e::ExportEnv, name::Int32, index::Int32, source::Value)::Value
    s = whnf(e, source)
    if isstring(e, s)
        if e.renovation && index == 0 && name == first(e.stringops)
            return bytearrayvalue(e, codeunits(literal(e, s)))
        end
        s = whnf(e, expandstring(e, literal(e, s)))
    end
    return ctorfield(e, name, index, s)
end

@inline function reducerec(e::ExportEnv, c::Value, name::Int32, v::Value)::Value
    if name == e.quotlift || name == e.quotind
        return reducequot(e, v, name == e.quotlift ? 6 : 5)
    end
    r = get(e.recursors, name, nothing)
    return isnothing(r) ? NONE : iota(e, c, v, r)
end
# Quot.lift f h (Quot.mk r a) and Quot.ind h (Quot.mk r a) apply their
# fourth argument to `a`.
function reducequot(e::ExportEnv, v::Value, position::Int)::Value
    n = nargs(e, v)
    if !(n >= position)
        return NONE
    end
    mk = whnf(e, argument(e, v, position))
    if !(isapp(e, mk))
        return NONE
    end
    head = apphead(e, mk)
    if !(isconst(e, head) && constname(e, head) == e.quotmk && nargs(e, mk) == 3)
        return NONE
    end
    f = applyval(e, argument(e, v, 4), argument(e, mk, 3))
    return n == position ? f : apply(e, f, after(arguments(e, v), position))
end
# The major premise of a recursor application, prepared for matching a rule.
function iotamajor(e::ExportEnv, r::RecInfo, m::Value)::Value
    if r.k && !isempty(r.rules)
        m = ctorwhenk(e, r, m)
    end
    return majorview(e, r, whnfmajor(e, r, m))
end
function iota(e::ExportEnv, c::Value, v::Value, r::RecInfo)::Value
    prefix = r.nparams + r.nmotives + r.nminors
    major = prefix + r.nindices + 1
    if !(nargs(e, v) >= major)
        return NONE
    end
    m = iotamajor(e, r, argument(e, v, major))
    rule = matchingrule(e, r, m)
    if isnothing(rule)
        return NONE
    end
    rhs = rulevalue(e, c, rule)
    if isnone(rhs)
        return NONE
    end
    return applyrule(e, rhs, v, prefix, major, m, rule.nfields)
end
# The computation rule for the saturated constructor application `m`, if it is one.
function matchingrule(e::ExportEnv, r::RecInfo, m::Value)::Union{Nothing, ComputationRule}
    ctor = headval(e, m)
    rule = isconst(e, ctor) ? get(r.rules, constname(e, ctor), nothing) : nothing
    if isnothing(rule) || nargs(e, m) != rule.ctorparams + rule.nfields
        return nothing
    end
    return rule
end
function applyrule(e::ExportEnv, rhs::Value, v::Value, prefix::Int, major::Int, m::Value, nfields::Int)::Value
    base = length(e.stack)
    args, fields = arguments(e, v), arguments(e, m)
    for xs in (firsts(args, prefix), after(fields, length(fields) - nfields), after(args, major)), x in xs
        push!(e.stack, x)
    end
    result = apply(e, rhs, above(e.stack, base))
    truncate!(e.stack, base)
    return result
end
function rulevalue(e::ExportEnv, c::Value, rule::ComputationRule)::Value
    d, levels = e.declarations[constname(e, c)], constlevels(e, c)
    ps, us = declparams(e, d), levellist(e, levels)
    if !(length(ps) == length(us))
        return NONE
    end
    return evaluate(e, rule.rhs, scope(e, d.paramsid, levels))
end
# The major premise in weak head normal form. A structure's major premise may have none, but its eta
# expansion lets the rule fire without reducing it, so a bounded reduction that runs out is replaced by
# the expansion, which is definitionally equal.
function whnfmajor(e::ExportEnv, r::RecInfo, m::Value)::Value
    if (e.probefuel >= 0 || length(r.rules) != 1)
        return whnf(e, m)
    end
    ctor = first(keys(r.rules))
    if !(structlike(get(e.structures, e.constructors[ctor][1], nothing)))
        return whnf(e, m)
    end
    w = boundedwhnf(e, m)
    if !(isnone(w))
        return w
    end
    expanded = structeta(e, ctor, m)
    return expanded == m ? whnf(e, m) : expanded
end
# `whnf` within `limit` steps (at most PROBE_BUDGET by default), or NONE when it runs out of them.
# A nested call keeps the credit of the enclosing probe. An `optional` reduction, one whose result
# the caller does not need, also answers NONE when it hits a resource limit (a declined `Verdict`).
function boundedwhnf(e::ExportEnv, m::Value, limit::Int = PROBE_BUDGET; optional::Bool = false)::Value
    if e.fuel <= 1
        return NONE
    end
    return boundedwhnfwork(e, m, limit, optional)
end
function boundedwhnfwork(e::ExportEnv, m::Value, limit::Int, optional::Bool)::Value
    stack, exprs = length(e.stack), length(e.exprstack)
    return @boundedprobe e min(e.fuel - 1, limit) (e.probefuel >= 0 ? e.probefuel : e.fuel) begin
        try
            whnf(e, m)
        catch err
            if !(err isa ProbeExhausted || optional && err isa Verdict && err.code == 2)
                rethrow()
            end
            truncate!(e.stack, stack)
            truncate!(e.exprstack, exprs)
            NONE
        end
    end
end
# Literals and structure values become constructor applications.
function majorview(e::ExportEnv, r::RecInfo, m::Value)::Value
    if isnat(e, m)
        return natctor(e, m)
    end
    if isstring(e, m)
        return whnf(e, expandstring(e, literal(e, m)))
    end
    if isctor(e, headval(e, m))
        return m
    end
    if !(length(r.rules) == 1)
        return m
    end
    return structeta(e, first(keys(r.rules)), m)
end
function isctor(e::ExportEnv, h::Value)
    return isconst(e, h) && haskey(e.constructors, constname(e, h))
end
function natctor(e::ExportEnv, m::Value)::Value
    _, z, s = e.nat
    n = natval(e, m)
    if iszero(n)
        return mkconst(e, z, Int32(1))
    end
    return applyval(e, mkconst(e, s, Int32(1)), mknat(e, n - 1))
end
# Expand a value of a non-recursive, unindexed single-constructor family into its constructor applied
# to projections. A proof is expanded only when the family eliminates into every sort.
function structeta(e::ExportEnv, ctor::Int32, m::Value)::Value
    family, np, nf = e.constructors[ctor]
    st = get(e.structures, family, nothing)
    if isnothing(st) || !st.eta
        return m
    end
    ty = whnf(e, valuetype(e, m))
    if !(isapp(e, ty) || isconst(e, ty))
        return m
    end
    head = headval(e, ty)
    if !(isconst(e, head) && constname(e, head) == family)
        return m
    end
    if (!e.renovation && isprop(e, ty) && !st.proofeta) || length(arguments(e, ty)) != np
        return m
    end
    return etaexpand(e, ctor, family, nf, ty, head, m)
end
# The constructor applied to the type's parameters and the projections of `m`.
function etaexpand(e::ExportEnv, ctor::Int32, family::Int32, nf::Int32, ty::Value, head::Value, m::Value)::Value
    args = collect(arguments(e, ty))
    for i in 0:(nf - 1)
        push!(args, mkproj(e, family, Int32(i), m))
    end
    return apply(e, mkconst(e, ctor, constlevels(e, head)), args)
end
# With K, a proof of an index-matching instance is the nullary constructor.
function ctorwhenk(e::ExportEnv, r::RecInfo, m::Value)::Value
    ctor = first(keys(r.rules))
    family, np, _ = e.constructors[ctor]
    ty = whnf(e, valuetype(e, m))
    head = headval(e, ty)
    if !(isconst(e, head) && constname(e, head) == family)
        return m
    end
    args = arguments(e, ty)
    candidate = apply(e, mkconst(e, ctor, constlevels(e, head)), firsts(args, Int(np)))
    return @defeq(e, ty, valuetype(e, candidate)) ? candidate : m
end

function whnf(e::ExportEnv, v::Value)::Value
    k = kind(e, v)
    if !(k in (KAPP, KCONST, KPROJ))
        return v
    end
    known = getwhnf(e, v)
    if !(isnone(known))
        return known
    end
    base = length(e.stack)
    return settlehead!(e, base, whnfloop(e, v, Val(false)))
end

# Memoize only aliases of the same result and release this part of the stack.
function settlehead!(e::ExportEnv, base::Int, result::Value)::Value
    if !e.nomemo
        for i in (base + 1):length(e.stack)
            setwhnf!(e, e.stack[i], result)
        end
    end
    truncate!(e.stack, base)
    return result
end
# Spend a step, then answer from the memo: `t` itself when it has no memo slot, NONE when unknown.
function stepmemo(e::ExportEnv, t::Value)::Value
    tick!(e)
    if !(hasmemo(e, t))
        return t
    end
    return getwhnf(e, t)
end
# Core-reduce `t`, leaving it on the stack for the caller to settle.
function whnfcorestacked(e::ExportEnv, t::Value)::Value
    push!(e.stack, t)
    return whnfcore(e, t)
end
# With `stopsucc`, a head `Nat.succ p` is returned as is, so that `reducesucc` can
# walk a chain of successors iteratively instead of recursing through each predecessor.
function whnfloop(e::ExportEnv, t::Value, ::Val{stopsucc})::Value where {stopsucc}
    known = stepmemo(e, t)
    while isnone(known)
        next = e.expensive ? selectcase(e, t) : NONE
        if isnone(next)
            core = whnfcorestacked(e, t)
            if stopsucc && issucc(e, core)
                return core
            end
            next = stepcore(e, core)
            if isnone(next)
                return core
            end
        end
        t = next
        known = stepmemo(e, t)
    end
    return known
end
# The next reduct of a value in core form, or NONE.
function stepcore(e::ExportEnv, core::Value)::Value
    n = reducenat(e, core)
    if !(isnone(n))
        return n
    end
    selected = e.expensive ? selectcase(e, core) : NONE
    return isnone(selected) ? unfold(e, core) : selected
end
# Weak head normal form that stops at a successor application and leaves the
# aliases it visited on `e.stack` for the caller to settle.
function whnfsucc(e::ExportEnv, v::Value)::Value
    if !(kind(e, v) in (KAPP, KCONST, KPROJ))
        return v
    end
    known = getwhnf(e, v)
    if !(isnone(known))
        return known
    end
    return whnfloop(e, v, Val(true))
end
function issucc(e::ExportEnv, v::Value)::Bool
    if !(isapp(e, v))
        return false
    end
    if !(nargs(e, v) == 1)
        return false
    end
    head = apphead(e, v)
    return isconst(e, head) && constname(e, head) == e.nat[3]
end

# The delta height of the head constant, or -1 when it does not unfold.
# Constant core slots store height + 2, with -1 reserved for abbreviations
# and zero for a cache miss. Regular heights fit in a signed 32-bit integer.
function deltaheight(e::ExportEnv, v::Value)::Int
    head = headval(e, v)
    if !(isconst(e, head))
        return -1
    end
    code = ordinal(getcore(e, head))
    if code != 0
        return code == -1 ? typemax(Int) : code == -2 ? -1 : Int(code - Int32(2))
    end
    name = constname(e, head)
    d = get(e.declarations, name, nothing)
    if isnothing(d)
        return -1
    end
    height = (d.body == 0 || length(declparams(e, d)) != length(levellist(e, constlevels(e, head)))) ? -1 : d.height
    if !e.nomemo && (height <= typemax(Int32) || height == typemax(Int))
        setcore!(e, head, Value(heightcode(e, d, name, height)))
    end
    return height
end
# Code stored for a non-unfoldable constant: -2 when its application cannot
# core-reduce (not a recursor, quotient rule or mismatch), else the -1 height.
@inline function heightcode(e::ExportEnv, d::Declaration, name::Int32, height::Int)::Int32
    if height == typemax(Int)
        return Int32(-1)
    elseif height >= 0
        return (height % Int32) + Int32(2)
    end
    core = d.body == 0 && (name == e.quotlift || name == e.quotind || haskey(e.recursors, name))
    return core ? Int32(1) : Int32(-2)
end
function unfold(e::ExportEnv, v::Value)::Value
    if !(isapp(e, v) || isconst(e, v))
        return NONE
    end
    known = getunfolded(e, v)
    if !(isnone(known))
        return known == NOUNFOLD ? NONE : known
    end
    head = headval(e, v)
    if !(isconst(e, head) && deltaheight(e, head) >= 0)
        return remember!(e, v, NOUNFOLD)
    end
    f = delta(e, head)
    return isapp(e, v) ? remember!(e, v, applyspine(e, f, v)) : f
end
function remember!(e::ExportEnv, v::Value, r::Value)::Value
    if !(e.nomemo)
        setunfolded!(e, v, r)
    end
    return r == NOUNFOLD ? NONE : r
end
# The body of a canonical constant is its unfolding without arguments.
function delta(e::ExportEnv, c::Value)::Value
    known = getunfolded(e, c)
    if !(isnone(known) || known == NOUNFOLD)
        return known
    end
    name, levels = constname(e, c), constlevels(e, c)
    d = e.declarations[name]
    return setunfolded!(e, c, evaluate(e, d.body, scope(e, d.paramsid, levels)))
end

# Convert a weak-head numeral to its native representation.
function numberhead(e::ExportEnv, w::Value)::Union{Nothing, UInt64, BigInt}
    if isnat(e, w)
        return natval(e, w)
    end
    if isconst(e, w) && constname(e, w) == e.nat[2]
        return UInt64(0)
    end
    return nothing
end
function natvalue(e::ExportEnv, v::Value)
    return numberhead(e, whnf(e, v))
end

# Flatten successors without creating intermediate numerals. Aliases of each
# predecessor must be discarded before following the next one.
function reducesucc(e::ExportEnv, v::Value)::Value
    base = length(e.stack)
    count = UInt64(1)
    r = whnfsucc(e, argument(e, v, 1))
    while issucc(e, r)
        truncate!(e.stack, base)
        count += 1
        r = whnfsucc(e, argument(e, r, 1))
    end
    x = numberhead(e, settlehead!(e, base, r))
    return isnothing(x) ? NONE : mknat(e, natadd(x, count))
end

function reducenat(e::ExportEnv, v::Value)::Value
    if !(isapp(e, v))
        return NONE
    end
    head = apphead(e, v)
    if !(isconst(e, head))
        return NONE
    end
    n = nargs(e, v)
    name = constname(e, head)
    if n == 1 && name == e.nat[3]
        return reducesucc(e, v)
    end
    op = n == 2 ? get(e.native, name, :none) : :none
    if op === :none
        return NONE
    end
    return nativebinary(e, op, argument(e, v, 1), argument(e, v, 2))
end

# Try the operand more likely to be stuck first. In a recursive expansion
# the older open operand is often shared, while the other is newly built.
function nativebinary(e::ExportEnv, op::Symbol, lhs::Value, rhs::Value)::Value
    swapped = isopen(e, rhs) && (!isopen(e, lhs) || ordinal(rhs) < ordinal(lhs))
    first, second = swapped ? (rhs, lhs) : (lhs, rhs)
    x = natvalue(e, first)
    if isnothing(x)
        return NONE
    end
    y = natvalue(e, second)
    if isnothing(y)
        return NONE
    end
    return swapped ? computeop(e, op, y, x) : computeop(e, op, x, y)
end
