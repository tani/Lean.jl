# A symbolic interpreter for the fuel-recursive Nat definitions. Follow checked
# rules in an isolated store. Only the selected case of a comparison may use
# its hypotheses. An unknown form leaves reduction to the exported definition.
struct UnsupportedRecursion <: Exception end
function requireform(ok)
    return if !ok
        throw(UnsupportedRecursion())
    end
end

const BranchFact = Tuple{Symbol, Value, Value, Bool}
mutable struct FuelAudit
    a::Arithmetic
    op::Symbol
    vars::Vector{Value}
    result::Value
    frame::Value
    projection::Int32
    pair::Value
    expected::NTuple{3, Value}
    facts::Vector{BranchFact}
end
projected(t::FuelAudit) = t.op in (:div, :mod)
small(t::FuelAudit, n) = mknat(t.a.e, UInt64(n))
function operation(t, op, x, y)
    e = t.a.e
    id = get(e.parts, (e.nat[1], String(op)), 0)
    requireform(get(e.native, id, nothing) == op)
    return call(t.a, id, x, y)
end
function successor(t, v)
    e = t.a.e
    return isnat(e, v) ? mknat(e, natadd(natval(e, v), UInt64(1))) : s(t.a, v)
end
function natrecursor(e, head)
    if !isconst(e, head)
        return false
    end
    r = get(e.recursors, constname(e, head), nothing)
    return !isnothing(r) && (r.nparams, r.nmotives, r.nindices, r.nminors) == (0, 1, 0, 2) &&
        haskey(r.rules, e.nat[2]) && haskey(r.rules, e.nat[3])
end
function checkctor(e, v)
    head = headval(e, v)
    requireform(isconst(e, head))
    id = constname(e, head)
    requireform(haskey(e.constructors, id))
    family, params, fields = e.constructors[id]
    requireform(length(arguments(e, v)) == params + fields)
    return id, family, params, fields
end

function inspectmajor(t, v, depth)
    e = t.a.e
    m = expose(t, v, depth + 1)
    if !isnat(e, m)
        return m
    end
    n = natval(e, m)
    return iszero(n) ? t.a.zero : s(t.a, mknat(e, n - UInt64(1)))
end
function auditcase(t, v, depth)
    e = t.a.e
    h = headval(e, v)
    r = e.recursors[constname(e, h)]
    prefix = r.nparams + r.nmotives + r.nminors
    major = prefix + r.nindices + 1
    requireform(length(arguments(e, v)) >= major)
    m = inspectmajor(t, argument(e, v, major), depth)
    ctor, _, params, fields = checkctor(e, m)
    rule = get(r.rules, ctor, nothing)
    if isnothing(rule) || rule.ctorparams != params || rule.nfields != fields
        throw(UnsupportedRecursion())
    end
    rhs = rulevalue(e, h, rule)
    requireform(!isnone(rhs))
    return applyrule(e, rhs, v, prefix, major, m, rule.nfields)
end

function auditprojection(t, v, head, depth)
    e = t.a.e
    src = expose(t, projsource(e, head), depth + 1, true)
    name, idx = projname(e, head), projindex(e, head)
    if projected(t) && natrecursor(e, headval(e, src))
        return apply(e, mkproj(e, name, idx, src), arguments(e, v)), true
    end
    _, family, params, fields = checkctor(e, src)
    requireform((family == name && 0 <= idx < fields))
    return apply(e, argument(e, src, params + idx + 1), arguments(e, v)), false
end
function comparefact(t, op, x, y)
    e = t.a.e
    if isnat(e, x) && isnat(e, y)
        return op == :ble ? natval(e, x) <= natval(e, y) : natval(e, x) == natval(e, y)
    elseif x == y || (op == :ble && x == small(t, 0))
        return true
    elseif op == :ble && x == small(t, 1) && headval(e, y) == t.a.succ
        return true
    end
    for (kind, left, right, answer) in t.facts
        if op == kind && x == left && y == right
            return answer
        end
    end
    throw(UnsupportedRecursion())
end
function auditguard(t, v, op, depth)
    e = t.a.e
    args = arguments(e, v)
    requireform(length(args) == 2)
    x = symbolic(t, args[1], depth + 1, true)
    y = symbolic(t, args[2], depth + 1, true)
    return c(t.a, e.bools[comparefact(t, op, x, y) ? 3 : 2])
end
function auditconstant(t, v, head, depth, projection)
    e = t.a.e
    id = constname(e, head)
    op = get(e.native, id, nothing)
    if op in (:beq, :ble)
        return auditguard(t, v, op, depth), true
    elseif !isnothing(op) || haskey(e.constructors, id)
        return v, true
    elseif haskey(e.recursors, id)
        n = length(arguments(e, v))
        if natrecursor(e, head) && (projected(t) ? (projection && n == 4) : n == 6)
            return v, true
        end
        return auditcase(t, v, depth), false
    end
    next = unfold(e, v)
    requireform(!isnone(next))
    return next, false
end
function expose(t, v, depth, projection = false)::Value
    e = t.a.e
    requireform(depth < 128)
    return while true
        tick!(e)
        h = headval(e, v)
        if isvar(e, v) || isnat(e, v)
            return v
        elseif isproj(e, h)
            v, done = auditprojection(t, v, h, depth)
        else
            requireform(isconst(e, h))
            v, done = auditconstant(t, v, h, depth, projection)
        end
        if done
            return v
        end
    end
end

# Use handle identity for the interned recursor, motive, branches and pair
# constructor. Only the fuel, state and universally abstracted proof may vary.
function readstate(t, v, depth)
    e = t.a.e
    if projected(t)
        return NONE, v, NONE
    end
    pair = expose(t, v, depth + 1)
    _, _, params, fields = checkctor(e, pair)
    requireform(fields == 2)
    args = arguments(e, pair)
    return apply(e, headval(e, pair), args[1:params]), args[end - 1], args[end]
end
function recordframe!(t, frame, projection, pair)
    return if isnone(t.frame)
        t.frame, t.projection, t.pair = frame, projection, pair
    else
        requireform((t.frame, t.projection, t.pair) == (frame, projection, pair))
    end
end
function auditcall(t, v, depth)
    e = t.a.e
    h, args = headval(e, v), arguments(e, v)
    if projected(t)
        requireform((isproj(e, h) && projindex(e, h) == 0 && length(args) == 2))
    end
    loop = projected(t) ? projsource(e, h) : v
    data = arguments(e, loop)
    requireform((natrecursor(e, headval(e, loop)) && length(data) == (projected(t) ? 4 : 6)))
    pair, a, b = readstate(t, args[end - 1], depth)
    frame = apply(e, headval(e, loop), data[1:3])
    recordframe!(t, frame, projected(t) ? projname(e, h) : Int32(0), pair)
    state = isnone(b) ? NONE : symbolic(t, b, depth + 1, true)
    requireform((symbolic(t, data[4], depth + 1, true), symbolic(t, a, depth + 1, true), state) == t.expected)
    return t.result
end
function arithmeticterm(t, h, args, depth, guard)
    e = t.a.e
    if h == t.a.zero
        requireform(isempty(args))
        return small(t, 0)
    elseif h == t.a.succ
        requireform(length(args) == 1)
        return successor(t, symbolic(t, args[1], depth + 1, guard))
    end
    requireform((isconst(e, h) && length(args) == 2))
    op = get(e.native, constname(e, h), nothing)
    requireform(!isnothing(op))
    x = symbolic(t, args[1], depth + 1, guard)
    y = symbolic(t, args[2], depth + 1, guard)
    return (op == :add && y == small(t, 1)) ? successor(t, x) : apply(e, h, (x, y))
end
function symbolic(t, term, depth, guard = false)::Value
    e = t.a.e
    v = expose(t, term, depth)
    h = headval(e, v)
    if isnat(e, v) || v in t.vars
        return v
    elseif isproj(e, h) || natrecursor(e, h)
        requireform(!guard)
        return auditcall(t, v, depth)
    end
    return arithmeticterm(t, h, arguments(e, v), depth, guard)
end

function obligation(t, term, expected, facts...)
    empty!(t.facts)
    append!(t.facts, facts)
    return requireform(symbolic(t, term, 0) == expected)
end
function auditentry(t, id)
    a = t.a
    x, y, z = a.x, a.y, small(t, 0)
    sx, sy = s(a, x), s(a, y)
    return if t.op == :div
        obligation(t, call(a, id, x, z), z)
        t.expected = (sx, x, NONE)
        obligation(t, call(a, id, x, sy), t.result)
    elseif t.op == :mod
        obligation(t, call(a, id, z, y), z)
        obligation(t, call(a, id, sx, z), sx)
        both = call(a, id, sx, sy)
        obligation(t, both, sx, (:ble, sy, sx, false))
        t.expected = (s(a, sx), sx, NONE)
        obligation(t, both, t.result, (:ble, sy, sx, true))
    else
        t.expected = (sx, x, y)
        obligation(t, call(a, id, x, y), t.result)
    end
end
function auditdivision(t, body, k, x)
    d = s(t.a, t.a.y)
    t.expected = (k, operation(t, :sub, x, d), NONE)
    obligation(t, body, t.op == :div ? small(t, 0) : x, (:ble, d, x, false))
    return obligation(t, body, t.op == :div ? s(t.a, t.result) : t.result, (:ble, d, x, true))
end
function auditgcd(t, body, k, x, y)
    t.expected = (k, operation(t, :mod, y, x), x)
    obligation(t, body, y, (:beq, x, small(t, 0), true))
    return obligation(t, body, t.result, (:beq, x, small(t, 0), false))
end
function auditbits(t, body, k, x, y)
    z, one, two = small(t, 0), small(t, 1), small(t, 2)
    t.expected = (k, operation(t, :div, x, two), operation(t, :div, y, two))
    obligation(t, body, t.op == :land ? z : y, (:beq, x, z, true))
    obligation(t, body, t.op == :land ? z : x, (:beq, x, z, false), (:beq, y, z, true))
    double = operation(t, :add, t.result, t.result)
    left, right = operation(t, :mod, x, two), operation(t, :mod, y, two)
    for p in (false, true), q in (false, true)
        low = t.op == :land ? (p && q) : t.op == :lor ? (p || q) : xor(p, q)
        expected = low ? s(t.a, double) : double
        positive = ((:beq, x, z, false), (:beq, y, z, false))
        obligation(t, body, expected, positive..., (:beq, left, one, p), (:beq, right, one, q))
    end
    return
end

# Fuel starts at x+1. Each recursive edge decreases x strictly (positive
# subtraction, remainder or halving) and consumes one unit. Fuel zero is
# unreachable. The trailing proof is fresh and has no symbolic interpretation.
function auditstep(t, k, x, y)
    empty!(t.facts)
    e = t.a.e
    next = auditcase(t, applyval(e, t.frame, s(t.a, k)), 0)
    fn = projected(t) ? mkproj(e, t.projection, Int32(0), next) : next
    state = projected(t) ? x : apply(e, t.pair, (x, y))
    body = apply(e, fn, (state, mkvar(e, 6, t.a.nat)))
    return if projected(t)
        auditdivision(t, body, k, x)
    elseif t.op == :gcd
        auditgcd(t, body, k, x, y)
    else
        auditbits(t, body, k, x, y)
    end
end
function verifyrecursion(a, id, op)
    result = mkvar(a.e, 2, a.nat)
    t = FuelAudit(a, op, [a.x, a.y], result, NONE, 0, NONE, (NONE, NONE, NONE), BranchFact[])
    auditentry(t, id)
    k, x, y = ntuple(i -> mkvar(a.e, i + 2, a.nat), 3)
    append!(t.vars, (k, x, y))
    auditstep(t, k, x, y)
    return true
end
