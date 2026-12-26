# Weak head reduction of case selection. Unfolding a matcher through `casesOn` to a recursor builds
# an application and one closure per branch at every step, and then keeps a single branch. The
# selector instead walks the syntax with unevaluated operands and evaluates only the operands
# that selecting a branch reads. The beta, delta and iota steps are those of `whnf`, and only
# ordinary interned values leave it. It skips the memos of expressions, which short declarations
# reuse a lot, so only expensive declarations use it.

# The expression in head position with its scope and universe substitution. A negative `id` is instead
# the negated handle of a value.
struct Focus
    id::Int32
    scope::Int32
    sub::Int32
end
const NOFOCUS = Focus(0, 0, 0)
Focus(v::Value) = Focus(-ordinal(v), 0, 0)
nofocus(f::Focus)::Bool = iszero(f.id)

selectormarks(s::Selector) = (length(s.thunks), length(s.links), length(s.operands))
function truncate!(s::Selector, marks::NTuple{3, Int})
    truncate!(s.thunks, marks[1])
    truncate!(s.links, marks[2])
    return truncate!(s.operands, marks[3])
end

# Marks the arity of a definition whose body is a projection.
const PROJECTION = Int32(1) << 24
# A recursor selects once it has its major premise. A definition selects if its body is a projection
# or applies a selecting constant to enough arguments.
function selectarity(e::ExportEnv, name::Int32)::Int32
    arities = e.selector.arities
    if name <= length(arities) && !iszero(@inbounds arities[name])
        return @inbounds arities[name]
    end
    if !haskey(e.declarations, name)
        return Int32(-1)
    end
    r = get(e.recursors, name, nothing)
    arity = isnothing(r) ? definitionarity(e, e.declarations[name].body) : Int32(majorposition(r))
    if name > length(arities)
        append!(arities, zeros(Int32, max(Int(name), 2length(arities)) - length(arities)))
    end
    return arities[name] = arity
end
majorposition(r::RecInfo)::Int = r.nparams + r.nmotives + r.nminors + r.nindices + 1
function definitionarity(e::ExportEnv, id::Int32)::Int32
    bound, count = Int32(0), Int32(0)
    while !iszero(id)
        n = e.nodes[id]
        if n.tag == App
            id, count = n.a, count + Int32(1)
        elseif n.tag == Lam
            id = n.b
            applied = !iszero(count)
            bound, count = bound + Int32(!applied), count - Int32(applied)
        elseif n.tag == Proj
            return (iszero(bound) || !iszero(count)) ? Int32(-1) : bound | PROJECTION
        else
            return n.tag == ConstTerm ? aliasarity(e, n.a, bound, count) : Int32(-1)
        end
    end
    return Int32(-1)
end
# The arity of a definition with `bound` lambdas around `name` applied to `count` arguments.
function aliasarity(e::ExportEnv, name::Int32, bound::Int32, count::Int32)::Int32
    arity = selectarity(e, name)
    if arity < 0
        return Int32(-1)
    end
    total = bound + max(Int32(0), (arity & ~PROJECTION) - count)
    return iszero(total) ? Int32(-1) : total
end
# Certified arithmetic keeps its native reduction, and `ite` its probe while that is in use.
function selects(e::ExportEnv, name::Int32, count::Int)::Bool
    arity = selectarity(e, name)
    return arity > 0 && (arity & ~PROJECTION) <= count && !haskey(e.native, name) &&
        !(name == e.itehead && e.itecredit > 0)
end

# Follow the selections at the head of `v`, leaving it on the stack for the caller to settle.
# Return NONE when there is none.
function selectcase(e::ExportEnv, v::Value)::Value
    r = rec(e, v)
    if r.kind != KAPP || e.nomemo || e.scratching
        return NONE
    end
    head = rec(e, Value(r.a))
    if head.kind != KCONST || !selects(e, head.a, r.count)
        return NONE
    end
    result = selectspine(e, r, head)
    if !isnone(result)
        push!(e.stack, v)
    end
    return result
end
function selectspine(e::ExportEnv, r::Rec, head::Rec)::Value
    s = e.selector
    marks = selectormarks(s)
    args = argptr(e, r)
    for j in r.count:-1:1
        push!(s.operands, ordinal(unsafe_load(args, j)))
    end
    f = enterconstant(e, head.a, head.b)
    result = nofocus(f) ? NONE : followselection(e, f, marks[3])
    truncate!(s, marks)
    return result
end
# A long selection leaves its intermediate terms without a memo, so another one that reaches them repeats
# the work. Stopping after some steps bounds that.
const SELECTION_STEPS = 64
function followselection(e::ExportEnv, f::Focus, base::Int)::Value
    for _ in 1:SELECTION_STEPS
        tick!(e)
        next = selectionstep(e, f, base)
        if nofocus(next)
            break
        end
        f = next
    end
    return leaveselection(e, f, base)
end
function selectionstep(e::ExportEnv, f::Focus, base::Int)::Focus
    if f.id < 0
        return entervalue(e, Value(-f.id), length(e.selector.operands) - base)
    end
    n = termnode(e, f.id)
    if n.tag == Lam
        return length(e.selector.operands) > base ? bindoperands(e, f, base) : NOFOCUS
    elseif n.tag == LetTerm
        value = readszero(termnode(e, n.c)) ? delayoperand(e, n.b, f.scope, f.sub) : ordinal(UNUSED)
        return Focus(n.c, linkscope(e, value, f.scope), f.sub)
    elseif n.tag == Annot
        return Focus(n.a, f.scope, f.sub)
    end
    return selecthead(e, f, base)
end
# Bind pending operands to the lambdas at the focus.
function bindoperands(e::ExportEnv, f::Focus, base::Int)::Focus
    operands = e.selector.operands
    id, scope = f.id, f.scope
    n = termnode(e, id)
    while (n.tag == Lam && length(operands) > base)
        id = n.b
        n = termnode(e, id)
        scope = bindoperand(e, readszero(n), scope)
    end
    return Focus(id, scope, f.sub)
end
# Link the next operand if it is read.
@inline function bindoperand(e::ExportEnv, read::Bool, scope::Int32)::Int32
    s = e.selector.operands
    x = read ? s[s.top] : ordinal(UNUSED)
    truncate!(s, s.top - 1)
    return linkscope(e, x, scope)
end
@inline function linkscope(e::ExportEnv, x::Int32, scope::Int32)::Int32
    links = e.selector.links
    push!(links, ScopeLink(x, scope))
    return -(length(links) % Int32)
end
# The importer has classified the operand of the application `n`, see `evalarg`.
@inline function delayoperand(e::ExportEnv, n::Node, f::Focus)::Int32
    if n.c > 0
        return readscope(e, f.scope, n.c - Int32(1))
    end
    closed = !iszero(n.c & CLOSED)
    return delayoperand(e, n.b, closed ? Int32(0) : f.scope, f.sub)
end
@inline function delayoperand(e::ExportEnv, id::Int32, scope::Int32, sub::Int32)::Int32
    thunks = e.selector.thunks
    push!(thunks, Thunk(id, scope, sub, NONE))
    return -(length(thunks) % Int32)
end
function readscope(e::ExportEnv, scope::Int32, i::Int32)::Int32
    while scope < 0
        link = e.selector.links[-Int(scope)]
        if iszero(i)
            return link.head
        end
        scope, i = link.tail, i - Int32(1)
    end
    return ordinal(envget(e, Env(scope), i))
end

# The next focus of an application or variable, or NOFOCUS when its head does not select.
function selecthead(e::ExportEnv, f::Focus, base::Int)::Focus
    id, count = f.id, length(e.selector.operands) - base
    n = termnode(e, id)
    while n.tag == App
        id, count = n.a, count + 1
        n = termnode(e, id)
    end
    if iszero(count)
        return NOFOCUS
    elseif n.tag == Lam
        pushoperands!(e, f)
        return Focus(id, f.scope, f.sub)
    elseif n.tag == Bound
        return enteroperand(e, f, readscope(e, f.scope, n.a))
    elseif n.tag == ConstTerm && selects(e, n.a, count)
        return selectconstant(e, f, n)
    end
    return NOFOCUS
end
function selectconstant(e::ExportEnv, f::Focus, n::Node)::Focus
    top = length(e.selector.operands)
    pushoperands!(e, f)
    next = enterconstant(e, n.a, instantiate(e, n.b, f.sub))
    if nofocus(next)
        truncate!(e.selector.operands, top)
    end
    return next
end
# Push the arguments of the application at `f`, outermost first.
function pushoperands!(e::ExportEnv, f::Focus)
    n = termnode(e, f.id)
    while n.tag == App
        push!(e.selector.operands, delayoperand(e, n, f))
        n = termnode(e, n.a)
    end
    return nothing
end
# Enter a function held by an operand. Only a syntactic lambda is entered unevaluated: any other
# expression, such as an induction hypothesis, becomes an interned value and keeps its memos.
function enteroperand(e::ExportEnv, f::Focus, x::Int32)::Focus
    if x < 0
        t = e.selector.thunks[-Int(x)]
        if isnone(t.value) && termnode(e, t.id).tag == Lam
            pushoperands!(e, f)
            return Focus(t.id, t.scope, t.sub)
        end
    end
    v = forceoperand(e, x)
    if !islambda(e, v) || rec(e, v).typed
        return NOFOCUS
    end
    pushoperands!(e, f)
    return Focus(v)
end
# Enter a lambda or a bare constant. The spine of a structural recursion has the arguments that every
# call of it shares, so it is interned like any other application.
function entervalue(e::ExportEnv, v::Value, count::Int)::Focus
    r = rec(e, v)
    if iszero(count)
        return NOFOCUS
    elseif r.kind == KCONST && selects(e, r.a, count)
        return enterconstant(e, r.a, r.b)
    elseif r.kind != KBINDER || r.pi || r.typed
        return NOFOCUS
    end
    return Focus(r.a, r.c, bindersub(e, v))
end

function enterconstant(e::ExportEnv, name::Int32, levels::Int32)::Focus
    d = e.declarations[name]
    if length(declparams(e, d)) != length(levellist(e, levels))
        return NOFOCUS
    end
    r = get(e.recursors, name, nothing)
    if isnothing(r)
        f = Focus(rooted(e, d.body, EMPTY), 0, substitution(e, d.paramsid, levels))
        arity = selectarity(e, name)
        return iszero(arity & PROJECTION) ? f : enterprojection(e, f, arity & ~PROJECTION)
    end
    rhs = selectrule!(e, r)
    return iszero(rhs) ? NOFOCUS : Focus(rooted(e, rhs, EMPTY), 0, substitution(e, d.paramsid, levels))
end
# The selected field, or the stuck projection.
function enterprojection(e::ExportEnv, f::Focus, arity::Int32)::Focus
    f = bindoperands(e, f, length(e.selector.operands) - Int(arity))
    n = termnode(e, f.id)
    # The projection can be under a redex, as in `fun s => (fun x => x.1) s`.
    if n.tag != Proj
        return f
    end
    source = evaluatein(e, Focus(n.c, f.scope, f.sub))
    field = reduceproj(e, n.a, n.b, source)
    return Focus(isnone(field) ? mkproj(e, n.a, n.b, source) : field)
end
# Reduce the major premise, then replace it and the indices by the fields of its constructor.
# Return the right-hand side of the rule, or zero when the major premise is stuck.
function selectrule!(e::ExportEnv, r::RecInfo)::Int32
    s = e.selector.operands
    top, major = length(s), majorposition(r)
    m = iotamajor(e, r, forceoperand(e, s[top - major + 1]))
    rule = matchingrule(e, r, m)
    if isnothing(rule)
        return Int32(0)
    end
    prefix, low, count = major - r.nindices - 1, top - major, rule.nfields
    # Make room above before moving the prefix.
    for _ in 1:count
        push!(s, Int32(0))
    end
    unsafe_copyto!(s.items + sizeof(Int32) * (low + count), s.items + sizeof(Int32) * (top - prefix), prefix)
    fields = arguments(e, m)
    for j in 1:count
        unsafe_store!(s.items, ordinal(fields[end - j + 1]), low + j)
    end
    truncate!(s, low + count + prefix)
    return rule.rhs
end

function forceoperand(e::ExportEnv, x::Int32)::Value
    if x > 0
        return Value(x)
    end
    s = e.selector
    t = s.thunks[-Int(x)]
    if !isnone(t.value)
        return t.value
    end
    v = evaluatein(e, Focus(t.id, t.scope, t.sub))
    unsafe_store!(s.thunks.items, Thunk(t.id, t.scope, t.sub, v), -Int(x))
    return v
end
# Evaluate in an interned environment that holds the forced slots the expression reads.
function evaluatein(e::ExportEnv, f::Focus)::Value
    if f.id < 0
        return Value(-f.id)
    end
    n = termnode(e, f.id)
    if n.tag == Bound
        return forceoperand(e, readscope(e, f.scope, n.a))
    elseif isclosed(n)
        return evaluate(e, f.id, EMPTY, f.sub)
    end
    mask = exactmask(n) ? nodemask(e, f.id) : typemax(UInt64)
    return evaluate(e, f.id, internscope(e, f.scope, mask), f.sub)
end
# The slots in `mask` of a scope as an interned environment. An all-ones mask keeps every slot.
function internscope(e::ExportEnv, scope::Int32, mask::UInt64)::Env
    if scope >= 0
        return Env(scope)
    elseif iszero(mask)
        return EMPTY
    end
    link = e.selector.links[-Int(scope)]
    tail = internscope(e, link.tail, mask == typemax(UInt64) ? mask : mask >> 1)
    return pushenv(e, tail, isodd(mask) ? forceoperand(e, link.head) : UNUSED)
end
# The value of the focus applied to the pending operands.
function leaveselection(e::ExportEnv, f::Focus, base::Int)::Value
    v = evaluatein(e, f)
    s, bottom = e.selector.operands, length(e.stack)
    for i in length(s):-1:(base + 1)
        push!(e.stack, forceoperand(e, s[i]))
    end
    if length(e.stack) == bottom
        return v
    end
    result = apply(e, v, above(e.stack, bottom))
    truncate!(e.stack, bottom)
    return result
end
