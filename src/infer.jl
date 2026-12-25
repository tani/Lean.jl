# Type inference. `infer` types an expression in an environment of values;
# with `check` it also verifies the expression. `valuetype` types a value.
# Checking happens under the declared universe parameters themselves, so `sub`
# is then the identity.

@inline function infermode(e::ExportEnv, n::Node, sub::Int32, check::Bool)::Int32
    if check
        return CHECKED | (leveldependent(n) ? e.paramsid : IDSUB)
    end
    return INFERRED | substitutionof(n, sub)
end
# Whether unchecked inference may use a checked type. It is the type under the identity substitution.
@inline checkedserves(n::Node, sub::Int32)::Bool = sub == IDSUB || !leveldependent(n)

# The type of an expression whose variables stand for `lo` and `hi`; `q` is its first copy.
@cycleinline function infervalues(e, id, n, q, env, sub, check, lo, hi)
    if !check && checkedserves(n, sub)
        key = copykey(q, infermode(e, n, IDSUB, true))
        x = unsafe_load(openslot(e.open, key, lo, hi))
        if x.key == key && x.lo == lo && x.hi == hi
            return Value(x.val)
        end
    end
    key = copykey(q, infermode(e, n, sub, check))
    slot = openslot(e.open, key, lo, hi)
    x = unsafe_load(slot)
    if x.key == key && x.lo == lo && x.hi == hi
        return Value(x.val)
    end
    return inferopenmiss(e, id, env, sub, check, slot, lo, hi, key)
end
@cycleinline function inferopen(e::ExportEnv, id::Int32, n::Node, env::Env, sub::Int32, check::Bool)::Value
    q = firstcopy(e, id)
    if q >= WIDE
        return inferwide(e, id, env, sub, check)
    end
    lo, hi = readvalues(e, env, nodemask(e, id))
    return @infervalues(e, id, n, q, env, sub, check, lo, hi)
end
@cycleinline function inferclosed(e::ExportEnv, id::Int32, n::Node, sub::Int32, check::Bool)::Value
    if !check && checkedserves(n, sub)
        known = fetchkey(e.closed, evalkey(e, id, infermode(e, n, IDSUB, true)))
        if !iszero(known)
            return Value(known)
        end
    end
    key = evalkey(e, id, infermode(e, n, sub, check))
    known = fetchkey(e.closed, key)
    return iszero(known) ? inferclosedmiss(e, id, sub, check, key) : Value(known)
end
@cycleinline function infer(e::ExportEnv, id::Int32, env::Env, sub::Int32, check::Bool)::Value
    n = termnode(e, id)
    if n.tag == Bound
        v = envget(e, env, n.a)
        return @boundtype(e, v)
    end
    return isclosed(n) ? @inferclosed(e, id, n, sub, check) : @inferopen(e, id, n, env, sub, check)
end

# Record one observation without allocating a Pi. A second use of the same
# binder and argument requests a real cached instantiation. The observation
# has no value handle in its low word, so every other lookup treats it as a miss.
@inline function coldpi(e::ExportEnv, p::Value, x::Value)
    key = PairKey(p, x)
    if !iszero(fetchkey(e.insts, key))
        return false
    end
    storekey!(e.insts, key, UInt64(1) << 32)
    return true
end
@inline function fusible(e, p, x, r, body)
    return body.tag == Pi && !r.typed && e.probefuel < 0 && readszero(body) && coldpi(e, p, x)
end
# Type and value are both found by what the variables stand for.
@cycleinline function narrowarg(e, arg, n, env, sub, dom, reads)
    q = firstcopy(e, arg)
    lo, hi = readvalues(e, env, nodemask(e, arg))
    if !(@defeq(e, @infervalues(e, arg, n, q, env, sub, true, lo, hi), dom))
        mismatch(arg)
    end
    return reads ? @evalvalues(e, arg, q, env, substitutionof(n, sub), lo, hi) : UNUSED
end
# The value of an argument that must have type `dom` when it is checked, or a placeholder if the
# codomain `body` ignores it.
@cycleinline function spinearg(e, arg, env, sub, check, dom, body)
    n = termnode(e, arg)
    if n.tag == Bound
        v = envget(e, env, n.a)
        if check && !(@defeq(e, @boundtype(e, v), dom))
            mismatch(arg)
        end
        return readszero(body) ? v : UNUSED
    end
    if check && n.tag == App && !isclosed(n) && firstcopy(e, arg) < WIDE
        return @narrowarg(e, arg, n, env, sub, dom, readszero(body))
    elseif check
        checkargtype(e, n, arg, env, sub, dom)
    end
    return readszero(body) ? @evaluate(e, arg, env, sub, n) : UNUSED
end
@cycleinline function finishpi(e, id, capture, sub, x, n)
    if n.tag == Bound
        return instbound(e, n.a, capture, x)
    end
    parent = isclosed(n) ? EMPTY : pushenv(e, capture, x)
    return @evaluate(e, id, parent, sub, n)
end
# Check every domain under the accumulated substitution, without allocating
# the intervening Pi closures. The caller's argument scope is kept separate.
function followpis(e, p, n, x, i, base, env, sub, check)
    capture, inner = binderenv(e, p), bindersub(e, p)
    while true
        tick!(e)
        capture = isclosed(n) ? EMPTY : pushenv(e, capture, x)
        dom = @evaluate(e, n.a, capture, inner)
        body = termnode(e, n.b)
        x = @spinearg(e, e.exprstack[i], env, sub, check, dom, body)
        i -= 1
        if i == base || body.tag != Pi
            return @finishpi(e, n.b, capture, inner, x, body), i
        end
        n = body
    end
    return
end
# Expose the domain and check one argument before choosing the Pi instantiation path.
@cycleinline function preparearg(e, t, arg, env, sub, check)
    p = @topi(e, t)
    r = rec(e, p)
    body = termnode(e, termnode(e, r.a).b)
    x = @spinearg(e, arg, env, sub, check, @binderdom(e, p), body)
    return p, r, body, x
end
@cycleinline function consumeargs(e, t, i, base, env, sub, check)
    while i > base
        p, r, body, x = @preparearg(e, t, e.exprstack[i], env, sub, check)
        i -= 1
        if i > base && fusible(e, p, x, r, body)
            t, i = followpis(e, p, body, x, i, base, env, sub, check)
        else
            t = @instpi(e, p, x)
        end
    end
    return t
end
function sharedprefix(n::Node)
    return usecount(n) >= 2 && shortspinelength(n) < SPINE_LIMIT
end
# Stop at a shared partial application and reuse its checked type. Saturated
# lengths stay iterative, so the additional recursion is bounded per spine.
@inline function collectargs!(e::ExportEnv, id::Int32)
    n = termnode(e, id)
    while n.tag == App
        push!(e.exprstack, n.b)
        id = n.a
        n = termnode(e, id)
        if sharedprefix(n)
            break
        end
    end
    return id, n
end
# Consume a single argument without reserving a slot on the expression stack.
@cycleinline function inferone(e, app, head, env, sub, check)::Value
    if check && head.tag == Lam
        return inferredex(e, app.a, head, env, sub, app.b)
    end
    t = @infer(e, app.a, env, sub, check)
    p, _, _, x = @preparearg(e, t, app.b, env, sub, check)
    return @instpi(e, p, x)
end
@cycleinline function inferspine(e::ExportEnv, id::Int32, app::Node, env::Env, sub::Int32, check::Bool)::Value
    head = termnode(e, app.a)
    if head.tag != App || sharedprefix(head)
        return @inferone(e, app, head, env, sub, check)
    end
    base = length(e.exprstack)
    id, n = collectargs!(e, id)
    last = length(e.exprstack)
    if check && n.tag == Lam
        t, last = inferredex(e, id, n, env, sub, e.exprstack[last]), last - 1
    else
        t = @infer(e, id, env, sub, check)
    end
    t = @consumeargs(e, t, last, base, env, sub, check)
    truncate!(e.exprstack, base)
    return t
end
@cycleinline function inferstep(e::ExportEnv, id::Int32, env::Env, sub::Int32, check::Bool)::Value
    tick!(e)
    n = termnode(e, id)
    return n.tag == App ? @inferspine(e, id, n, env, sub, check) : inferother(e, id, env, sub, check)
end
@noinline function inferclosedmiss(
        e::ExportEnv, id::Int32, sub::Int32, check::Bool, key::UInt64
    )::Value
    v = @inferstep(e, id, EMPTY, sub, check)
    storekey!(e.closed, key, word(v))
    return v
end
# `slot` is where the result belongs, with the values `lo` and `hi` under `key`.
@noinline function inferopenmiss(
        e::ExportEnv, id::Int32, env::Env, sub::Int32, check::Bool, slot::Ptr{OpenSlot},
        lo::UInt64, hi::UInt64, key::UInt64
    )::Value
    v = @inferstep(e, id, env, sub, check)
    unsafe_store!(slot, OpenSlot(key, lo, hi, word(v)))
    return v
end
@noinline function inferwidemiss(
        e::ExportEnv, id::Int32, env::Env, sub::Int32, check::Bool, key::UInt64, hint::UInt64
    )::Value
    v = @inferstep(e, id, env, sub, check)
    recordwide!(e, key, hint, id, env, v)
    return v
end
@noinline function inferfar(e::ExportEnv, id::Int32, n::Node, env::Env, sub::Int32, check::Bool)::Value
    first, scope = farscope!(e, id, env)
    if !check && checkedserves(n, sub)
        known = recallfar(e, first, infermode(e, n, IDSUB, true), scope)
        if !isnone(known)
            return known
        end
    end
    mode = infermode(e, n, sub, check)
    known = recallfar(e, first, mode, scope)
    if isnone(known)
        known = @inferstep(e, id, env, sub, check)
        recordfar!(e, first, mode, scope, known)
    end
    return known
end
@noinline function inferwide(e::ExportEnv, id::Int32, env::Env, sub::Int32, check::Bool)::Value
    n = termnode(e, id)
    if needsfar!(e, id)
        return inferfar(e, id, n, env, sub, check)
    end
    hint = widehintof(e, id, env)
    if !check && checkedserves(n, sub)
        known = recallwide(e, evalkey(e, id, infermode(e, n, IDSUB, true)), hint, id, env)
        if !isnone(known)
            return known
        end
    end
    key = evalkey(e, id, infermode(e, n, sub, check))
    known = recallwide(e, key, hint, id, env)
    return isnone(known) ? inferwidemiss(e, id, env, sub, check, key, hint) : known
end
# Binders, projections, annotations and leaves.
@noinline function inferother(e::ExportEnv, id::Int32, env::Env, sub::Int32, check::Bool)::Value
    n = termnode(e, id)
    if n.tag == Lam
        return inferlambda(e, id, n, env, sub, check)
    elseif n.tag == Pi
        return inferpi(e, n, env, sub, check)
    elseif n.tag == LetTerm
        return inferlet(e, n, env, sub, check)
    elseif n.tag == Proj
        if check
            infer(e, n.c, env, sub, true)
        end
        return projtype(e, n.a, n.b, @evaluate(e, n.c, env, sub))
    elseif n.tag == Annot
        return infer(e, n.a, env, sub, check)
    end
    return inferleaf(e, n, sub, check)
end
function infer(e::ExportEnv, id::Integer, s::Scope, check::Bool = true)
    return infer(e, rooted(e, id, s.env), s.env, s.sub, check)
end

# Constants, sorts and literals; kept out of line with their allocations.
@noinline function inferleaf(e::ExportEnv, n::Node, sub::Int32, check::Bool)::Value
    if n.tag == ConstTerm
        return inferconst(e, n, sub, check)
    end
    if n.tag == SortTerm
        return infersort(e, n.a, sub, check)
    end
    if n.tag == NatLit
        return naturals(e)
    end
    if n.tag == StrLit
        return strings(e)
    end
    if n.tag == BytesLit
        return bytearraytype(e)
    end
    return decline("inference of $(n.tag)")
end
function naturals(e::ExportEnv)::Value
    if !(first(e.nat) != 0)
        id = get(e.parts, (Int32(1), "Nat"), Int32(0))
        if id in e.unsafenames
            undeclared(e, id)
        end
        if haskey(e.declarations, id)
            reject("natural literal requires the canonical Nat inductive")
        end
        decline("natural literal without validated Nat")
    end
    return mkconst(e, first(e.nat), Int32(1))
end
function strings(e::ExportEnv)::Value
    stringops!(e)
    return mkconst(e, first(e.stringops), Int32(1))
end
function infersort(e::ExportEnv, level::Int32, sub::Int32, check::Bool)::Value
    if check
        checklevel(e, level)
    end
    return mksort(e, universe!(e.universes, LSucc, instantiatelevel(e, level, sub)))
end
function inferconst(e::ExportEnv, n::Node, sub::Int32, check::Bool)::Value
    d = get(e.declarations, n.a, nothing)
    if isnothing(d)
        undeclared(e, n.a)
    end
    levels = levellist(e, n.b)
    if !(length(levels) == length(declparams(e, d)))
        reject("universe arity mismatch")
    end
    if check
        foreach(l -> checklevel(e, l), levels)
    end
    return consttype(e, mkconst(e, n.a, instantiate(e, n.b, sub)))
end
# Every universe parameter must be declared by the checked declaration.
function checklevel(e::ExportEnv, level::Int32)
    if !(e.universes.hasparams[level])
        return
    end
    n = e.universes.nodes[level]
    if n.tag == LParam
        if !(n.a in e.params)
            reject("unbound universe parameter")
        end
    end
    if n.tag in (LSucc, LMax, LIMax)
        checklevel(e, n.a)
    end
    if n.tag in (LMax, LIMax)
        checklevel(e, n.b)
    end
    return nothing
end
function consttype(e::ExportEnv, c::Value)::Value
    known = gettype(e, c)
    if !(isnone(known))
        return known
    end
    name, levels = constname(e, c), constlevels(e, c)
    d = get(e.declarations, name, nothing)
    if isnothing(d)
        undeclared(e, name)
    end
    ty = evaluate(e, d.ty, scope(e, d.paramsid, levels))
    return settype!(e, c, ty)
end

# Open a binder of type `dom` and return its local. The local is named by its type and by how many open
# binders have that type, so scopes at any depth share it while nested scopes never do. The caller restores
# `e.depth` once nothing that mentions the local is in use, not even a type still to be reduced.
function openbinder!(e::ExportEnv, dom::Value)::Value
    return intern!(e, Rec(KVAR | FLAG_OPEN, scopename!(e, dom), ordinal(dom)))
end
# The number of open binders of type `dom`, before entering one more. Beyond SCOPE_LIMIT binders the depth
# stands in for the count, at values that no count reaches.
function scopename!(e::ExportEnv, dom::Value)::Int
    depth = e.depth
    e.depth = depth + 1
    if depth >= SCOPE_LIMIT
        return depth
    end
    scope = e.scope
    count = 0
    for i in 1:depth
        count += @inbounds(scope[i]) == dom
    end
    @inbounds scope[depth + 1] = dom
    return count
end
# The local for the binder with body `body`, or a placeholder for a body that never reads it.
function openbody!(e::ExportEnv, body::Int32, dom::Value)::Value
    return readszero(termnode(e, body)) ? openbinder!(e, dom) : UNUSED
end

# The checked type of the body of lambda `n` under a generic local, and that local. The scope is closed again,
# so callers may only test that type for the local, never reduce it. A failed check abandons the declaration
# and a failed probe restores the depth, so the depth needs no exception handler here.
function genericbody(e::ExportEnv, n::Node, env::Env, sub::Int32, dom::Value)::Tuple{Value, Value}
    depth = e.depth
    x = openbody!(e, n.b, dom)
    ty = infer(e, n.b, pushenv(e, env, x), sub, true)
    e.depth = depth
    return ty, x
end
function inferlambda(e::ExportEnv, id::Int32, n::Node, env::Env, sub::Int32, check::Bool)::Value
    if check
        sortof(e, n.a, env, sub, true)
        genericbody(e, n, env, sub, @evaluate(e, n.a, env, sub))
    end
    return lambdatype(e, id, env, substitutionof(n, sub))
end
# The type of the body may mention the local: the scope stays open until that type is reduced to a sort.
function inferpi(e::ExportEnv, n::Node, env::Env, sub::Int32, check::Bool)::Value
    s1 = sortof(e, n.a, env, sub, check)
    dom = readszero(termnode(e, n.b)) ? @evaluate(e, n.a, env, sub) : UNUSED
    depth = e.depth
    s2 = sortof(e, n.b, pushenv(e, env, openbody!(e, n.b, dom)), sub, check)
    e.depth = depth
    return mksort(e, universe!(e.universes, LIMax, s1, s2))
end
function inferlet(e::ExportEnv, n::Node, env::Env, sub::Int32, check::Bool)::Value
    if check
        sortof(e, n.a, env, sub, true)
        if !(@defeq(e, infer(e, n.b, env, sub, true), @evaluate(e, n.a, env, sub)))
            reject("let value type mismatch")
        end
    end
    value = readszero(termnode(e, n.c)) ? @evaluate(e, n.b, env, sub) : UNUSED
    return infer(e, n.c, pushenv(e, env, value), sub, check)
end
# Check the lambda under a generic local before specializing the inferred type.
function inferredex(e::ExportEnv, id::Int32, n::Node, env::Env, sub::Int32, arg::Int32)::Value
    tick!(e)
    sortof(e, n.a, env, sub, true)
    dom = @evaluate(e, n.a, env, sub)
    bodytype, localvar = genericbody(e, n, env, sub, dom)
    if !(@defeq(e, infer(e, arg, env, sub, true), dom))
        mismatch(arg)
    end
    if !(isopen(e, bodytype))
        return bodytype
    end
    if bodytype == localvar
        return @evaluate(e, arg, env, sub)
    end
    p = lambdatype(e, id, env, substitutionof(n, sub))
    return @instpi(e, p, readszero(termnode(e, n.b)) ? @evaluate(e, arg, env, sub) : UNUSED)
end

# A failed argument check, reported out of line.
@noinline mismatch(arg::Int32) = reject("type mismatch at expression $(arg - 1)")
# A non-variable argument must have the expected domain; lambdas are checked against it directly.
@inline function checkargtype(e::ExportEnv, n::Node, arg::Int32, env::Env, sub::Int32, want::Value)::Nothing
    if n.tag == Lam && ispi(e, want)
        if !(checklambda(e, arg, env, sub, want))
            mismatch(arg)
        end
    else
        if !(@defeq(e, @infer(e, arg, env, sub, true), want))
            mismatch(arg)
        end
    end
    return nothing
end
# Whether the lambda `id` has the type `want`: each binder domain is compared with the one expected and
# the body is checked against the instantiated codomain, so the lambda's own Pi type is never built.
function checklambda(e::ExportEnv, id::Int32, env::Env, sub::Int32, want::Value)::Bool
    depth = e.depth
    r = checklambdain(e, id, env, sub, want)
    e.depth = depth
    return r
end
function checklambdain(e::ExportEnv, id::Int32, env::Env, sub::Int32, want::Value)::Bool
    n = termnode(e, id)
    while lambdaagainstpi(e, n, want)
        tick!(e)
        sortof(e, n.a, env, sub, true)
        dom = @evaluate(e, n.a, env, sub)
        wd = @binderdom(e, want)
        if !(dom == wd || @defeq(e, dom, wd))
            return false
        end
        reads = readszero(termnode(e, n.b))
        x = (reads || readsarg(e, want)) ? openbinder!(e, dom) : UNUSED
        env = pushenv(e, env, reads ? x : UNUSED)
        want = @instpi(e, want, x)
        id = n.b
        n = termnode(e, id)
    end
    return @defeq(e, infer(e, id, env, sub, true), want)
end
lambdaagainstpi(e::ExportEnv, n::Node, want::Value)::Bool = n.tag == Lam && ispi(e, want)
@noinline function reducetopi(e::ExportEnv, t::Value)::Value
    p = whnf(e, t)
    if !(ispi(e, p))
        reject("application of a non-function")
    end
    return p
end
function sortof(e::ExportEnv, id::Int32, env::Env, sub::Int32, check::Bool)::Int32
    return @ensuresort(e, infer(e, id, env, sub, check))
end
function sortof(e::ExportEnv, id::Integer, s::Scope, check::Bool = true)
    return sortof(e, rooted(e, id, s.env), s.env, s.sub, check)
end

function valuetype(e::ExportEnv, v::Value)::Value
    r = rec(e, v)
    k = r.kind
    if k == KVAR
        return Value(r.b)
    end
    if k == KCONST
        return consttype(e, v)
    end
    if k == KAPP
        return spinetype(e, v)
    end
    if k == KBINDER
        return bindervaluetype(e, v)
    end
    return othervaluetype(e, v, k)
end
# Sorts, literals and projections.
function othervaluetype(e::ExportEnv, v::Value, k::UInt8)::Value
    if k in (KSORT, KNAT, KBIGNAT, KSTR)
        return leaftype(e, v, k)
    end
    if k == KPROJ
        return projvaluetype(e, v)
    end
    return error("type of a sentinel")
end
function bindervaluetype(e::ExportEnv, v::Value)::Value
    known = gettype(e, v)
    if !(isnone(known))
        return known
    end
    return settype!(e, v, bindertype(e, v))
end
# Types of sorts and literals, kept out of line with their table updates.
@noinline function leaftype(e::ExportEnv, v::Value, k::UInt8)::Value
    if k == KSORT
        return mksort(e, universe!(e.universes, LSucc, sortlevel(e, v)))
    end
    return k == KSTR ? strings(e) : naturals(e)
end
function spinetype(e::ExportEnv, v::Value)::Value
    known = gettype(e, v)
    if !(isnone(known))
        return known
    end
    t = valuetype(e, apphead(e, v))
    args = arguments(e, v)
    for j in 1:length(args)
        p = @topi(e, t)
        t = @instpi(e, p, @inbounds(args[j]))
    end
    if !(e.nomemo)
        settype!(e, v, t)
    end
    return t
end
function projvaluetype(e::ExportEnv, v::Value)::Value
    known = gettype(e, v)
    if !(isnone(known))
        return known
    end
    r = rec(e, v)
    t = projtype(e, r.a, r.b, Value(r.c))
    if !(e.nomemo)
        settype!(e, v, t)
    end
    return t
end
function bindertype(e::ExportEnv, b::Value)::Value
    r = rec(e, b)
    if !(r.pi)
        return lambdatype(e, r.a, Env(r.c), bindersub(e, b))
    end
    dom = @binderdom(e, b)
    s1 = @ensuresort(e, valuetype(e, dom))
    depth = e.depth
    s2 = @ensuresort(e, valuetype(e, enter(e, b, openbinder!(e, dom))))
    e.depth = depth
    return mksort(e, universe!(e.universes, LIMax, s1, s2))
end
# The sort of the type of `v`.
valuesort(e::ExportEnv, v::Value)::Int32 = @ensuresort(e, valuetype(e, v))
isprop(e::ExportEnv, ty::Value)::Bool = ueq(e.universes, valuesort(e, ty), ZERO)

# The type of field `index` of `source`, a value of a structure type.
function projtype(e::ExportEnv, name::Int32, index::Int32, source::Value)::Value
    ty = whnf(e, valuetype(e, source))
    head = headval(e, ty)
    st = projstructure(e, name, index, head)
    args = arguments(e, ty)
    if !(length(args) == st.nparams)
        reject("projection source type mismatch")
    end
    r = consttype(e, mkconst(e, st.ctor, constlevels(e, head)))
    for x in args
        r = @instpi(e, @topi(e, r), x)
    end
    return fieldtype(e, r, name, index, source, (!e.renovation && isprop(e, ty)))
end
# The structure a projection reads from, rejecting a source that is not one of its values.
function projstructure(e::ExportEnv, name::Int32, index::Int32, head::Value)
    if !(isconst(e, head) && constname(e, head) == name)
        reject("projection source type mismatch")
    end
    st = get(e.structures, name, nothing)
    if isnothing(st)
        reject("projection from non-structure")
    end
    if !st.projections
        reject("projection from non-structure")
    end
    if !(0 <= index < st.nfields)
        reject("projection index out of bounds")
    end
    return st
end
function fieldtype(e::ExportEnv, r::Value, name::Int32, index::Int32, source::Value, prop::Bool)::Value
    for i in 0:(index - 1)
        p = @topi(e, r)
        reads = readsarg(e, p)
        if reads && prop && !isprop(e, binderdom(e, p))
            if usesbound(e, binderbody(e, p), 0)
                reject("dependent projection past data in proposition")
            end
            reads = false
        end
        r = @instpi(e, p, reads ? mkproj(e, name, Int32(i), source) : UNUSED)
    end
    p = @topi(e, r)
    if prop && !isprop(e, binderdom(e, p))
        reject("data projection from proposition")
    end
    return binderdom(e, p)
end

# Masks conservatively saturate for expressions deeper than 64 binders.
# Confirm the dependency before rejecting a projection past data in Prop.
@noinline function usesbound(e::ExportEnv, id::Int32, idx::Int)::Bool
    todo = Tuple{Int32, Int}[(id, idx)]
    seen = Set{Tuple{Int32, Int}}()
    while !isempty(todo)
        if boundstep!(e, todo, seen, pop!(todo))
            return true
        end
    end
    return false
end
# A node of the dependency search: an expression and the bound index it is looked up under.
const BoundItem = Tuple{Int32, Int}
# Whether `item` is the dependency itself; otherwise queue the children that may read it.
function boundstep!(e::ExportEnv, todo::Vector{BoundItem}, seen::Set{BoundItem}, item::BoundItem)::Bool
    id, idx = item
    f = exprfacts(e, id)
    if idx >= f.support
        return false
    end
    if idx == f.support - 1
        return true
    end
    if idx < 64 && iszero((f.mask >> idx) & 1)
        return false
    end
    if item in seen
        return false
    end
    push!(seen, item)
    boundchildren!(todo, e.nodes[id], idx)
    return false
end
function boundchildren!(todo::Vector{Tuple{Int32, Int}}, n::Node, idx::Int)
    if n.tag == App
        push!(todo, (n.a, idx), (n.b, idx))
    elseif n.tag in (Lam, Pi)
        push!(todo, (n.a, idx), (n.b, idx + 1))
    elseif n.tag == LetTerm
        push!(todo, (n.a, idx), (n.b, idx), (n.c, idx + 1))
    elseif n.tag == Proj || n.tag == Annot
        push!(todo, (n.tag == Proj ? n.c : n.a, idx))
    end
    return nothing
end
