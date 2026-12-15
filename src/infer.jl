# Type inference. `infer` types an expression in an environment of values;
# with `check` it also verifies the expression. `valuetype` types a value.

# Checked results also depend on the declared universe parameters.
function infersub(e::ExportEnv, n::Node, sub::Int32, check::Bool)::Int32
    if !(leveldependent(n))
        return IDSUB
    end
    return check ? e.paramsid : sub
end

@cycleinline function infer(e::ExportEnv, id::Int32, env::Env, sub::Int32, check::Bool)::Value
    n = @inbounds e.nodes[id]
    if n.tag == Bound
        v = envget(e, env, n.a)
        return boundtype(e, v)
    end
    if n.tag == App && !isclosed(n)
        return inferopen(e, id, n, env, sub, check)
    end
    key, h = evalkey(n, id, env, infersub(e, n, sub, check))
    known = check ? getvalue(e, Val(:checked), key, h) : getvalue(e, Val(:inferred), key, h)
    if !(isnone(known))
        return known
    end
    return infermiss(e, id, n, env, sub, check, key, h)
end
# Kept out of line so the memo hit path of `infer` stays small.
@noinline function infermiss(
        e::ExportEnv,
        id::Int32,
        n::Node,
        env::Env,
        sub::Int32,
        check::Bool,
        key::Key,
        h::UInt64,
    )::Value
    known = check ? NONE : checkedtype(e, id, n, env, sub)
    if !(isnone(known))
        return known
    end
    if alphaactive(e)
        return inferbinderalpha(e, id, n, env, sub, check, key, h)
    end
    return inferdirect(e, id, n, env, sub, check, key, h)
end

@noinline function inferbinderalpha(
        e::ExportEnv,
        id::Int32,
        n::Node,
        env::Env,
        sub::Int32,
        check::Bool,
        key::Key,
        h::UInt64,
    )::Value
    known, alphakey, slot = alphalookup(e, id, env, infersub(e, n, sub, check), check ? ALPHA_CHECK : ALPHA_INFER)
    if !(isnone(known))
        return known
    end
    value = inferdirect(e, id, n, env, sub, check, key, h)
    return alpharemember!(e, alphakey, slot, id, env, value)
end

# The inference key already describes the caller's scope. A closed term uses the empty scope.
function inferdirect(e::ExportEnv, id::Int32, n::Node, env::Env, sub::Int32, check::Bool, key::Key, h::UInt64)
    ty = infernode(e, id, n, isclosed(n) ? EMPTY : env, sub, check)
    return inferstore!(e, key, h, ty, check)
end
function inferstore!(e::ExportEnv, key::Key, h::UInt64, v::Value, check::Bool)::Value
    return check ? putvalue!(e, Val(:checked), key, h, v) : putvalue!(e, Val(:inferred), key, h, v)
end
# A checked type is the type unchecked inference would compute under the identity substitution.
function checkedtype(e::ExportEnv, id::Int32, n::Node, env::Env, sub::Int32)::Value
    if leveldependent(n) && sub != IDSUB
        return NONE
    end
    key, h = evalkey(n, id, env, infersub(e, n, IDSUB, true))
    return getvalue(e, Val(:checked), key, h)
end
# Record one observation without allocating a Pi. A second use of the same
# binder and argument requests a real cached instantiation. The observation
# has no value handle in its low word, so every other lookup treats it as a miss.
@inline function coldpi(e::ExportEnv, p::Value, x::Value)
    key = nodeword(ordinal(p), ordinal(x))
    h = scopehash(key)
    if !iszero(memoget(e.tables.insts, key, h))
        return false
    end
    scopeput!(e.tables.insts, key, h, UInt64(1) << 32)
    return true
end
@inline function fusible(e, p, x, r, body)
    return body.tag == Pi && !r.typed && e.probefuel < 0 && !e.alpha &&
        readszero(body) && coldpi(e, p, x)
end
@cycleinline function spinearg(e, arg, env, sub, check, dom, body)
    n = @inbounds e.nodes[arg]
    if n.tag == Bound
        v = envget(e, env, n.a)
        if check && !(@defeq(e, boundtype(e, v), dom))
            mismatch(arg)
        end
        return readszero(body) ? v : UNUSED
    end
    if check
        checkargtype(e, n, arg, env, sub, dom)
    end
    return readszero(body) ? @evaluate(e, arg, env, sub, n) : UNUSED
end
@inline function finishpi(e, id, capture, sub, x, n)
    if n.tag == Bound
        return instbound(e, n.a, capture, x)
    end
    parent = isclosed(n) ? EMPTY : pushenv(e, capture, x)
    return @evaluate(e, id, parent, sub, n)
end
# Check every domain under the accumulated substitution, without allocating
# the intervening Pi closures. The caller's argument scope is kept separate.
function followpis(e, r, n, x, i, base, env, sub, check)
    capture = Env(r.c)
    while true
        tick!(e)
        capture = isclosed(n) ? EMPTY : pushenv(e, capture, x)
        dom = @evaluate(e, n.a, capture, r.d)
        body = @inbounds e.nodes[n.b]
        x = @spinearg(e, e.exprstack[i], env, sub, check, dom, body)
        i -= 1
        if i == base || body.tag != Pi
            return finishpi(e, n.b, capture, r.d, x, body), i
        end
        n = body
    end
    return
end
@cycleinline function consumeargs(e, t, i, base, env, sub, check)
    while i > base
        p = @topi(e, t)
        r = rec(e, p)
        body = @inbounds e.nodes[r.a]
        x = @spinearg(e, e.exprstack[i], env, sub, check, Value(r.b), body)
        i -= 1
        if i > base && fusible(e, p, x, r, body)
            t, i = followpis(e, r, body, x, i, base, env, sub, check)
        else
            t = @instpi(e, p, x)
        end
    end
    return t
end
# Stop at a shared partial application and reuse its checked type. Saturated
# lengths stay iterative, so the additional recursion is bounded per spine.
@inline function collectargs!(e::ExportEnv, id::Int32)
    n = @inbounds e.nodes[id]
    while n.tag == App
        pushstack!(e, Val(:exprstack), n.b)
        id = n.a
        n = @inbounds e.nodes[id]
        if usecount(n) >= 2 && shortspinelength(n) < SPINE_LIMIT
            break
        end
    end
    return id, n
end
function inferspine(e::ExportEnv, id::Int32, env::Env, sub::Int32, check::Bool)::Value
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
@cycleinline function infernode(e::ExportEnv, id::Int32, n::Node, env::Env, sub::Int32, check::Bool)::Value
    tick!(e)
    if n.tag == App
        return inferspine(e, id, env, sub, check)
    end
    if n.tag == Lam
        return inferlambda(e, id, n, env, sub, check)
    end
    if n.tag == Pi
        return inferpi(e, n, env, sub, check)
    end
    if n.tag == LetTerm
        return inferlet(e, n, env, sub, check)
    end
    return infernoncompound(e, n, env, sub, check)
end
# Projections, annotations and leaves.
function infernoncompound(e::ExportEnv, n::Node, env::Env, sub::Int32, check::Bool)::Value
    if n.tag == Proj
        if check
            infer(e, n.c, env, sub, true)
        end
        return projtype(e, n.a, n.b, @evaluate(e, n.c, env, sub))
    end
    if n.tag == Annot
        return infer(e, n.a, env, sub, check)
    end
    return inferleaf(e, n, sub, check)
end
@cycleinline function inferopenmiss(
        e::ExportEnv,
        id::Int32,
        n::Node,
        env::Env,
        sub::Int32,
        check::Bool,
        key::UInt64,
        h::UInt64,
    )::Value
    v = alphaactive(e) ? inferopenalpha(e, id, n, env, sub, check) : @infernode(e, id, n, env, sub, check)
    scopeput!(e.tables.inferagrees, key, h, UInt64(word(env)) << 32 | word(v))
    return v
end

# As in `evalopen`, a scope that agrees with the last one on every slot
# the application reads has the same type.
function inferopen(e::ExportEnv, id::Int32, n::Node, env::Env, sub::Int32, check::Bool)::Value
    if isempty(env)
        reject("free de Bruijn index")
    end
    key = nodeword(id, infersub(e, n, sub, check)) | (UInt64(check) << 63)
    h = scopehash(key)
    last = memoget(e.tables.inferagrees, key, h)
    if !iszero(last)
        previous = Env(last >> 32)
        if previous == env
            return Value(last % UInt32)
        end
        if readsagree(e, previous, env, id, n)
            return Value(last % UInt32)
        end
    end
    return @inferopenmiss(e, id, n, env, sub, check, key, h)
end

# Try an exact prior judgment before repeating inference in a shifted scope.
@noinline function inferopenalpha(e::ExportEnv, id::Int32, n::Node, env::Env, sub::Int32, check::Bool)::Value
    known, key, slot = alphalookup(e, id, env, infersub(e, n, sub, check), check ? ALPHA_CHECK : ALPHA_INFER)
    if !(isnone(known))
        return known
    end
    value = @infernode(e, id, n, env, sub, check)
    return alpharemember!(e, key, slot, id, env, value)
end
function infer(e::ExportEnv, id::Integer, s::Scope, check::Bool = true)
    return infer(e, Int32(id), s.env, s.sub, check)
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
    return decline("inference of $(n.tag)")
end
function naturals(e::ExportEnv)::Value
    if !(first(e.nat) != 0)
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

# A local standing for a binder of type `dom` at the current depth. Sibling
# scopes reuse it; nested scopes have a different depth.
function binderlocal(e::ExportEnv, dom::Value)::Value
    depth = e.depth
    # A bounded last-domain window accelerates, but never replaces, interning.
    if depth < LOCAL_HISTORY
        last = @inbounds e.store.localhistory[depth + 1]
        if last >> 32 == word(dom)
            return Value(last % UInt32)
        end
    end
    key = LocalKey(depth, dom)
    h = keyhash(key)
    known = getvalue(e, Val(:locals), key, h)
    v = isnone(known) ? putvalue!(e, Val(:locals), key, h, mkvar(e, depth, dom)) : known
    if depth < LOCAL_HISTORY
        @inbounds e.store.localhistory[depth + 1] = nodeword(ordinal(dom), ordinal(v))
    end
    return v
end
function underbinder(e::ExportEnv, body::Int32, env::Env, sub::Int32, dom::Value, check::Bool)::Value
    x = readszero(@inbounds e.nodes[body]) ? binderlocal(e, dom) : UNUSED
    return inferboundbody(e, body, env, sub, x, check)
end

# A failed check abandons the declaration and a failed probe restores the
# depth, so the depth needs no exception handler here.
function inferboundbody(e::ExportEnv, body::Int32, env::Env, sub::Int32, x::Value, check::Bool)::Value
    e.depth += 1
    t = infer(e, body, pushenv(e, env, x), sub, check)
    e.depth -= 1
    return t
end
function inferlambda(e::ExportEnv, id::Int32, n::Node, env::Env, sub::Int32, check::Bool)::Value
    if check
        sortof(e, n.a, env, sub, true)
    end
    dom = @evaluate(e, n.a, env, sub)
    if check
        underbinder(e, n.b, env, sub, dom, true)
    end
    return mkbinder(e, true, true, n.b, dom, trim(e, env, id), sub)
end
function inferpi(e::ExportEnv, n::Node, env::Env, sub::Int32, check::Bool)::Value
    s1 = sortof(e, n.a, env, sub, check)
    dom = readszero(@inbounds e.nodes[n.b]) ? @evaluate(e, n.a, env, sub) : UNUSED
    s2 = @ensuresort(e, underbinder(e, n.b, env, sub, dom, check))
    return mksort(e, universe!(e.universes, LIMax, s1, s2))
end
function inferlet(e::ExportEnv, n::Node, env::Env, sub::Int32, check::Bool)::Value
    if check
        sortof(e, n.a, env, sub, true)
        if !(@defeq(e, infer(e, n.b, env, sub, true), @evaluate(e, n.a, env, sub)))
            reject("let value type mismatch")
        end
    end
    value = readszero(@inbounds e.nodes[n.c]) ? @evaluate(e, n.b, env, sub) : UNUSED
    return infer(e, n.c, pushenv(e, env, value), sub, check)
end
# Check the lambda under a generic local before specializing the inferred type.
function inferredex(e::ExportEnv, id::Int32, n::Node, env::Env, sub::Int32, arg::Int32)::Value
    tick!(e)
    sortof(e, n.a, env, sub, true)
    dom = @evaluate(e, n.a, env, sub)
    reads = readszero(@inbounds e.nodes[n.b])
    localvar = reads ? binderlocal(e, dom) : UNUSED
    bodytype = inferboundbody(e, n.b, env, sub, localvar, true)
    if !(@defeq(e, infer(e, arg, env, sub, true), dom))
        mismatch(arg)
    end
    if !(isopen(e, bodytype))
        return bodytype
    end
    if bodytype == localvar
        return @evaluate(e, arg, env, sub)
    end
    p = mkbinder(e, true, true, n.b, dom, trim(e, env, id), sub)
    return @instpi(e, p, reads ? @evaluate(e, arg, env, sub) : UNUSED)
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
    n = @inbounds e.nodes[id]
    while lambdaagainstpi(e, n, want)
        tick!(e)
        sortof(e, n.a, env, sub, true)
        dom = @evaluate(e, n.a, env, sub)
        wd = binderdom(e, want)
        if !(dom == wd || @defeq(e, dom, wd))
            return false
        end
        reads = readszero(@inbounds e.nodes[n.b])
        x = (reads || readszero(@inbounds e.nodes[binderbody(e, want)])) ? binderlocal(e, dom) : UNUSED
        e.depth += 1
        env = pushenv(e, env, reads ? x : UNUSED)
        want = @instpi(e, want, x)
        id = n.b
        n = @inbounds e.nodes[id]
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
    return sortof(e, Int32(id), s.env, s.sub, check)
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
# Sorts, literals, delayed values and projections.
function othervaluetype(e::ExportEnv, v::Value, k::UInt8)::Value
    if k in (KSORT, KNAT, KBIGNAT, KSTR)
        return leaftype(e, v, k)
    end
    if k == KDELAYED
        return valuetype(e, @force(e, v))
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
    r = rec(e, v)
    t = valuetype(e, Value(r.a))
    args = e.store.args
    for j in 1:(r.c)
        p = @topi(e, t)
        @inbounds arg = args[r.b + j]
        t = @instpi(e, p, arg)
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
    dom = @force(e, Value(r.b))
    if !(r.pi)
        return mkbinder(e, true, true, r.a, dom, Env(r.c), r.d)
    end
    s1 = @ensuresort(e, valuetype(e, dom))
    x = binderlocal(e, dom)
    e.depth += 1
    s2 = @ensuresort(e, valuetype(e, enter(e, b, x)))
    e.depth -= 1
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
    return fieldtype(e, r, name, index, source, isprop(e, ty))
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
    if st.indexed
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
        reads = readszero(e.nodes[binderbody(e, p)])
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
