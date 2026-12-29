# The expected recursor of a family and its computation rules, matched against exported syntax. The
# expected terms are the ones the kernel generates from the checked family and constructor types, so they
# are well typed, and syntax equal to them needs no inference or comparison of values. A failed match
# decides nothing: the caller then checks the values.

# A map of de Bruijn indices from a source term to a target context: indices below `keep` stay, indices
# below `outer` move up by `inner`, and the rest move up by `past`.
struct Lift
    keep::Int
    outer::Int
    inner::Int
    past::Int
end
const SAME = Lift(SUPPORT_SATURATED - 1, SUPPORT_SATURATED - 1, 0, 0)
under(l::Lift) = Lift(l.keep + 1, l.outer + 1, l.inner, l.past)
movedindex(l::Lift, i::Integer) = i + (i < l.keep ? 0 : i < l.outer ? l.inner : l.past)

# Shared syntax is walked as a tree. A larger walk is left to the check of values.
const MATCH_FUEL = 1 << 20

struct RecursorSyntax
    np::Int
    ni::Int
    family::Int32
    # Level lists of the family and of the recursor, at their own parameters.
    levels::Int32
    reclevels::Int32
    familyty::Int32
    rid::Int32
    ctors::Vector{Constructor}
    fuel::Base.RefValue{Int}
end

function recursorsyntax(e, f, c, rid, rd)
    levels = f.lvls
    rp, fp = declparams(e, rd), declparams(e, f.decl)
    reclevels = rp == fp ? levels : levelsid(e, paramlevels(e, rp))
    fuel = Ref(MATCH_FUEL)
    return RecursorSyntax(Int(f.np), Int(f.ni), f.id, levels, reclevels, f.decl.ty, rid, c.ctorinfo, fuel)
end

# Whether `target` is `source` with its indices moved by `lift`.
function lifted(e, x::RecursorSyntax, target::Int32, source::Int32, lift::Lift)::Bool
    n = termnode(e, source)
    if target == source && nodesupport(n) <= min(lift.keep, SUPPORT_SATURATED - 1)
        return true
    end
    tag = n.tag
    if tag == Bound
        m = termnode(e, target)
        return m.tag == Bound && m.a == movedindex(lift, n.a)
    elseif tag == ConstTerm || tag == SortTerm
        m = termnode(e, target)
        return m.tag == tag && m.a == n.a && m.b == n.b
    end
    return liftednode(e, x, target, source, lift)
end

function liftednode(e, x, target::Int32, source::Int32, lift::Lift)::Bool
    n, m = termnode(e, source), termnode(e, target)
    while (n.tag == App && m.tag == App)
        x.fuel[] -= 1
        if x.fuel[] < 0 || !lifted(e, x, m.b, n.b, lift)
            return false
        end
        n, m = termnode(e, n.a), termnode(e, m.a)
    end
    x.fuel[] -= 1
    if x.fuel[] < 0
        return false
    end
    if n.tag == Bound
        return m.tag == Bound && m.a == movedindex(lift, n.a)
    elseif n.tag == Pi || n.tag == Lam
        return m.tag == n.tag && lifted(e, x, m.a, n.a, lift) && lifted(e, x, m.b, n.b, under(lift))
    end
    return (n.tag == ConstTerm || n.tag == SortTerm) && m.tag == n.tag && m.a == n.a && m.b == n.b
end

# Whether two closed terms are syntactically equal, with shared nodes accepted at once.
function sameclosed(e, a::Int32, b::Int32, budget)::Bool
    if a == b
        return true
    end
    budget[] -= 1
    n, m = termnode(e, a), termnode(e, b)
    if budget[] < 0 || n.tag != m.tag
        return false
    end
    tag = n.tag
    if tag == Bound
        return n.a == m.a
    elseif tag == ConstTerm || tag == SortTerm
        return n.a == m.a && n.b == m.b
    elseif tag == App || tag == Pi || tag == Lam
        return sameclosed(e, n.a, m.a, budget) && sameclosed(e, n.b, m.b, budget)
    end
    return false
end

# `C a₁ … aₙ` unfolds to `a₁` when `C` is defined as `λ x₁ … xₙ, x₁`, as `outParam` and `optParam` are.
# The kernel drops such annotations from the binder types of a recursor.
function unannotated(e, t::Int32)::Int32
    return while true
        head, first, count = t, Int32(0), 0
        while (n = termnode(e, head)).tag == App
            head, first, count = n.a, n.b, count + 1
        end
        if !(count > 0 && n.tag == ConstTerm && selectsfirst(e, n.a, count))
            return t
        end
        t = first
    end
end

function selectsfirst(e, id::Int32, count::Int)::Bool
    decl = get(e.declarations, id, nothing)
    if isnothing(decl) || decl.body == 0
        return false
    end
    body = decl.body
    for _ in 1:count
        n = termnode(e, body)
        if n.tag != Lam
            return false
        end
        body = n.b
    end
    return isbound(e, body, count - 1)
end

# Whether a binder domain is the domain `source`, with or without its annotations.
function domainmatches(e, x, target::Int32, source::Int32, lift::Lift)::Bool
    if lifted(e, x, target, source, lift)
        return true
    end
    plain = unannotated(e, source)
    return plain != source && lifted(e, x, target, plain, lift)
end

# The domain and body of `t` if it is a binder of kind `tag`.
function binderparts(e, t::Int32, tag::TermTag)
    n = termnode(e, t)
    return n.tag == tag ? (n.a, n.b) : nothing
end

# Match `count` binders of kind `tag` at `t` against the Pi domains of `source`. Returns the two bodies
# and the map that applies below those binders.
function matchbinders(e, x, tag::TermTag, t::Int32, source::Int32, count::Int, lift::Lift)
    for _ in 1:count
        a, b = binderparts(e, t, tag), binderparts(e, source, Pi)
        if isnothing(a) || isnothing(b) || !domainmatches(e, x, a[1], b[1], lift)
            return nothing
        end
        t, source, lift = a[2], b[2], under(lift)
    end
    return t, source, lift
end

isbound(e, t::Int32, i::Int) = (n = termnode(e, t); n.tag == Bound && n.a == i)
function isconstant(e, t::Int32, id::Int32, levels::Int32)
    n = termnode(e, t)
    return n.tag == ConstTerm && n.a == id && n.b == levels
end

# Strip `count` applications off `t`, testing each argument with its position. Returns the head, or zero.
function matchargs(ok::F, e, t::Int32, count::Int)::Int32 where {F}
    for j in (count - 1):-1:0
        n = termnode(e, t)
        if n.tag != App || !ok(j, n.b)
            return Int32(0)
        end
        t = n.a
    end
    return t
end

# The argument `k` places before the last one of an application spine already matched.
function argumentfromend(e, t::Int32, k::Int)::Int32
    for _ in 1:k
        t = termnode(e, t).a
    end
    return termnode(e, t).b
end

# The family applied to its parameters and any indices, `depth` binders below the parameters.
function familyinstance(e, x, t::Int32, depth::Int)::Bool
    head = matchargs(e, t, x.np + x.ni) do j, a
        return j >= x.np || isbound(e, a, x.np + depth - 1 - j)
    end
    return head != 0 && isconstant(e, head, x.family, x.levels)
end

# The family applied to its parameters and index variables, with `gap` binders between the two.
function genericfamily(e, x, t::Int32, gap::Int)::Bool
    head = matchargs(e, t, x.np + x.ni) do j, a
        return isbound(e, a, x.np + x.ni - 1 - j + (j < x.np ? gap : 0))
    end
    return head != 0 && isconstant(e, head, x.family, x.levels)
end

function rectypematches(e, x::RecursorSyntax, rty::Int32, level::Int32)::Bool
    params = matchbinders(e, x, Pi, rty, x.familyty, x.np, SAME)
    if isnothing(params)
        return false
    end
    t, indices, _ = params
    motive = binderparts(e, t, Pi)
    if isnothing(motive) || !motivematches(e, x, motive[1], indices, level)
        return false
    end
    t = motive[2]
    for i in 0:(length(x.ctors) - 1)
        minor = binderparts(e, t, Pi)
        if isnothing(minor) || !minormatches(e, x, minor[1], i)
            return false
        end
        t = minor[2]
    end
    return resultmatches(e, x, t, indices)
end

# `Π indices (t : family params indices), Sort level`
function motivematches(e, x, t::Int32, indices::Int32, level::Int32)::Bool
    body = matchbinders(e, x, Pi, t, indices, x.ni, SAME)
    if isnothing(body)
        return false
    end
    major = binderparts(e, body[1], Pi)
    if isnothing(major) || !genericfamily(e, x, major[1], 0)
        return false
    end
    n = termnode(e, major[2])
    return n.tag == SortTerm && n.a == level
end

# `Π indices (t : family params indices), motive indices t`
function resultmatches(e, x, t::Int32, indices::Int32)::Bool
    nminors = length(x.ctors)
    body = matchbinders(e, x, Pi, t, indices, x.ni, Lift(0, 0, 0, 1 + nminors))
    if isnothing(body)
        return false
    end
    major = binderparts(e, body[1], Pi)
    if isnothing(major) || !genericfamily(e, x, major[1], 1 + nminors)
        return false
    end
    head = matchargs(e, major[2], x.ni + 1) do j, a
        return isbound(e, a, x.ni - j)
    end
    return head != 0 && isbound(e, head, x.ni + 1 + nminors)
end

# Match the field binders of constructor `ctor` under `past` binders that follow the parameters.
function matchfields(e, x, tag::TermTag, t::Int32, ctor::Constructor, past::Int)
    if length(ctor.domains) != length(ctor.fields)
        return nothing
    end
    lift = Lift(0, 0, 0, past)
    for domain in ctor.domains
        b = binderparts(e, t, tag)
        if isnothing(b) || !domainmatches(e, x, b[1], domain, lift)
            return nothing
        end
        t, lift = b[2], under(lift)
    end
    return t
end

# A recursive field is one of the constructor's fields; -1 matches no variable.
function fieldposition(ctor::Constructor, field::Value)::Int
    i = findfirst(==(field), ctor.fields)
    return isnothing(i) ? -1 : i - 1
end

# The minor premise of constructor `i`: its fields, one hypothesis for each recursive field, and the
# motive at the constructor.
function minormatches(e, x, t::Int32, i::Int)::Bool
    ctor = x.ctors[i + 1]
    t = matchfields(e, x, Pi, t, ctor, 1 + i)
    if isnothing(t)
        return false
    end
    for (h, (field, binders, _)) in enumerate(ctor.recursive)
        hypothesis = binderparts(e, t, Pi)
        r = fieldposition(ctor, field)
        if isnothing(hypothesis) || !hypothesismatches(e, x, hypothesis[1], ctor, r, length(binders), h - 1, i)
            return false
        end
        t = hypothesis[2]
    end
    return conclusionmatches(e, x, t, ctor, i)
end

# `Π xs, motive indices (field xs)` for field `r`, after `h` earlier hypotheses of minor premise `i`.
function hypothesismatches(e, x, t::Int32, ctor, r::Int, nb::Int, h::Int, i::Int)::Bool
    nf = length(ctor.fields)
    lift = Lift(0, r, h + nf - r, h + nf - r + 1 + i)
    body = matchbinders(e, x, Pi, t, ctor.domains[r + 1], nb, lift)
    if isnothing(body) || !familyinstance(e, x, body[2], r + nb)
        return false
    end
    target, source, below = body
    head = matchargs(e, target, x.ni + 1) do j, a
        if j == x.ni
            return fieldapplication(e, a, nb + h + nf - 1 - r, nb)
        end
        return lifted(e, x, a, argumentfromend(e, source, x.ni - 1 - j), below)
    end
    return head != 0 && isbound(e, head, nb + h + nf + i)
end

# The field at index `field` applied to the `nb` innermost variables.
function fieldapplication(e, t::Int32, field::Int, nb::Int)::Bool
    head = matchargs(e, t, nb) do j, a
        return isbound(e, a, nb - 1 - j)
    end
    return head != 0 && isbound(e, head, field)
end

# `motive indices (ctor params fields)`, below the fields and hypotheses of minor premise `i`.
function conclusionmatches(e, x, t::Int32, ctor, i::Int)::Bool
    nf, nr = length(ctor.fields), length(ctor.recursive)
    if !familyinstance(e, x, ctor.result, nf)
        return false
    end
    lift = Lift(0, nf, nr, nr + 1 + i)
    head = matchargs(e, t, x.ni + 1) do j, a
        if j == x.ni
            return ctorapplication(e, x, a, ctor, nr, i)
        end
        return lifted(e, x, a, argumentfromend(e, ctor.result, x.ni - 1 - j), lift)
    end
    return head != 0 && isbound(e, head, nr + nf + i)
end

function ctorapplication(e, x, t::Int32, ctor, nr::Int, i::Int)::Bool
    nf = length(ctor.fields)
    head = matchargs(e, t, x.np + nf) do j, a
        return isbound(e, a, j < x.np ? nr + nf + i + x.np - j : nr + nf - 1 - (j - x.np))
    end
    return head != 0 && isconstant(e, head, ctor.id, x.levels)
end

# `λ params motive minors fields, minor fields calls`, with the domains of the matched recursor type.
function rulematches(e, x::RecursorSyntax, rhs::Int32, rty::Int32, i::Int)::Bool
    ctor = x.ctors[i + 1]
    nminors = length(x.ctors)
    prefix = matchbinders(e, x, Lam, rhs, rty, x.np + 1 + nminors, SAME)
    if isnothing(prefix)
        return false
    end
    t = matchfields(e, x, Lam, prefix[1], ctor, 1 + nminors)
    if isnothing(t)
        return false
    end
    nf = length(ctor.fields)
    head = matchargs(e, t, nf + length(ctor.recursive)) do j, a
        return j < nf ? isbound(e, a, nf - 1 - j) : callmatches(e, x, a, ctor, ctor.recursive[j - nf + 1])
    end
    return head != 0 && isbound(e, head, nf + nminors - 1 - i)
end

function callmatches(e, x, t::Int32, ctor, recursive)::Bool
    field, binders, _ = recursive
    return callmatches(e, x, t, ctor, fieldposition(ctor, field), length(binders))
end

# `λ xs, rec params motive minors indices (field xs)` for field `r`.
function callmatches(e, x, t::Int32, ctor, r::Int, nb::Int)::Bool
    nf, nprefix = length(ctor.fields), x.np + 1 + length(x.ctors)
    lift = Lift(0, r, nf - r, nf - r + 1 + length(x.ctors))
    body = matchbinders(e, x, Lam, t, ctor.domains[r + 1], nb, lift)
    if isnothing(body) || !familyinstance(e, x, body[2], r + nb)
        return false
    end
    target, source, below = body
    head = matchargs(e, target, nprefix + x.ni + 1) do j, a
        if j < nprefix
            return isbound(e, a, nb + nf + nprefix - 1 - j)
        elseif j < nprefix + x.ni
            return lifted(e, x, a, argumentfromend(e, source, nprefix + x.ni - 1 - j), below)
        end
        return fieldapplication(e, a, nb + nf - 1 - r, nb)
    end
    return head != 0 && isconstant(e, head, x.rid, x.reclevels)
end
