# The immutable Lean snapshot includes the metavariable context and the goal
# stack. Backtracking discards a branch, including any unification assignments.
struct ProofState
    env::Environment
    pending::Int
end

function proofstep(env::Environment, op, arg)
    next, reply = frontend(env, "proof", op, arg, nothing)
    return ProofState(next, parse(Int, String(reply)))
end

# Ask the discrimination tree for matching rules, with locals last and higher
# priorities later. The saved snapshot owns the fresh universes for those rules.
function instancerules(state)
    env, reply = frontend(state.env, "proof", "instances", "", nothing)
    count, key = split(String(reply), '\n'; limit = 2)
    return env, parse(Int, count), String(key)
end

function trycandidate(env, index)
    try
        return proofstep(env, "candidate", string(index))
    catch err
        if !(err isa ElaborationError)
            rethrow()
        end
        return nothing
    end
end

# A goal stops being an ancestor once its premises have been solved. Sibling
# goals can require exactly the same instance. Keep choice points live across
# siblings because unifying one premise can constrain another.
struct InstancePath
    key::String
    siblings::Int
    parent::Union{Nothing, InstancePath}
end

function isrecursive(path, key)
    while !isnothing(path)
        if path.key == key
            return true
        end
        path = path.parent
    end
    return false
end

function searchinstances(state, floor, path, fuel)
    if state.pending <= floor
        return state
    end
    while (!isnothing(path) && state.pending <= path.siblings)
        path = path.parent
    end
    env, count, key = instancerules(state)
    if isrecursive(path, key)
        return nothing
    end
    next = InstancePath(key, state.pending - 1, path)
    return searchrules(env, count, floor, next, fuel)
end

function searchrules(env, count, floor, path, fuel)
    for index in (count - 1):-1:0
        if fuel[] == 0
            throw(ElaborationError("instance search exceeded its candidate budget"))
        end
        fuel[] -= 1
        branch = trycandidate(env, index)
        if !isnothing(branch)
            solved = searchinstances(branch, floor, path, fuel)
            if !isnothing(solved)
                return solved
            end
        end
    end
    return nothing
end

function solveinstance(state)
    solved = searchinstances(state, state.pending - 1, nothing, Ref(512))
    if isnothing(solved)
        throw(ElaborationError("no applicable instance for the current goal"))
    end
    return solved
end

"""
    Lean.synthesize(env, name, target) -> Lean.Environment

Search for a class dictionary in Julia and add the checked definition to a
new environment. Supply a fully determined class type, e.g. "Inhabited Nat".
"""
function synthesize(env::Environment, decl::AbstractString, target::AbstractString)
    return prove(env, decl, target, "infer_instance")
end
