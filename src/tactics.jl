# Only fixed instruction codes enter the compiler. Identifiers are always data.
const TACTIC_OPS = ("intro", "exact", "apply", "assumption", "rfl", "constructor", "infer_instance")
const TACTIC_SHAPES = Dict{Tuple, Int}()
const TACTIC_LOCK = ReentrantLock()

function instruction!(ops, operands, line)
    words = split(line)
    code = findfirst(==(first(words)), TACTIC_OPS)
    if isnothing(code)
        throw(ArgumentError("unsupported tactic: $(first(words))"))
    end
    args = words[2:end]
    foreach(nameparts, args)
    if code == 1 && !isempty(args)
        append!(ops, fill(UInt8(code), length(args)))
        append!(operands, args)
        return
    end
    if length(args) != (code <= 3 ? 1 : 0)
        throw(ArgumentError("wrong number of operands: $line"))
    end
    push!(ops, UInt8(code))
    push!(operands, isempty(args) ? "" : only(args))
    return
end

function parsetactics(source)
    ops = UInt8[]
    operands = String[]
    for line in eachsplit(source, (';', '\n'))
        if !isempty(strip(line))
            instruction!(ops, operands, line)
        end
    end
    return ops, operands
end

# A top-level choice tries complete blocks from the same saved proof state.
# Parse every arm before starting so unsupported instructions cannot hide.
function proofblocks(source)
    parts = split(source, '|')
    if length(parts) == 1
        return [parsetactics(source)]
    end
    if strip(first(parts)) != "first" || any(isempty ∘ strip, parts[2:end])
        throw(ArgumentError("expected first | script | script"))
    end
    return map(parsetactics, parts[2:end])
end

function interpretproof(state, ops, operands)
    for (code, arg) in zip(ops, operands)
        op = TACTIC_OPS[code]
        state = op == "infer_instance" ? solveinstance(state) : proofstep(state.env, op, arg)
    end
    return state
end

# Specialize straight-line blocks on opcode tuples. The generated Julia method
# has no bytecode dispatch, parser, eval, or runtime lookup of tactic names.
@generated function compiledproof(state, ::Val{ops}, operands) where {ops}
    block = Expr(:block)
    for (i, code) in enumerate(ops)
        op = TACTIC_OPS[code]
        if op == "infer_instance"
            push!(block.args, :(state = solveinstance(state)))
        else
            push!(block.args, :(state = proofstep(state.env, $op, operands[$i])))
        end
    end
    push!(block.args, :(return state))
    return block
end

# Bound the number and size of specializations for one-off project builds.
function hotproof(ops)
    if length(ops) > 32
        return false
    end
    return lock(TACTIC_LOCK) do
        key = Tuple(ops)
        hits = get(TACTIC_SHAPES, key, 0)
        if hits == 0 && length(TACTIC_SHAPES) >= 128
            return false
        end
        TACTIC_SHAPES[key] = min(hits + 1, 3)
        return hits >= 2
    end
end

function executeproof(start, blocks)
    for (i, (ops, operands)) in enumerate(blocks)
        try
            result = if hotproof(ops)
                compiledproof(start, Val(Tuple(ops)), operands)
            else
                interpretproof(start, ops, operands)
            end
            if result.pending == 0 || i == length(blocks)
                return result
            end
        catch ex
            if !(ex isa ElaborationError) || i == length(blocks)
                rethrow()
            end
        end
    end
    throw(ArgumentError("expected a proof script"))
end

"""
    Lean.prove(env, name, target, script) -> Lean.Environment

Execute a sequence of tactics in Julia on a fully determined Lean type.
Separate instructions with newlines or semicolons. Supported instructions are
`intro`, `exact`, `apply`, `constructor`, `rfl`, `assumption` and `infer_instance`.
Use `first | script | script` to try complete alternatives. Operands are
local or fully qualified names. The original environment is
unchanged. A new environment is returned only after Julia kernel verification.
"""
function prove(env::Environment, decl::AbstractString, target::AbstractString, script::AbstractString)
    nameparts(decl)
    blocks = proofblocks(script)
    result = executeproof(proofstep(env, "goal", target), blocks)
    next, _ = frontend(result.env, "proof", "finish", decl, nothing)
    check(next, decl)
    return next
end
