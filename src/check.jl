function checkgroup!(env, kind, data)
    if unsafedecl(kind, data)
        return deferunsafe!(env, data)
    end
    checkdecl!(env, kind, data)
    return matchprimitive!(env, kind, data)
end

function checkedexport(io::IO)
    checked = Ref(0)
    env = readexport(io) do state, kind, data
        checkgroup!(state, kind, data)
        return checked[] += 1
    end
    return env, checked[]
end

"""
    check(io::IO) -> Int
    check(path::AbstractString) -> Int

Verify a Lean export in NDJSON format and return the number of declaration
groups checked. Each call starts with a fresh kernel environment. An input stream
is read from its current position and left open.

Invalid or unsupported exports throw a [`Verdict`](@ref).
"""
function check(io::IO)
    return onlargestack(() -> last(checkedexport(io)))
end

function check(path::AbstractString)
    return open(check, path)
end

function checkargs(args)
    return if isempty(args)
        check(stdin)
    elseif length(args) == 1
        check(only(args))
    else
        throw(ArgumentError("usage: check.jl [export.ndjson]"))
    end
end

# CLI exit codes distinguish rejected exports from unexpected internal errors.
function main(args)
    try
        checkargs(args)
        return 0
    catch err
        if err isa Verdict
            showerror(stderr, err)
            println(stderr)
            return err.code
        end
        Base.showerror(stderr, err, catch_backtrace())
        println(stderr)
        return 3
    end
end
