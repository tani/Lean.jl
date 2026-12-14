module Lean

using Libdl: Libdl
using TOML: TOML
using SHA: sha256

export check, Verdict, @lean_str

"""
    Verdict <: Exception

A kernel verdict thrown by [`check`](@ref). Code `1` means the export was
rejected and code `2` means a feature was unsupported or a resource limit
was reached. The `message` field describes the cause.
"""
struct Verdict <: Exception
    code::Int
    message::String
end

function Base.showerror(io::IO, err::Verdict)
    return print(io, err.message)
end
function reject(message)
    return throw(Verdict(1, message))
end
function decline(message)
    return throw(Verdict(2, message))
end

include("cycleinline.jl")
include("levels.jl")
include("reserve.jl")
include("values.jl")
include("tables.jl")
include("names.jl")
include("environment.jl")
include("alpha.jl")
include("json_reader.jl")
include("ndjson.jl")
include("fastrecords.jl")
include("inlined.jl")
include("evaluate.jl")
include("reduce.jl")
include("infer.jl")
include("convert.jl")
include("declarations.jl")
include("inductive.jl")
include("nested.jl")
include("quotient.jl")
include("numerals.jl")
include("fuel_recursion.jl")
include("primitive_signatures.jl")
include("check.jl")
include("project.jl")
include("native.jl")
include("frontend.jl")
include("instances.jl")
include("tactics.jl")
include("session.jl")
include("workload.jl")

end # module Lean
