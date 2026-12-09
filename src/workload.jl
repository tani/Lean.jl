# Ahead-of-time compilation. Checking the bundled exports while the package
# image is generated compiles the checker's methods into that image, so a
# checking process starts with native code instead of compiling on demand.

const WORKLOAD_DIR = joinpath(dirname(@__DIR__), "test", "fixtures")
const WORKLOAD = joinpath.(
    WORKLOAD_DIR,
    (
        "indexed-alias.ndjson",
        "list-rules.ndjson",
        "mutual-tree.ndjson",
        "nat-add-ble.ndjson",
        "param-tree.ndjson",
        "quot-lift-reduction.ndjson",
    ),
)
foreach(include_dependency, WORKLOAD)
include_dependency(joinpath(@__DIR__, "primitive_signatures.toml"))

function runworkload()
    for file in WORKLOAD
        if !(main([file]) == 0)
            error("precompile workload failed: $file")
        end
    end
end
if ccall(:jl_generating_output, Cint, ()) == 1
    runworkload()
    # The fixture runs do not cover the successor-stopping WHNF specialization.
    precompile(whnfloop, (ExportEnv, Value, Val{true}))
end
