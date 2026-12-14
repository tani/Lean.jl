# Run with a local, trusted Git checkout and a named root library.
# Each timed run starts with a new source tree. Preparation is reported separately.
using Lean

function artifacts(dir)
    files = String[]
    for (path, _, names) in walkdir(joinpath(dir, ".lake", "build"))
        append!(files, joinpath.(path, names))
    end
    modules = sort!([relpath(f, dir) for f in files if endswith(f, ".olean")])
    if isempty(modules)
        error("no oleans in the default build directory")
    end
    return modules, count(endswith(".c"), files), sum(filesize, files)
end

function measure(dir, target, check_only)
    project = Lean.Project(dir)
    if ispath(joinpath(dir, ".lake"))
        error("expected a fresh source tree")
    end
    elapsed = @elapsed Lean.build(project, target; check_only)
    modules, c_files, bytes = artifacts(dir)
    println((; check_only, seconds = elapsed, modules = length(modules), c_files, bytes))
    return modules
end

function compare(repo, target, pairs)
    rev = readchomp(`git -C $repo rev-parse HEAD`)
    setup = @elapsed Lean.checkbuildcmd(Lean.Project(repo), (target,), "roots")
    println((; rev, target, setup))
    for i in 1:pairs
        results = map((iseven(i), isodd(i))) do check_only
            mktempdir() do dir
                run(pipeline(`git -C $repo archive $rev`, `tar -x -C $dir`))
                measure(dir, target, check_only)
            end
        end
        if first(results) != last(results)
            error("the two builds produced different module sets")
        end
    end
    return
end

if !(length(ARGS) in (2, 3))
    error("usage: julia --project=. bench/checkbuild.jl REPO LIBRARY [PAIRS]")
end
compare(ARGS[1], ARGS[2], length(ARGS) == 3 ? parse(Int, ARGS[3]) : 1)
