# Measure edit latency, excluding project setup, imports into the resident
# environment and one warm-up per path. Every path must compute the new value.
using Lean

function benchmarkproject(dir)
    write(
        joinpath(dir, "lakefile.toml"), """
        name = "demo"
        defaultTargets = ["Demo"]
        [[lean_lib]]
        name = "Demo"
        """
    )
    write(joinpath(dir, "Demo.lean"), "def offset : Nat := 10\n")
    return Lean.build(; dir)
end

function document(revision)
    proofs = join("theorem proof$i (n : Nat) : n + 0 = n := by simp\n" for i in 1:25)
    return proofs * "def value := offset + $revision\n#eval value\n"
end

function sample!(times, run, revision)
    output = IOBuffer()
    source = document(revision)
    elapsed = @elapsed run(source, output)
    if strip(String(take!(output))) != string(revision + 10)
        error("wrong result on revision $revision")
    end
    if revision > 0
        push!(times, elapsed * 1000)
    end
    return
end

function benchmark(p)
    setup = @elapsed base = Lean.Environment(p, "Demo")
    session = Lean.Session(base)
    runners = (
        (src, out) -> Lean.elaborate(p, "import Demo\n" * src; stdout = out),
        (src, out) -> Lean.elaborate(base, src; stdout = out),
        (src, out) -> Lean.update!(session, "Example.lean", src; stdout = out),
    )
    times = [Float64[] for _ in runners]
    for revision in 0:9, j in eachindex(runners)
        i = mod1(j + revision, length(runners))
        sample!(times[i], runners[i], revision)
    end
    println("Resident environment setup (s): ", setup)
    for (label, samples) in zip(("Lake subprocess", "Resident", "Incremental"), times)
        println(label, " median (ms): ", sort(samples)[5], " samples: ", samples)
    end
    return println(Lean.profile(session))
end

mktempdir(dir -> benchmark(benchmarkproject(dir)))
