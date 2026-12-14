# Run separately so that using or testing the standalone checker never requires a toolchain.
using Lean, Test

const DEMO_CONFIG = """
name = "demo"
defaultTargets = ["hello"]
[[lean_lib]]
name = "Demo"
[[lean_exe]]
name = "hello"
root = "Main"
"""

function writeproject(dir)
    write(joinpath(dir, "lakefile.toml"), DEMO_CONFIG)
    write(
        joinpath(dir, "Demo.lean"), """
        namespace Demo
        def answer : Nat := 42
        theorem correct : answer = 42 := by rfl
        def «a.b» := answer
        unsafe def hidden : Nat := answer
        end Demo
        """
    )
    return write(joinpath(dir, "Main.lean"), "import Demo\ndef main : IO Unit := IO.println Demo.answer\n")
end

function checkimports(p)
    m = Lean.import_module(p, "Demo", "Demo.correct")
    @test haskey(m, "Demo.answer")
    @test haskey(m, "Demo.correct")
    @test !haskey(m, "Demo.«a.b»")
    @test Lean.check(p, "Demo", "Demo.correct") == m.groups > 0
    @test Lean.check(p, "Demo", "Demo.«a.b»") > 0
    @test_throws ArgumentError Lean.check(p, "Demo", "Demo.missing")
    @test_throws ArgumentError Lean.check(p, "Demo", "Demo.correct", "Demo.missing")
    @test_throws ArgumentError Lean.check(p, "Demo", "Demo.hidden")
    return m
end

function checksources(p)
    output = IOBuffer()
    Lean.elaborate(p, "import Demo\n#eval Demo.answer"; stdout = output)
    @test strip(String(take!(output))) == "42"
    @test_throws ProcessFailedException Lean.elaborate(p, "def bad : Nat := true"; stdout = output, stderr = output)
    @test occursin("error", String(take!(output)))
    return cd(p.dir) do
        @test Lean.build().dir == pwd()
        @test Lean.build("--no-build").dir == pwd()
        @test lean"""
        import Demo
        example : Demo.answer = 42 := Demo.correct
        """ === nothing
    end
end

function checkrebuild(p, exe)
    write(joinpath(p.dir, "Demo.lean"), "def Demo.answer : Nat := 43\n")
    @test_throws ProcessFailedException Lean.build(p, "--no-build"; stdout = devnull, stderr = devnull)
    @test Lean.build(p, "hello") === p
    @test strip(read(`$exe`, String)) == "43"
    write(joinpath(p.dir, "Demo.lean"), "def Demo.answer : Nat := true\n")
    @test_throws ProcessFailedException Lean.build(p; stdout = devnull, stderr = devnull)
    return
end

@testset "Lake project and Julia kernel" begin
    mktempdir() do tmp
        before = pwd()
        dir = mkdir(joinpath(tmp, "Lake project α"))
        writeproject(dir)
        p = Lean.build("+Demo:olean"; dir)
        @test isfile(joinpath(dir, ".lake", "build", "lib", "lean", "Demo.olean"))
        exe = joinpath(dir, ".lake", "build", "bin", "hello")
        @test !isfile(exe)
        @test Lean.build(p) === p
        @test strip(read(`$exe`, String)) == "42"
        m = checkimports(p)
        checksources(p)
        checkrebuild(p, exe)
        @test haskey(m, "Demo.correct")
        @test pwd() == before
    end
end

@testset "Lean DSL and complete prelude-free export" begin
    mktempdir() do dir
        write(
            joinpath(dir, "lakefile.lean"), """
            import Lake
            open Lake DSL
            package sample
            @[default_target] lean_lib Sample
            """
        )
        write(joinpath(dir, "Sample.lean"), "prelude\naxiom A : Type\naxiom a : A\n")
        p = Lean.build(; dir)
        @test Lean.check(p, "Sample") == 2
        @test Lean.import_module("Sample", "a"; dir).groups == 2
        @test_throws ProcessFailedException Lean.build(p, "+Missing"; stdout = devnull, stderr = devnull)
        redirect_stderr(devnull) do
            @test_throws ProcessFailedException Lean.check(p, "Missing")
        end
    end
end
