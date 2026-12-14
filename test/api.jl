@testset "checking files and open streams" begin
    fixture = joinpath(@__DIR__, "fixtures", "param-tree.ndjson")
    groups = check(fixture)
    @test groups > 0
    @test check(fixture) == groups
    open(fixture) do io
        @test check(io) == groups
        @test isopen(io)
        @test eof(io)
    end
    @test_throws Verdict check(IOBuffer("invalid export"))
    @test_throws Verdict check(IOBuffer("null"))
    @test_throws Verdict check(IOBuffer(HEADER * "\n[]"))
end

@testset "Lake project paths and argument boundaries" begin
    dir = mktempdir()
    project = Lean.Project(dir)
    @test project.dir == abspath(dir)
    @test_throws ArgumentError Lean.Project(joinpath(dir, "missing"))
    file = "path with spaces/Foo.lean:o"
    cmd = Lean.lakecmd(project, "build", file, "+A:olean", "-Kmsg=one;two")
    @test cmd.dir == project.dir
    @test collect(cmd) == ["lake", "build", file, "+A:olean", "-Kmsg=one;two"]
    @test_throws ArgumentError Lean.check(project, "--export-unsafe")
    @test_throws ArgumentError Lean.check(project, "Foo", "--")
    @test_throws ArgumentError Lean.check(project, "Foo", "Foo..bar")
    @test_throws ArgumentError Lean.nameparts("Foo.«one\ntwo»")
    @test Lean.nameparts("α.«a.b».15.«2»") == ["α", "a.b", 15, "2"]
end

@testset "checked module lookup" begin
    fixture = joinpath(@__DIR__, "fixtures", "param-tree.ndjson")
    env, groups = open(Lean.checkedexport, fixture)
    m = Lean.ImportedModule("Example", env, groups)
    @test m.groups == check(fixture)
    @test haskey(m, "ParamTree")
    @test haskey(m, "ParamTree.leaf")
    @test haskey(m, "«ParamTree».«leaf»")
    @test !haskey(m, "ParamTree.unknown")
    @test !haskey(m, "u_1")
    @test occursin("Example", repr(m))
end
