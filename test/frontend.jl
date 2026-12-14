# Run in a fresh Julia process because the native runtime pins its imports.
using Lean, Test

function embeddedproject(dir)
    write(
        joinpath(dir, "lakefile.toml"), """
        name = "embed"
        defaultTargets = ["Demo"]
        [[lean_lib]]
        name = "Demo"
        """
    )
    write(
        joinpath(dir, "Demo.lean"), """
        def Demo.answer : Nat := 42
        theorem Demo.correct : Demo.answer = 42 := by rfl
        def Demo.«a.b» := Demo.answer
        unsafe def Demo.hidden : Nat := Demo.answer
        """
    )
    return Lean.build(; dir)
end

function checkfrontend(p, base)
    @test Lean.Environment("Demo"; dir = p.dir) === base
    @test_throws ArgumentError Lean.Environment(p, "Std")
    @test haskey(base, "Demo.answer")
    @test haskey(base, "Demo.«a.b»")
    @test !haskey(base, "Demo.missing")
    buf = IOBuffer()
    first = Lean.elaborate(base, "def value := Demo.answer + 1\n#eval value"; stdout = buf)
    @test strip(String(take!(buf))) == "43"
    @test (haskey(first, "value") && !haskey(base, "value"))
    other = Lean.elaborate(base, "def value := 0")
    @test haskey(other, "value")
    Lean.elaborate(other, "example : value = 0 := rfl")
    second = Lean.elaborate(first, "theorem correct : value = 43 := by decide")
    @test !haskey(first, "correct")
    @test haskey(deepcopy(second), "correct")
    return second
end

function checkkernel(env, project)
    m = Lean.snapshot(env, "correct")
    @test haskey(m, "correct")
    @test haskey(m, "value")
    @test haskey(m, "Demo.answer")
    @test !haskey(m, "Demo.correct")
    @test Lean.check(env, "Demo.correct") == Lean.check(project, "Demo", "Demo.correct")
    @test Lean.check(env, "Demo.«a.b»", "correct") > 0
    @test_throws Lean.ElaborationError Lean.check(env, "correct", "missing")
    @test_throws Lean.ElaborationError Lean.check(env, "Demo.hidden")
    inductive = Lean.elaborate(env, "inductive PairTree where\n  | leaf\n  | pair (l r : PairTree)")
    @test haskey(Lean.snapshot(inductive, "PairTree"), "PairTree.pair")
    return
end

function checkbranches(base)
    a = Lean.elaborate(base, "inductive Choice where | left | right")
    b = Lean.elaborate(base, "inductive Choice where | single")
    left = Lean.snapshot(a, "Choice")
    single = Lean.snapshot(b, "Choice")
    @test haskey(left, "Choice.left")
    @test !haskey(left, "Choice.single")
    @test haskey(single, "Choice.single")
    @test !haskey(single, "Choice.left")
    return
end

function checkdiagnostics(base)
    try
        Lean.elaborate(base, "def beforeError := 1\ndef bad : Nat := false"; filename = "Test.lean")
        @test false
    catch ex
        @test ex isa Lean.ElaborationError
        @test occursin("Test.lean:2:", sprint(showerror, ex))
    end
    @test !haskey(base, "beforeError")
    @test_throws Lean.ElaborationError Lean.elaborate(base, "import Std")
    @test_throws Lean.ElaborationError Lean.elaborate(base, "theorem wrong : False := by trivial")
    @test_throws ArgumentError Lean.elaborate(base, "def x := 1\0")
    @test haskey(Lean.elaborate(base, "def okAfterError := true"), "okAfterError")
    return
end

function checkedits(env)
    @test_throws ArgumentError Lean.Session(env; capacity = 0)
    session = Lean.Session(env; capacity = 2)
    prefix = "def baseVal := 40\n"
    old = Lean.update!(session, "A", prefix * "def firstVal := baseVal + 1")
    new = Lean.update!(session, "A", prefix * "def nextVal := baseVal + 2")
    @test (!haskey(old, "nextVal") && haskey(old, "firstVal"))
    @test (!haskey(new, "firstVal") && haskey(new, "nextVal"))
    @test_throws Lean.ElaborationError Lean.update!(session, "A", prefix * "def bad : Nat := true")
    repaired = Lean.update!(session, "A", "def baseVal := 10\nexample : baseVal = 10 := rfl")
    @test haskey(repaired, "baseVal")
    @test !haskey(Lean.update!(session, "B", "def separate := 0"), "baseVal")
    stats = Lean.profile(session)
    @test (stats.revisions, stats.failed, stats.warm_starts) == (4, 1, 2)
    @test (stats.retained == ["A", "B"] && stats.elapsed_ns > 0)
    @test isempty(Lean.profile(empty!(session)).retained)
    return
end

# Synthetic elapsed times make admission and aging independent of CI load.
function checkretention(env)
    s = Lean.Session(env; capacity = 1)
    Lean.remember!(s, "slow", env.handle, UInt64(100))
    Lean.remember!(s, "slow", env.handle, UInt64(1))
    Lean.remember!(s, "other", env.handle, UInt64(90))
    @test Lean.profile(s).retained == ["slow"]
    for _ in 1:4
        Lean.remember!(s, "other", env.handle, UInt64(90))
    end
    @test Lean.profile(s).retained == ["other"]
    @test Lean.profile(s).evictions == 1
    return
end

function checkthreads(env)
    jobs = map(1:8) do i
        Threads.@spawn Lean.elaborate(env, "def value$i := $i")
    end
    states = fetch.(jobs)
    GC.gc()
    for i in eachindex(states)
        @test haskey(states[i], "value$i")
        @test !haskey(env, "value$i")
    end
    return
end

function checktactics(base)
    target = "∀ (P Q : Prop), P → Q → P ∧ Q"
    for i in 1:4
        proof = Lean.prove(base, "both", target, "intro P Q p$i q; constructor; exact p$i; assumption")
        @test haskey(proof, "both")
        @test !haskey(base, "both")
    end
    ops, args = Lean.parsetactics("intro P Q a b; constructor; exact a; assumption")
    @test Lean.TACTIC_SHAPES[Tuple(ops)] == 3
    @test !isempty(code_typed(Lean.compiledproof, (Lean.ProofState, typeof(Val(Tuple(ops))), typeof(args))))
    @test haskey(Lean.prove(base, "idP", "∀ (P : Prop), P → P", "intro P h\napply h"), "idP")
    @test haskey(Lean.prove(base, "eq", "Demo.answer = 42", "rfl"), "eq")
    @test_throws ArgumentError Lean.prove(base, "bad", "False", "run_tac foo")
    @test_throws Lean.ElaborationError Lean.prove(base, "bad", "False", "exact True.intro")
    @test_throws Lean.ElaborationError Lean.prove(base, "bad", "True ∧ True", "constructor; exact True.intro")
    @test_throws Lean.ElaborationError Lean.prove(base, "bad", "True", "constructor; assumption")
    @test !haskey(base, "bad")
    return
end

function checkchoices(base)
    target = "∀ (P : Prop), P → P"
    script = "first | intro P h; rfl | intro P | intro P x; assumption"
    for _ in 1:4
        @test haskey(Lean.prove(base, "rollBack", target, script), "rollBack")
    end
    @test_throws ArgumentError Lean.prove(base, "bad", "True", "first | constructor | eval foo")
    @test_throws Lean.ElaborationError Lean.prove(base, "bad", "False", "first | rfl | assumption")
    return
end

function instancerules(base)
    return Lean.elaborate(
        base, """
        class Missing (α : Type) where val : α
        class Sample (α : Type) where val : α
        instance : Sample Nat := ⟨23⟩
        instance [Sample α] [Sample β] : Sample (α × β) := ⟨(Sample.val, Sample.val)⟩
        instance (priority := 2000) [Missing Nat] : Sample Nat := ⟨13⟩
        instance (priority := 3000) [s : Sample Nat] : Sample Nat := s
        """
    )
end

function checkinstances(base)
    rules = instancerules(base)
    env = Lean.synthesize(rules, "pair", "Sample (Nat × Nat)")
    @test haskey(env, "pair")
    Lean.elaborate(env, "example : pair.val = (23, 23) := by rfl")
    @test haskey(Lean.synthesize(base, "dict", "Inhabited (Nat × Bool)"), "dict")
    @test haskey(Lean.synthesize(base, "eqList", "DecidableEq (List Nat)"), "eqList")
    target = "∀ {α : Type} [s : Sample α], Sample α"
    @test haskey(Lean.prove(rules, "localDict", target, "intro α s; infer_instance"), "localDict")
    @test_throws Lean.ElaborationError Lean.synthesize(rules, "bad", "Missing Nat")
    @test_throws Lean.ElaborationError Lean.synthesize(rules, "bad", "Nat")
    return
end

@testset "Embedded official frontend" begin
    mktempdir() do tmp
        p = embeddedproject(mkdir(joinpath(tmp, "Lean × Julia")))
        before = pwd()
        base = Lean.Environment(p, "Demo")
        env = checkfrontend(p, base)
        checkkernel(env, p)
        checkbranches(base)
        checkdiagnostics(base)
        checkedits(base)
        checkretention(base)
        checkthreads(base)
        checktactics(base)
        checkchoices(base)
        checkinstances(base)
        @test pwd() == before
    end
end
