import Lean
import LeanExport.Basic

/- The only version-dependent interface to the official frontend. Keep the
   environment, parser snapshots and their ownership on the Lean side. -/
namespace JuliaLean
open Lean

-- Just as in LeanExport.initState, associate each inductive with *all* its
-- recursors, including those generated for mutual and nested inductives.
private def addRecursors (m : NameMap NameSet) (_ : Name) (info : ConstantInfo) : NameMap NameSet :=
  match info with
  | .recInfo r => r.all.foldl (fun map ind =>
      map.alter ind fun names => some ((names.getD {}).insert r.name)) m
  | _ => m

private def indexImports (env : Environment) : NameMap NameSet := Id.run do
  let mut index := {}
  for (n, info) in env.constants do
    index := addRecursors index n info
  return index

open Meta

-- Each primitive consumes a persistent branch. Julia keeps the parent for
-- backtracking. No candidate is selected or recursively solved by this adapter.
structure Goals where
  root : Expr
  pending : List MVarId
  candidates : Array SynthInstance.Instance := #[]

structure Proof where
  core : Core.State
  metaState : Meta.State
  goals : Goals

private def parseTarget (source : String) : MetaM Goals := do
  let .ok stx := Parser.runParserCategory (← getEnv) `term source
    | throwError "invalid target type: {source}"
  let type ← Elab.Term.TermElabM.run' do
    let ty ← Elab.Term.elabType stx
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars ty
  if type.hasMVar || type.hasSorry then throwError "expected a fully determined target without sorry"
  let root ← mkFreshExprSyntheticOpaqueMVar type
  return {root, pending := [root.mvarId!]}

private def resolveTerm (arg : String) : MetaM Expr := do
  if let some decl := (← getLCtx).findFromUserName? arg.toName then return decl.toExpr
  mkConstWithFreshMVarLevels arg.toName

-- Instantiate just one rule. Unification can assign its ordinary implicit
-- parameters. The remaining instance premises go back to Julia in synthOrder.
private def applyCandidate (g : MVarId) (inst : SynthInstance.Instance) : MetaM (List MVarId) :=
  withReducibleAndInstances do
    let lctx ← getLCtx
    let locals ← getLocalInstances
    forallTelescopeReducing (← g.getType) fun xs target => do
      let rule ← SynthInstance.getSubgoals lctx locals xs inst
      for x in rule.subgoals do x.mvarId!.markInstanceTyped
      unless ← isDefEq target rule.instTypeBody do throwError "candidate does not match"
      g.assign (← mkLambdaFVars xs rule.instVal (etaReduce := true))
      return rule.subgoals.map (·.mvarId!)

private def primitive (g : MVarId) (gs : Goals) (op arg : String) : MetaM (List MVarId) := do
  match op with
  | "intro" => return [(← g.intro arg.toName).2]
  | "assumption" => g.assumption; return []
  | "rfl" => g.refl; return []
  | "constructor" => g.constructor
  | "apply" => g.apply (← resolveTerm arg)
  | "exact" =>
    let e ← resolveTerm arg
    unless ← isDefEq (← inferType e) (← g.getType) do throwError "type mismatch for {arg}"
    g.assign e
    return []
  | "candidate" =>
    let some idx := arg.toNat? | throwError "invalid index"
    let some inst := gs.candidates[idx]? | throwError "invalid candidate"
    applyCandidate g inst
  | _ => throwError "unknown tactic {op}"

private def step (gs : Goals) (op arg : String) : MetaM (Goals × String) := do
  let g :: rest := gs.pending | throwError "no goals"
  g.withContext do
    if op == "instances" then
      let target ← instantiateMVars (← g.getType)
      let candidates ← withReducibleAndInstances <| SynthInstance.getInstances target
      return ({ gs with candidates }, s!"{candidates.size}\n{target}")
    let sub ← primitive g gs op arg
    let pending ← (sub ++ rest).filterM fun x => return !(← x.isAssigned)
    return ({ gs with pending, candidates := #[] }, toString pending.length)

private def finish (gs : Goals) (name : Name) : MetaM Unit := do
  unless gs.pending.isEmpty do throwError "{gs.pending.length} unsolved goals"
  let value ← instantiateMVars gs.root
  let type ← instantiateMVars (← inferType gs.root)
  if value.hasMVar || value.hasFVar || value.hasSorry then throwError "incomplete proof"
  if ← isProp type then
    addDecl (.thmDecl {name, type, value, levelParams := []})
  else
    addDecl (.defnDecl {name, type, value, levelParams := [], hints := .abbrev, safety := .safe})

structure Snapshot where
  importedRecursors : Thunk (NameMap NameSet)
  state : Elab.Command.State
  edit? : Option Elab.IncrementalState := none
  proof? : Option Proof := none

abbrev Result := Option Snapshot × String

private def diagnostics (msgs : MessageLog) : IO String := do
  let text := String.join (← msgs.toList.mapM (·.toString))
  if msgs.hasErrors then throw (IO.userError text)
  return text

private def proofRequest (snap : Snapshot) (op arg : String) : IO Result := do
  let ctx : Core.Context := { fileName := "<proof>", fileMap := default, options := snap.state.scopes.head!.opts }
  let core : Core.State := { env := snap.state.env, ngen := snap.state.ngen }
  let (goals, core, metaState, msg) ← if op == "goal" then do
      let (gs, c, m) ← (parseTarget arg).toIO ctx core
      pure (gs, c, m, "1")
    else do
      let some p := snap.proof? | throw <| IO.userError "missing proof"
      if op == "finish" then
        let (_, c, _) ← (finish p.goals arg.toName).toIO ctx p.core {} p.metaState
        let _ ← diagnostics c.messages
        let state := { snap.state with env := c.env, ngen := c.ngen }
        return (some { snap with state, edit? := none, proof? := none }, "")
      let ((gs, msg), c, m) ← (step p.goals op arg).toIO ctx p.core {} p.metaState
      pure (gs, c, m, msg)
  let _ ← diagnostics core.messages
  return (some { snap with proof? := some { core, metaState, goals } }, msg)

-- The host serializes calls and initializes exactly one import graph.
private unsafe def start (path header : String) : IO Result := do
  searchPathRef.set (System.SearchPath.parse path)
  let ctx := Parser.mkInputContext header "<imports>"
  let (stx, ps, msgs) ← Parser.parseHeader ctx
  let _ ← diagnostics msgs
  unless ps.pos == header.rawEndPos do throw (IO.userError "invalid import header")
  enableInitializersExecution
  let opts := Elab.async.set {} false
  let (env, msgs) ← Elab.processHeader stx opts msgs ctx (mainModule := `JuliaInput)
  let out ← diagnostics msgs
  let importedRecursors := Thunk.mk fun _ => indexImports env
  return (some { importedRecursors, state := Elab.Command.mkState env {} opts }, out)

private def run (base : Snapshot) (file source : String) (edit : Bool)
    (old? : Option Snapshot) : IO Result := do
  let ctx := Parser.mkInputContext source file
  let (out, st) ← IO.FS.withIsolatedStreams do
    Elab.IO.processCommandsIncrementally ctx {} base.state (old?.bind (·.edit?))
  let messages ← diagnostics st.commandState.messages
  -- Preserve scopes, options, name generation and the environment across snippets.
  let state := { st.commandState with
    messages := {}, infoState := {}, traceState := {},
    snapshotTasks := #[], codeQualityEntryTasks := #[], prevLinterStates := none }
  return (some { base with state, edit? := if edit then some st else none }, out ++ messages)

-- The CLI starts with room for ten million expressions. For small interactive
-- selections let the same LeanExport hash tables grow with the actual closure.
private def dumpSelection (snap : Snapshot) (roots : List Name) : IO (Array String) := do
  let env := snap.state.env
  let state : LeanExport.State := {
    visitedNames := (Std.HashMap.emptyWithCapacity 512).insert .anonymous 0
    visitedLevels := (Std.HashMap.emptyWithCapacity 64).insert .zero 0
    visitedExprs := Std.HashMap.emptyWithCapacity 2048
    noMDataExprs := {}
    -- Only stage two can change after import. A branch may introduce its own recursors.
    recursorMap := env.constants.foldStage2 addRecursors snap.importedRecursors.get
  }
  let dump : LeanExport.M (Array String) := do
    LeanExport.dumpMetadata
    let mut ids := #[]
    for name in roots do
      modify fun st => { st with noMDataExprs := {} }
      LeanExport.dumpConstant name
      let some id := (← get).visitedNames[name]? | throw <| IO.userError s!"missing export {name}"
      ids := ids.push (toString id)
    return ids
  StateT.run' (dump { env }) state

private def exportSelection (snap : Snapshot) (names : String) : IO Result := do
  let roots := (names.splitOn "\n").map String.toName
  for name in roots do
    let some decl := snap.state.env.find? name | throw (IO.userError s!"unknown declaration {name}")
    if decl.isUnsafe then throw (IO.userError s!"unsafe declaration {name}")
  let (data, _) ← IO.FS.withIsolatedStreams (dumpSelection snap roots) false
  return (none, data)

-- Compare with the document base, including for incremental revisions.
-- Pass numeric IDs to Julia to avoid reparsing generated private names.
private def additions (snap base : Snapshot) : IO Result := do
  let roots := snap.state.env.constants.foldStage2 (fun roots name info =>
    if info.isUnsafe || info.isPartial || base.state.env.contains name then roots
    else name :: roots) []
  if roots.isEmpty then return (none, "")
  let (data, ids) ← IO.FS.withIsolatedStreams (dumpSelection snap roots) false
  return (none, String.intercalate " " ids.toList ++ "\n" ++ data)

-- The C shim unwraps IO (Except String (Option Snapshot × String)).
@[export julia_lean_request]
unsafe def request (op : String) (base old : Option Snapshot) (arg source : String) :
    IO (Except String Result) := do
  try
    if op == "start" then return .ok (← start arg source)
    let some snap := base | return .error "missing base environment"
    match op with
    | "run" | "edit" => return .ok (← run snap arg source (op == "edit") old)
    | "additions" =>
      let some base := old | return .error "missing document base"
      return .ok (← additions snap base)
    | "proof" => return .ok (← proofRequest snap arg source)
    | "export" => return .ok (← exportSelection snap arg)
    | "contains" => return .ok (none, toString (snap.state.env.contains arg.toName))
    | _ => return .error s!"unknown frontend operation {op}"
  catch ex => return .error (toString ex)

end JuliaLean
