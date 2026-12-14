import Lake
import LeanExport.Basic
import Lake.CLI.Main
open Lake

namespace CheckBuild

def selectLibs (pkg : Package) (names : List String) : IO (Array LeanLib) := do
  if names.isEmpty then
    let libs := pkg.defaultTargets.filterMap pkg.findLeanLib?
    if libs.isEmpty then throw <| IO.userError "no default libraries, specify a lean_lib name"
    return libs
  names.toArray.mapM fun name => do
    let some lib := pkg.findLeanLib? name.toName
      | throw <| IO.userError s!"unknown library {name}"
    return lib

abbrev Names := Lean.NameSet

-- Start with Lake's actual library globs and parsed headers. A meta import can
-- require executable code throughout its transitive imports. Propagate the
-- stronger requirement even when a plain edge reached a dependency first.
-- For import all, non-module files and native precompilation we conservatively
-- keep all dependencies as well. Never change a dependency package's options.

def skipIR (libs : Array LeanLib) : FetchM Names := do
  let mut todo := #[]
  for lib in libs do
    let mods ← (← lib.modules.fetch).await
    if mods.isEmpty then error s!"no modules in library {lib.name}"
    todo := todo ++ mods.map (·, false)
  let mut seen : Names := {}
  let mut needed : Names := {}
  let mut fast : Names := {}
  while h : todo.size > 0 do
    let (m, force) := todo.back
    todo := todo.pop
    if needed.contains m.name || (seen.contains m.name && !force) then continue
    let input ← (← m.input.fetch).await
    let force := force || !input.header.isModule || m.shouldPrecompile || m.shouldPrecompileImports
    seen := seen.insert m.name
    if force then
      needed := needed.insert m.name
      fast := fast.erase m.name
    else fast := fast.insert m.name
    for imp in input.imports do
      if let some dep := imp.module? then
        if dep.pkg.wsIdx == 0 then
          todo := todo.push (dep, force || imp.isMeta || imp.importAll)
  return fast

-- Let Lake include this option in the module trace, so an ordinary build
-- knows to rebuild the missing code without a manual clean.
def presetup (fast : Names) : ModuleFacetConfig Module.presetupFacet :=
  mkFacetJobConfig (buildable := false) fun m => do
    if m.pkg.wsIdx != 0 || !fast.contains m.name then return ← Module.presetupFacetConfig.run m
    let cfg := m.lib.config
    let cfg := { cfg with leanOptions := cfg.leanOptions.push ⟨`compiler.postponeCompile, .ofBool true⟩ }
    Module.presetupFacetConfig.run { m with lib := { m.lib with config := cfg } }

-- Lake 4.36 normally requests IR even for a data-only import (also serves
-- the editor). Only plain importers can reach this projection, so export
-- the real public olean with its public dependency trace.
def exports (fast : Names) : ModuleFacetConfig Module.metaExportInfoFacet :=
  mkFacetJobConfig (buildable := false) fun m => do
    if m.pkg.wsIdx != 0 || !fast.contains m.name then return ← Module.metaExportInfoFacetConfig.run m
    (← m.exportInfo.fetch).mapM (sync := true) fun i => do
      return { i with
        metaArtsTrace := i.artsTrace, irSigArtsTrace := i.artsTrace, allArts := i.arts
        allArtsTrace := i.artsTrace, metaTransTrace := i.transTrace, allTransTrace := i.transTrace
        legacyTransTrace := i.transTrace, irSigTransTrace := i.transTrace }

/-- Preserve the exact paths Lake selected, including split and cached artifacts. -/
def importParts (a : ModuleOutputArtifacts) : Lean.ImportArtifacts :=
  let paths := fun (xs : Array (Option Artifact)) => xs.filterMap (·.map (·.path))
  let oleans := paths #[some a.olean, a.oleanServer?, a.oleanPrivate?]
  let ir := paths #[a.irSig?, a.ir?]
  .ofArrays (if ir.isEmpty then #[oleans] else #[oleans, ir])

abbrev Modules := Lean.NameMap Lean.ImportArtifacts

structure Built where
  parts : Modules := {}
  localMods : Array Lean.Name := #[]

def collectModules (targets : Job Unit) : FetchM (Job Built) := do
  let root := (← getWorkspace).root.keyName
  targets.mapM fun _ => do
    let mut modules : Built := {}
    for ⟨key, job⟩ in ← getThe BuildStore do
      match key, job with
      | .packageModuleFacet pkg name facet, job =>
        if h : facet = Module.elabArtsFacet then
          let job : Job ModuleOutputArtifacts := cast (by simp [BuildData, h]) job
          let some arts ← job.wait? | error s!"missing artifacts for {name}"
          if modules.parts.contains name then error s!"ambiguous module {name}"
          modules := { modules with parts := modules.parts.insert name (importParts arts) }
          if pkg == root then modules := { modules with localMods := modules.localMods.push name }
      | _, _ => pure ()
    if modules.localMods.isEmpty then error "no local modules built"
    return modules

-- Import private parts as well. Public views can weaken theorems to axioms.
def dump (ws : Workspace) (mods : Built) (manifest : System.FilePath) : IO Unit := do
  Lean.initSearchPath ws.lakeEnv.lean.sysroot ws.augmentedLeanPath
  let imports := mods.localMods.map fun name => {module := name : Lean.Import}
  let env ← Lean.importModules imports {} (arts := mods.parts)
  let mut roots := #[]
  for name in mods.localMods do
    let some idx := env.getModuleIdx? name | throw <| IO.userError s!"missing module {name}"
    for info in env.header.moduleData[idx.toNat]!.constants do
      if !info.isUnsafe && !info.isPartial then roots := roots.push info.name
  let act : LeanExport.M Unit := do
    LeanExport.initState env
    LeanExport.dumpMetadata
    let mut ids := #[]
    for name in roots do
      modify fun st => { st with noMDataExprs := {} }
      LeanExport.dumpConstant name
      let some id := (← get).visitedNames[name]? | throw <| IO.userError s!"missing export {name}"
      ids := ids.push (toString id)
    IO.FS.writeFile manifest (String.intercalate "\n" ids.toList)
  StateT.run' (act { env }) { visitedExprs := Std.HashMap.emptyWithCapacity 4096 }

def build (libs : Array LeanLib) : FetchM (Job Built) := do
  let fast ← skipIR libs
  logInfo s!"checking libraries, deferring code generation for {fast.size} modules"
  let ws := ((← getWorkspace).addModuleFacetConfig (presetup fast)).addModuleFacetConfig (exports fast)
  let targets : FetchM (Job Built) := do
    collectModules (Job.mixArray (← libs.mapM (fun lib => lib.elabArts.fetch)))
  return ← FetchM.ofFn fun fetch pkg stack store ctx log =>
    targets.toFn fetch pkg stack store { ctx with toContext := mkLakeContext ws } log

end CheckBuild

def compileLibs (args : List String) : IO (Workspace × CheckBuild.Built) := do
  let dir :: names := args | throw <| IO.userError "missing sysroot"
  let lean ← LeanInstall.get dir (collocated := true)
  let opts : LakeOptions := {
    leanInstall? := some lean, lakeInstall? := some (LakeInstall.ofLean lean),
    elanInstall? := ← findElanInstall? }
  let config ← opts.mkLoadConfig.toIO fun e => IO.userError (toString e)
  let some ws ← (loadWorkspace config).toBaseIO | throw <| IO.userError "workspace load failed"
  let libs ← CheckBuild.selectLibs ws.root names
  let mods ← ws.runBuild (CheckBuild.build libs) { showSuccess := true, failFast := true, out := .stdout }
  return (ws, mods)

def main (args : List String) : IO Unit := do
  let manifest :: rest := args | throw <| IO.userError "missing manifest"
  let (ws, mods) ← IO.withStdout (← IO.getStderr) (compileLibs rest)
  CheckBuild.dump ws mods manifest
