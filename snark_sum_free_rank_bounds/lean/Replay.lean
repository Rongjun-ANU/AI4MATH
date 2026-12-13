import Lean
import Lean.Replay

/-! Batch kernel replay. Adapted from Lean 4.36.0's LeanChecker.replayFromImports.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open Lean

private def localModules (path : System.FilePath) (ns : Name) : IO (Array Name) := do
  let mut names := #[]
  for file in ← path.readDir do
    if file.path.extension == some "lean" then
      let some stem := file.path.fileStem | throw (IO.userError "Missing module name")
      names := names.push (ns ++ stem.toName)
  return names

/-- Replay either the eleven companion modules or the rank library.
The second batch imports the first through its published interfaces.
Every local axiom is rejected before replay. -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let sources ← match args with
  | ["paper"] => localModules "HomologicalSnark" `HomologicalSnark
  | ["rank"] => do pure ((← localModules "SnarkRank" `SnarkRank).push `SnarkRank)
  | _ => throw (IO.userError "Specify paper or rank")
  unless sources.size > 0 do throw (IO.userError "No project modules")
  let mut imports : Array Import := #[]
  let mut modules : Array (Name × ModuleData) := #[]
  let mut theorems := 0
  for m in sources do
    let f ← findOLean m
    let parts ← readModuleDataParts #[f]
    unless parts.size == 1 do throw (IO.userError s!"Unexpected .olean layout for {m}")
    let some (mod, _) := parts[0]? | throw (IO.userError s!"Empty module {m}")
    if mod.isModule then throw (IO.userError s!"Expected a non-modular source for {m}")
    for i in mod.imports do
      unless sources.contains i.module || imports.contains i do
        imports := imports.push i
    for ci in mod.constants do
      if let .axiomInfo _ := ci then
        throw (IO.userError s!"Unexpected local axiom {ci.name}")
      if let .thmInfo _ := ci then
        if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Skipped theorem {ci.name}")
        theorems := theorems + 1
    modules := modules.push (m, mod)
  let mut ordered : Array (Name × ModuleData) := #[]
  let mut done : NameSet := {}
  while !modules.isEmpty do
    let mut pending := #[]
    for (m, mod) in modules do
      if mod.imports.all (fun i => !sources.contains i.module || done.contains i.module) then
        ordered := ordered.push (m, mod)
        done := done.insert m
      else
        pending := pending.push (m, mod)
    if pending.size == modules.size then throw (IO.userError "Local import cycle")
    modules := pending
  IO.println s!"Collected {theorems} theorems across {sources.size} modules."
  let (_, s) ← importModulesCore imports |>.run
  let env ← finalizeImport s imports {} 0 false false (isModule := true)
  for m in env.header.moduleNames do
    if sources.contains m then throw (IO.userError s!"Local dependency already imported: {m}")
  let mut kernel := env.toKernelEnv
  -- The kernel handles repeated equation lemmas with identical statements.
  for (m, mod) in ordered do
    let mut constants : Std.HashMap Name ConstantInfo := {}
    for name in mod.constNames, ci in mod.constants do
      constants := constants.insert name ci
    kernel ← kernel.replay constants
    IO.println s!"Replayed {m}"
    (← IO.getStdout).flush
  IO.println s!"Batch replay passed for {sources.size} modules, with zero local axioms."
  env.freeRegions
