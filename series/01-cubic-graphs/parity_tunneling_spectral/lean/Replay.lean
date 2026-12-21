import LeanChecker

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Replay each project module with Lean's kernel. Load external dependencies
once, then add the project declarations in import order. -/
open Lean

private structure LocalModule where
  name : Name
  imports : Array Import
  data : ModuleData

private unsafe def loadLocal (name : Name) : IO LocalModule := do
  let file ← findOLean name
  let mut files := #[file]
  for level in #[OLeanLevel.server, OLeanLevel.private] do
    let part := level.adjustFileName file
    if ← part.pathExists then files := files.push part
  let parts ← readModuleDataParts files
  let some (first, _) := parts[0]? | throw <| IO.userError s!"empty module {name}"
  let some (last, _) := parts.back? | throw <| IO.userError s!"missing declarations in {name}"
  return ⟨name, first.imports, last⟩

private unsafe def replayProject : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `ParityTunneling
  let mut names := #[root]
  for entry in ← System.FilePath.readDir "ParityTunneling" do
    if entry.path.extension == some "lean" then
      let some stem := entry.path.fileStem | throw <| IO.userError s!"invalid source {entry.path}"
      names := names.push (Name.str root stem)
  let mut pending ← names.mapM loadLocal
  let mut externalDeps : Array Import := #[]
  for localModule in pending do
    for dep in localModule.imports do
      if !(root.isPrefixOf dep.module) && !externalDeps.contains dep then
        externalDeps := externalDeps.push dep
  let (_, imports) ← (importModulesCore externalDeps).run
  let env ← finalizeImport imports externalDeps {} 0 false false (isModule := true)
  if env.header.moduleNames.any (root.isPrefixOf ·) then
    throw <| IO.userError "external dependencies already contain a project module"
  let mut kernelEnv := env.toKernelEnv
  let mut checked : NameSet := {}
  let mut total := 0
  while !pending.isEmpty do
    let mut rest := #[]
    for localModule in pending do
      if localModule.imports.any (fun d => root.isPrefixOf d.module && !checked.contains d.module) then
        rest := rest.push localModule
      else
        let mut decls := {}
        for n in localModule.data.constNames, ci in localModule.data.constants do
          decls := decls.insert n ci
        kernelEnv ← kernelEnv.replay decls
        total := total + decls.size
        checked := checked.insert localModule.name
        if localModule.name == root then IO.println "replayed root ParityTunneling"
        else IO.println s!"replaying {localModule.name}"
        (← IO.getStdout).flush
    if rest.size == pending.size then throw <| IO.userError "missing or cyclic project import"
    pending := rest
  IO.println s!"Kernel replay completed for {names.size} modules containing {total} declaration entries."

#eval replayProject
