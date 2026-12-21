import Lean.Replay

open Lean

/- Check the compiled project against its external imports in a single kernel
environment. Its modules are discovered from the imports of the actual .oleans.
The standalone process owns the loaded module data for the entire replay. -/

private def moduleData (name : Name) : IO ModuleData := do
  let path ← findOLean name
  let mut files := #[path]
  let server := OLeanLevel.server.adjustFileName path
  if ← server.pathExists then
    files := files.push server
    let priv := OLeanLevel.private.adjustFileName path
    if ← priv.pathExists then files := files.push priv
  let parts ← readModuleDataParts files
  let some (data, _) := parts.back? | throw (IO.userError s!"Empty module {name}")
  return data

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `Toroidal
  let mut modules := #[root]
  let mut externalImports : Array Import := #[]
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut index := 0
  while h : index < modules.size do
    let name := modules[index]
    let data ← moduleData name
    for imp in data.imports do
      if root.isPrefixOf imp.module then
        unless modules.contains imp.module do modules := modules.push imp.module
      else
        unless externalImports.contains imp do externalImports := externalImports.push imp
    for info in data.constants do
      if constants.contains info.name then
        throw (IO.userError s!"Duplicate project declaration {info.name} in {name}")
      constants := constants.insert info.name info
    index := index + 1
  let (_, state) ← (importModulesCore externalImports).run
  let base ← finalizeImport state externalImports {} 0 false false (isModule := true)
  if base.header.moduleNames.any (root.isPrefixOf ·) then
    throw (IO.userError "The starting environment already contains a project module")
  for name in constants.keys do
    if base.toKernelEnv.find? name |>.isSome then
      throw (IO.userError s!"The starting environment already contains {name}")
  -- The compiler emits separate executable implementations for structural
  -- recursion and inductive constructor indices. Replay their logical definitions.
  let mut logical := constants
  let mut companions : Array Name := #[]
  for (name, info) in constants.toList do
    if info.isUnsafe || info.isPartial then
      let .defnInfo _ := info | throw (IO.userError s!"Unexpected nondefinition {name}")
      let expected : Bool := match name with
        | .str _ "_unsafe_rec" => info.isPartial && !info.isUnsafe
        | .str (.str inductiveName "ctorIdx") "_impl" =>
          info.isUnsafe && !info.isPartial && (constants[inductiveName]?).any (·.isInductive)
        | _ => false
      unless expected do throw (IO.userError s!"Unexpected executable declaration {name}")
      let some logicalDef := constants[name.getPrefix]?
        | throw (IO.userError s!"Missing logical definition for {name}")
      if logicalDef.isUnsafe || logicalDef.isPartial then
        throw (IO.userError s!"Unsafe logical definition {name.getPrefix}")
      companions := companions.push name
      logical := logical.erase name
  IO.println s!"Compiled entries: {constants.size}. Executable compiler companions: {companions.toList}."
  IO.println s!"Replaying {logical.size} logical declarations from {modules.size} project modules."
  (← IO.getStdout).flush
  let checked ← base.toKernelEnv.replay logical
  for name in logical.keys do
    unless (checked.find? name).isSome do
      throw (IO.userError s!"Missing declaration after replay: {name}")
  IO.println s!"Kernel accepted all {modules.size} modules: {modules.toList}."
