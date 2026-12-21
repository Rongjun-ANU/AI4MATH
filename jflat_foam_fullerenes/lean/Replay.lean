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

/-- Load external packages once. No project declaration
may occur in the initial environment. Every safe, total declaration is then
submitted to Lean's kernel through the same replay operation as LeanChecker. -/
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let own ← localModules "JFlat" `JFlat
  unless own.size > 0 do
    throw (IO.userError "Run from the project Lean directory")
  let sources := own.push `JFlat
  let mut imports : Array Import := #[]
  let mut modules : Array (Name × ModuleData) := #[]
  let native : Array Name := #[
    `JFlat.Dodecahedron.checked._native.native_decide.ax_1_1,
    `JFlat.c30_replay._native.native_decide.ax_1_1,
    `JFlat.w4_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.W4Index.checked._native.native_decide.ax_1_1,
    `JFlat.Disk.W4Index.Slice.checked._native.native_decide.ax_1_1,
    `JFlat.Disk.W4Index.Stars.checked._native.native_decide.ax_1_1,
    `JFlat.Disk.Points.checked._native.native_decide.ax_1_1,
    `JFlat.Disk.Points.Block.checked._native.native_decide.ax_1_1,
    `JFlat.Disk.Points.parameters._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Radial.VertexLink.all_stars._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.eight_movies._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.eight_links._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.eight_fans._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.all_drawings._native.native_decide.ax_1_1,
    `JFlat.eval_replay._native.native_decide.ax_1_1,
    `JFlat.surface_examples._native.native_decide.ax_1_1,
    `JFlat.torus_witnesses._native.native_decide.ax_1_1,
    `JFlat.kempe_census._native.native_decide.ax_1_1,
    `JFlat.recorded_census._native.native_decide.ax_1_1,
    `JFlat.k33_calculation._native.native_decide.ax_1_1,
    `JFlat.Disk.disk_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.four_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Dart.printed_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Exhaust.exhaust_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Cells.cells_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.cycles_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Interface.interface_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Parity.parity_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.globe_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.polygon_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.charts_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Rays.fans_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Radial.grids_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Radial.stars_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.fixed_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.rims_replay._native.native_decide.ax_1_1,
    `JFlat.Scalar64.scalar_replay._native.native_decide.ax_1_1,
    `JFlat.KCert.rank_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.pairs_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.border_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.double_checked._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.sampled_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.views_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.replay._native.native_decide.ax_1_1,
    `JFlat.Disk.MarkedInput.CutTests.Oblique.replay._native.native_decide.ax_1_1]
  let mut nativeFound := 0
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
        unless native.contains ci.name do throw (IO.userError s!"Unexpected axiom {ci.name}")
        nativeFound := nativeFound + 1
      if let .thmInfo _ := ci then
        if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Skipped theorem {ci.name}")
        theorems := theorems + 1
    modules := modules.push (m, mod)
  unless nativeFound == native.size && sources.size == 605 do
    throw (IO.userError "Unexpected module or native axiom count")
  IO.println s!"Replaying relative to {nativeFound} native computations."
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
  IO.println s!"Batch replay passed for {own.size} project modules and the entry point."
  env.freeRegions
