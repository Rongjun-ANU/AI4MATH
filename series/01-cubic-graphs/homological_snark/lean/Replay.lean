import LeanChecker

/-! Replay one module by its exact name, against its compiled imports.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open Lean in
#eval do
  initSearchPath (← findSysroot)
  let some name ← IO.getEnv "HS_REPLAY_MODULE"
    | throw (IO.userError "Run lake env sh replay.sh, or set HS_REPLAY_MODULE to a module name.")
  replayFromImports name.toName
  IO.println s!"Replayed {name}"
