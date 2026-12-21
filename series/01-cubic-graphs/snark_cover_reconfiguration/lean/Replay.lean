-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import LeanChecker

-- Replay one project module against exactly its compiled imports.
open Lean in
#eval do
  initSearchPath (← findSysroot)
  let some m ← IO.getEnv "FLOWER_REPLAY_MODULE"
    | throw (IO.userError "Run lake env sh replay.sh")
  replayFromImports m.toName
  IO.println s!"Replayed {m}"
