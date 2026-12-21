-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import LeanChecker
open Lean in
#eval do
  initSearchPath (← findSysroot)
  let some name ← IO.getEnv "CYCLIC_REPLAY" | throw (IO.userError "Use replay.sh")
  replayFromImports name.toName
  IO.println s!"Replayed {name}"
