import SATG.Main
import Lean.Util.FoldConsts

/- Read-only query of imported constants and their direct dependencies.
   KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz · 23 December 2026 -/
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for n in env.header.moduleNames, m in env.header.moduleData do
    if (`SATG).isPrefixOf n || (`CslibFrontier).isPrefixOf n || (`Cslib).isPrefixOf n then
      for c in m.constants do
        let deps := c.getUsedConstantsAsSet.toList.map (·.toString)
        IO.println <| String.intercalate "\t" (["CONST", n.toString, c.name.toString] ++ deps)
