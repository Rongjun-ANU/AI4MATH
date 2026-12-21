/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Rays
open JFlat JFlat.Disk JFlat.Disk.Spherical
def main : IO Unit := do
  for (w,_) in marked do
    let some m := mesh w | throw (IO.userError "mesh")
    IO.println (w.map labels,m.rims.map fun l => l.map (· / 3))
