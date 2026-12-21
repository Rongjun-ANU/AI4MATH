/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Corners

open JFlat JFlat.Disk JFlat.Disk.Spherical

def main : IO Unit := do
  unless Rays.allFans do throw (IO.userError "Mesh separation failed")
  IO.println s!"Checked {Rays.sources.eraseDups.length} exact ray tables"
  (← IO.getStdout).flush
  let mut total := 0
  let mut seen := 0
  let mut outside := 0
  for ((w,ps),j) in Rays.jobs.zipIdx do
    let mut count := 0
    let mut cuts := 0
    for p in ps do
      let some (g,s) := construct w p | throw (IO.userError "Missing complex")
      let d := Radial.build g
      unless d.valid (Rays.tiles g.net) s && d.matchesSeams s && Radial.stars d do
        throw (IO.userError s!"Invalid spatial incidence in case {j}")
      count := count + d.cells.size
      for (l,z) in g.floors.zip p do
        if z.r.length > 1 && l.panels.any (fun t => t.leaves.contains g.net.rims.head!) then
          cuts := cuts + 1
    if j < marked.length then
      total := total + count
      seen := seen + ps.length
      outside := outside + cuts
    IO.println s!"Case {j} has {ps.length} paths, {count} spatial cells, {cuts} exterior faces"
    (← IO.getStdout).flush
  IO.println s!"Marked totals {seen} paths, {total} spatial cells, {outside} exterior faces"
  IO.println "Checked every nonsingular vertex and every excluded endpoint"
  let p::_ := paths c30 true | throw (IO.userError "No C30 path")
  let some (g,s) := construct c30 p | throw (IO.userError "Missing C30 complex")
  let v := Rays.propose g.net
  let ts := Rays.tiles g.net
  if Rays.valid (v.set! 0 (0,0,0)) ts then throw (IO.userError "Accepted a zero ray")
  let d := Radial.build g
  if ({d with bonds := []} : Radial.Grid).valid ts s then
    throw (IO.userError "Accepted deleted side identifications")
  if ({d with lines := {}} : Radial.Grid).valid ts s then
    throw (IO.userError "Accepted an empty incidence table")
  IO.println "Rejected a zero ray, missing bonds and an empty incidence table"
