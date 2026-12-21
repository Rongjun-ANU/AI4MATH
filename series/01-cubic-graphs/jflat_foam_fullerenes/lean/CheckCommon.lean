/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Rims
import JFlat.PairCheck

open JFlat JFlat.Disk JFlat.Disk.Spherical

def main : IO Unit := do
  unless Fixed.allFixed do throw (IO.userError "Invalid supporting planes or cones")
  IO.println s!"Verified {Fixed.sources.eraseDups.length} meshes in common coordinates"
  (← IO.getStdout).flush
  unless Fixed.allRims do throw (IO.userError "Invalid collar, incidence count or degree")
  IO.println s!"Verified {Fixed.sources.length} labelled collars, subdivisions and degrees"
  unless allPairs do throw (IO.userError "Mismatched two-color parity at a marked corner")
  IO.println "Verified shared boundary parities for all marked paths and colors"
  let p::_ := paths c30 true | throw (IO.userError "Missing C30 path")
  let some (g,s) := construct c30 p | throw (IO.userError "Missing C30 complex")
  let v := Fixed.table c30 g.net
  let ts := Rays.tiles g.net
  let d := Radial.build g
  let n := g.floors.length+1
  if Fixed.supports v [] ts then throw (IO.userError "Accepted absent supporting planes")
  if Fixed.collar c30 v d {s with top := s.top.tail} n then
    throw (IO.userError "Accepted a missing edge tag")
  if Fixed.collar c30 v d s (n-1) then throw (IO.userError "Accepted a lowered top")
  if Fixed.preserves d {s with sites := s.sites.tail} p then
    throw (IO.userError "Accepted a missing vertex")
  if Fixed.preserves {d with lines := {}} s p then
    throw (IO.userError "Accepted an erased singular locus")
  IO.println "Rejected missing planes, an edge tag, a vertex, a lowered top and erased triple lines"
