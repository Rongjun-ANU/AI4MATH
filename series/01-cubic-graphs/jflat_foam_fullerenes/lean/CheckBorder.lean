/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Border
import JFlat.WebCount
import JFlat.FramePaths
import JFlat.ProjectionCheck

open JFlat JFlat.Disk JFlat.Disk.Spherical JFlat.Disk.Spherical.Fixed

def main : IO Unit := do
  unless doubleCheck do throw (IO.userError "A boundary edge does not occur twice")
  IO.println s!"Verified paired edge occurrences on {marked.length} webs"
  (← IO.getStdout).flush
  unless allBorders do throw (IO.userError "Failed triple-line or midpoint test")
  IO.println s!"Verified boundary traces for {sources.length} paths"
  let p::_ := paths w4 true | throw (IO.userError "Missing W4 path")
  let some (g,s) := construct w4 p | throw (IO.userError "Missing W4 realization")
  let a := table w4 g.net
  let d := Radial.build g
  let n := g.floors.length+1
  if twiceAt w4.tail then throw (IO.userError "Accepted deletion of a vertex")
  if traceTest w4 #[] d s n then throw (IO.userError "Accepted erased vertex coordinates")
  if traceTest w4 a d {s with top := []} n then throw (IO.userError "Accepted erased tags")
  if traceTest w4 a d {s with faces := []} n then throw (IO.userError "Accepted absent owners")
  if traceTest w4 a d s (n+1) then throw (IO.userError "Accepted an empty top slice")
  IO.println "Rejected missing vertex, coordinates, tags, owners and empty top slice"
  (← IO.getStdout).flush
  unless sampled do throw (IO.userError "Missing selected path or wrong column")
  IO.println "Verified selected paths and observed columns of all 13 Gram blocks"
  if appears (paths w4 true) [] then throw (IO.userError "Accepted an empty W4 movie")
  let some t := cFrame | throw (IO.userError "Missing C30 frame")
  let v := t.v 0 0
  let changed := t.values[0]!.set! 0 {v with degree := v.degree + 1}
  if inFrame {t with values := t.values.set! 0 changed} 0 132 then
    throw (IO.userError "Accepted incorrect column degree")
  IO.println "Rejected an empty movie and a changed column degree"
  unless allViews do throw (IO.userError "Invalid projection viewpoint")
  if sight w4 (planes w4) (0,0,0) then throw (IO.userError "Accepted an interior viewpoint")
  if sight w4 ((planes w4).filter (sees (eye w4))) (eye w4) then
    throw (IO.userError "Accepted missing supporting faces")
  IO.println "Checked the eight projections and rejected an interior viewpoint and missing faces"
