/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.C30
import JFlat.W4
import JFlat.K33
import JFlat.Census
import JFlat.Torus
import JFlat.Compare
import JFlat.IndexCheck
import JFlat.Dart
import JFlat.Cells
import JFlat.Cycles
import JFlat.Interfaces
import JFlat.Parity
import JFlat.Polygons
import JFlat.Rechart

open JFlat

/-- Recompute the finite predicates even on a cached Lake build. Emit a
stable column stream for comparison with the Round 9 reference. -/
private def requireCheck (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"Failed {label}")
  (← IO.getStderr).putStrLn s!"Passed {label}"

private def output (m : Maps) : IO Unit := IO.println (m.toList.map Array.toList)

def main : IO Unit := do
  requireCheck "evaluation matrices" (fieldOK && points.length == 15 &&
    (List.range 22).all evalOK)
  requireCheck "surface examples" surfaceOK
  requireCheck "K3,3 matrices" (kGram == some kPrinted && rankOK 6 6 6 kPrinted)
  requireCheck "torus witnesses" (torusReplay torusData)
  requireCheck "Kempe classes" (kempeReplay rotationData kempeData)
  requireCheck "census tables" (censusOK planarData kempeData &&
    edgesOK planarData edgeData gradeData)
  let some c := c30FromRotation | throw (IO.userError "C30 construction failed")
  requireCheck "C30#2" (c30Check (some c) && c30UnitCheck c30UnitFromRotation)
  let some w := w4FromRotation | throw (IO.userError "W4 construction failed")
  requireCheck "W4" (w4Check (some w))
  let some (raw,_,lifted) := Disk.wFrames | throw (IO.userError "missing raw W4 frame")
  requireCheck "W4 unit pairings, weights, radical columns and degree count"
    (Disk.W4Index.check raw w && Disk.W4Index.sameNumerator raw lifted)
  let badGram := w.unit.g.modify 0 fun g => g.modify 127 fun v => v ^^^ 1
  let changed := {w with unit := {w.unit with g := badGram}}
  requireCheck "rejection of a changed W4 unit Gram entry"
    (!(Disk.W4Index.check raw changed))
  let noTerms := lifted.words.modify 0 fun a => a.modify 127 fun e => {e with terms := []}
  requireCheck "rejection of a changed W4 lift numerator"
    (!(Disk.W4Index.sameNumerator raw {lifted with words := noTerms}))
  let badDegrees := raw.values.modify 0 fun a => a.modify 178 fun c =>
    {c with degree := c.degree - 6}
  requireCheck "rejection of a premature degree-five division"
    (!(Disk.W4Index.check {raw with values := badDegrees} w))
  requireCheck "rejection of a negative or fractional E exponent"
    (!(Disk.W4Index.allowed (-6)) && !(Disk.W4Index.allowed 5))
  requireCheck "disk sectors, facet quotients and Euler contributions" Disk.allChecked
  requireCheck "F4 closed pairings and marked lifts" Disk.passes
  requireCheck "W4 dart relabeling, zipped sources and the printed minor" Disk.Dart.confirm
  requireCheck "exhaustive Tait enumeration on all eight marked corners" Disk.Exhaust.verified
  requireCheck "page and seam Euler counts" Disk.Cells.allModels
  requireCheck "homogeneous cycles and dual tests" Disk.cycleCheck
  requireCheck "all exterior matches for each saddle" Disk.Interface.verified
  requireCheck "closed Euler parities at all marked interfaces" Disk.Parity.verified
  requireCheck "spherical meshes, links, facet components and geometric records"
    Disk.Spherical.allGlobe
  requireCheck "closed boundary cycles and site incidences of all polygon sheets"
    Disk.Spherical.allPolygons
  requireCheck "complementary disks at all moves and caps" Disk.Spherical.allCharts
  let paints := (enumerate w4).toList
  requireCheck "rejection of an omitted coloring" (!(Disk.Exhaust.verify w4 paints.tail))
  requireCheck "rejection of a duplicate coloring"
    (!(Disk.Exhaust.verify w4 (paints ++ paints.take 1)))
  let some frame := Disk.cFrame | throw (IO.userError "missing C30 frame")
  let tags := Disk.Parity.table frame.input 0
  let badTags := tags.map fun v => (v.1 + 1,v.2)
  requireCheck "rejection of shifted boundary parity at a saddle"
    (!(Disk.Parity.edge frame.input 0 badTags (Disk.Parity.table frame.input 1)))
  requireCheck "rejection of shifted parity on disk words"
    (!(frame.words[0]!.toList.all (Disk.Parity.tested frame.input 0 badTags)))
  let shortened := frame.links.modify 0 (fun ls => ls.pop)
  requireCheck "rejection of a missing saddle match"
    (!(Disk.Interface.check {frame with links := shortened} 0))
  let changed := frame.links.modify 1 (fun ls => ls.modify 0 (fun e => {e with factor := 0}))
  requireCheck "rejection of a zero saddle factor"
    (!(Disk.Interface.check {frame with links := changed} 1))
  let yy := frame.values[1]!
  let ds := Disk.cProfile.y
  let rep := Disk.propose 222 204 c.d[0]! c.d[1]! yy ds
  requireCheck "rejection of a zeroed homology test"
    (!({rep with tests := zeros 222} : Disk.Representatives).check 132 222 c.d[0]! c.d[1]! yy ds)
  requireCheck "rejection of an incorrect cycle degree"
    (!(rep.check 132 222 c.d[0]! c.d[1]! yy #[4,3]))
  let p::_ := paths c30 true | throw (IO.userError "No C30 paths")
  let some (globe,sheets) := Disk.Spherical.construct c30 p |
    throw (IO.userError "No C30 spherical realization")
  let pos := Disk.Spherical.positions globe
  let floor::_ := globe.floors | throw (IO.userError "No C30 panels")
  let some step := Disk.Spherical.adapt globe.net floor |
    throw (IO.userError "No C30 complementary disk")
  requireCheck "rejection of a pole in the move disk"
    (!(Disk.Spherical.Split.valid globe.net floor {step with pole := step.patch.leaves.head!}))
  requireCheck "rejection of a duplicated disk instead of a complement"
    (!(Disk.Spherical.Split.valid globe.net floor {step with rest := step.patch}))
  requireCheck "rejection of a missing polygon edge"
    (!(Disk.Spherical.coherent sheets {pos with tips := pos.tips.tail}))
  requireCheck "rejection of erased regular sheet adjacencies"
    (!(Disk.Spherical.compare c30 p {sheets with lines := []}))
  requireCheck "rejection of an orphan sheet"
    (!(Disk.Spherical.compare c30 p {sheets with faces := 1 :: sheets.faces}))
  let probe := Disk.Dart.secondProbe
  let some (_,dotted) := Disk.Spherical.construct w4 probe |
    throw (IO.userError "Missing W4 second probe")
  requireCheck "detected a false extension if the boundary restriction is omitted"
    ((enumerate w4).toList.any fun c =>
      let col := Disk.Spherical.shade dotted c
      (Disk.Spherical.measure dotted col).isSome &&
      (Disk.Spherical.read dotted c).isNone && (Disk.sewn probe c).isNone)
  let z::zs := p | throw (IO.userError "Empty C30 path")
  let early := { z with cap := 1 }
  let crossing := { z with x := z.r ++ z.x.tail }
  requireCheck "rejection of an early cap" (!(Disk.checked c30 true (early::zs)))
  requireCheck "rejection of a rim edge as an exterior port"
    (!(Disk.checked c30 true (crossing::zs)))
  requireCheck "rejection of a missing terminal disk" (!(Disk.checked c30 true p.dropLast))
  let corrupt := c.p.modify 0 fun a => a.modify 0 (fun n => n ^^^ 1)
  requireCheck "rejection of a changed pairing bit"
    (!({ c with p := corrupt } : Square).closedOK cDims)
  requireCheck "rejection of a zeroed K3,3 column"
    (!(rankOK 6 6 6 (kPrinted.set! 0 0)))
  output c.g
  output c.p
  output w.unit.g
  output w.unit.d
  IO.println w.block.toList
  IO.println w.minor.toList
