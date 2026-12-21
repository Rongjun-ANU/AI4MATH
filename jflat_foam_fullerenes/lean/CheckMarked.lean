/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PointScalar
import JFlat.RadialCheck
import JFlat.MarkedTurns
import JFlat.SewnRealization
import JFlat.MarkedPaths
import JFlat.CutW4Data
import JFlat.StripLinkData

/-! Recompute the marked certificates on a cached build and perturb
the inputs to test rejection. -/
open JFlat JFlat.Disk JFlat.Disk.Spherical
open JFlat.Disk.Spherical.Fixed.Ordinary.Sewn
open JFlat.Disk.Unbounded.Shell.Joint
open JFlat.Disk.MarkedInput.CutTests

private def requireMarked (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"Failed {label}")
  IO.println s!"Passed {label}"
  (← IO.getStdout).flush

private def regular (p : Points.Point) : Bool :=
  @decide p.regular (by unfold Points.Point.regular; infer_instance)

private def geometry (a : Input) (s : Int) (r : Spherical.Ring) : IO Unit := do
  requireMarked "orientation and exterior labels" (Film.Boundary.all a s r)
  requireMarked "rejection of a reversed orientation" (!(Film.Boundary.all a (-s) r))
  requireMarked "rejection of a missing exterior side" (!(Film.Boundary.all a s r.tail))
  requireMarked "embedded strips and two product collars" (Film.verifyFour a)
  requireMarked "strip links, branches and retained cells" (Film.linksFour a)
  requireMarked "ordinary pointed fans at interior strip vertices" (Film.allFans a)
  let A :: S := Film.scene a 0 | throw (IO.userError "Missing triangle")
  requireMarked "rejection of a degenerate triangle"
    (!(Film.test ({A with q := A.p} :: S)))
  requireMarked "rejection of a duplicated triangle" (!(Film.named (A :: A :: S)))
  let sizes := (List.range 4).map fun j => (Film.scene a j).length
  IO.println s!"Triangles per strip {sizes}"

def main : IO Unit := do
  let x := Points.x
  let y := Points.y
  requireMarked "two regular points and their symmetric coordinates"
    (decide (x.symm = (Scalar64.word 35,Scalar64.word 37,Scalar64.word 11) ∧
      y.symm = (0,0,1)) && regular x && regular y)
  requireMarked "rejection of coincident roots" (!(regular {x with b := x.a}))
  requireMarked "two-point cellular Gram and span ranks" (Points.run wFrames)
  requireMarked "rejection of a singular matrix" (!(Points.full (0 : Points.M 2 2)))
  requireMarked "all subdivided disk links" Radial.VertexLink.all
  requireMarked "rejection of a dangling link"
    (Germ.scan [1,2,3] [(1,2),(2,3)]).isNone
  requireMarked "rejection of a tetrahedral link as a seam"
    (!(Local.SimpleLink.verify (Local.SimpleLink.target .tetra) .seam))
  requireMarked "rejection of an open path as a sheet"
    (!(Local.SimpleLink.verify [(0,1),(1,2),(2,3)] .regular))
  geometry (Film.baseInput JFlat.c30 15) 1 Film.Boundary.pentagon
  geometry (Film.baseInput JFlat.w4 4) 1 Film.Boundary.hexagon
  requireMarked "sphere tables, relabelled histories and coloring records" Tables.markedData
  let w := (Film.baseInput JFlat.c30 15).web[0]!
  let some p := (paths w true).head? | throw (IO.userError "Missing marked path")
  let q := Tables.renamed id p
  requireMarked "rejection of a missing face" (!(Tables.verify w (Tables.propose w).tail))
  requireMarked "rejection of a missing terminal cap" (!(Tables.walk w true q.dropLast))
  let some (a,b,c) := wFrames | throw (IO.userError "Missing W4 frames")
  requireMarked "W4 word counts, initial smoothing and adjacent degree gaps"
    (Oblique.verify (some (a,b,c)))
  let col := b.v 1 0
  let vs := b.values.modify 1 fun v => v.modify 0 fun _ => { col with degree := -6 }
  requireMarked "rejection of degree minus six at the first adjacent corner"
    (!(Oblique.verify (some (a,{b with values := vs},c))))
