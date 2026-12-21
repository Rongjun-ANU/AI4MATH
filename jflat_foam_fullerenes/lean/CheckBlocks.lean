/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.WordBlock

/-! Recompute the W4 degree pairing directly on the word vectors
at both points. Exercise the fixed minor and the basis checks on
damaged data as well. -/
open JFlat JFlat.Disk JFlat.Disk.Points

private def checkBlock (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"Failed {label}")
  IO.println s!"Passed {label}"
  (← IO.getStdout).flush

def main : IO Unit := do
  let some (t,u,v) := wFrames | throw (IO.userError "Missing W4 frames")
  let some z := w4FromRotation | throw (IO.userError "Missing W4 block")
  let s := Block.propose t.input
  checkBlock "W4 word pairings at x and y, spans and fixed minor"
    (Block.run (some (t,u,v)) (some z))
  IO.println s!"Source indices {Array.ofFn fun i => (Block.sourceIndex i).val}"
  IO.println s!"Test indices {Array.ofFn fun i => (Block.testIndex i).val}"
  IO.println s!"Minor columns {Block.extract s z.block}"
  let dup := {s with rows := fun i => if i.val == 1 then s.rows 0 else s.rows i}
  checkBlock "rejection of a repeated test" (!Block.witness dup z.block)
  let erased := z.block.set! (Block.sourceIndex 0).val 0
  checkBlock "rejection of an erased source column" (!Block.witness s erased)
  let fake := {s with cols := fun i => if i.val == 1 then s.cols 0 else s.cols i}
  checkBlock "rejection of a repeated source" (!Block.witness fake z.block)
  let w := Block.lists t.input
  let bad := {w with neg := fun i => if i.val == 0 then w.pos 0 else w.neg i}
  checkBlock "rejection of a word of the wrong degree" (!Block.check t.input bad z.block s)
  let A : M 180 2 := Matrix.of fun i j => if i.val == j.val then 1 else 0
  checkBlock "source span control" (Block.spanning A (id : Fin 2 → Fin 2))
  checkBlock "rejection of a proper subspace" (!(Block.spanning A (fun _ : Fin 1 => (0 : Fin 2))))
