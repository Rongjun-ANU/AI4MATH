/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.WordBlockProof
import JFlat.TwoPointMatrices

/-! Both finite blocks consist of the pairings of the projected disks
themselves. Only the last step to ordinary binary values uses the
closed formula, and only at the source of the W4 square. -/
namespace JFlat.Disk.MarkedInput
noncomputable section
open Matrix Spherical.Fixed Spherical.Fixed.Ordinary Points

variable {t u v : Frame} (p : wFrames = some (t,u,v))

def fromWord {d : ℤ} (a : Word)
    (h : Supported t.input.web[0]! true (one a) ∧ a.deg = d) : IncomingAt p d :=
  ⟨⟨h.1.exhibit (w_geometry p).x (token a),.disk h.1 (token a)⟩,
    (h.1.exhibit_degree _ (token a)).trans h.2⟩

theorem fromWord_entry {d : ℤ} (a : Word)
    (h : Supported t.input.web[0]! true (one a) ∧ a.deg = d) (z : Point) (i : Fin 180) :
    let G := w_geometry p
    let m := (w_corners p).x.marked
    let C := (Cellular.sources G).family G.x m
    Expansion.observe C z ((fromWord p a h).val.forget m) i =
      entry z a (t.input.colors[0]!)[i.val]! := by
  let G := w_geometry p
  let C := (Cellular.sources G).family G.x (w_corners p).x.marked
  have inc : Includes C true := fun P k => Registered.disk P k
  rw [(Points.actual p).colors]
  exact realize_entry (a:=t.input) inc (Points.actual p).dim h.1 z i

variable {w : Block.Lists} (h : Block.Valid t.input w)
def sourcesAt (j : Fin 324) := fromWord p (w.neg j) (h.neg j)
def testsAt (i : Fin 432) := fromWord p (w.pos i) (h.pos i)

theorem word_matrix (z : Point) :
    fieldMatrix p (sourcesAt p h) (testsAt p h) z = Block.product t.input.colors[0]! w z := by
  ext i j : 1
  simp only [fieldMatrix,of_apply,sourcesAt,testsAt,Block.product,Matrix.mul_apply,
    transpose_apply,vectors,dotProduct,fromWord_entry]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem ordinary_block {s : Block.Pick} {b : Bits} (k : Block.Values t.input.colors[0]! w s b)
    (H : Cellular.Foam.FormulaAt (w_geometry p) (w_geometry p).x) :
    binaryMatrix p (sourcesAt p h) (testsAt p h) = decode 432 324 b := by
  have e := entrywise p (sourcesAt p h) (testsAt p h) (ordinary_points p H) x (.inl rfl)
  rw [word_matrix,k.atX] at e
  ext i j : 1
  apply bits.injective
  exact congrFun (congrFun e.symm i) j

def WordBlocks :=
  let w := Block.lists t.input
  let s := Block.propose t.input
  ∃ (z : WResult) (h : Block.Valid t.input w),
    w4FromRotation = some z ∧ Block.Values t.input.colors[0]! w s z.block ∧
    (∀ q, q = x ∨ q = y →
      let B := fieldMatrix p (sourcesAt p h) (testsAt p h) q
      B = (decode 432 324 z.block).map bits ∧ B.rank = 19 ∧ (B.submatrix s.rows s.cols).rank = 19) ∧
    ∀ _H : Cellular.Foam.FormulaAt (w_geometry p) (w_geometry p).x,
      let B := binaryMatrix p (sourcesAt p h) (testsAt p h)
      B = decode 432 324 z.block ∧ B.rank = 19 ∧ (B.submatrix s.rows s.cols).rank = 19

theorem word_blocks_of_check (ok : Block.run wFrames w4FromRotation = true) : WordBlocks p := by
  obtain ⟨z,e,r⟩ := w4_certificate
  rw [p,e] at ok
  obtain ⟨h,k⟩ := Block.sound (a:=t.input) (w:=Block.lists t.input) (b:=z.block)
    (s:=Block.propose t.input) ok
  refine ⟨z,h,e,k,?_,?_⟩
  · intro q hq
    dsimp only
    rw [word_matrix]
    refine ⟨?_,k.ranks r.fullBlock q hq⟩
    rcases hq with rfl | rfl
    · exact k.atX
    · exact k.atY
  · intro H
    dsimp only
    rw [ordinary_block p h k H,k.small]
    exact ⟨rfl,r.fullBlock,k.lower⟩

theorem word_blocks : WordBlocks p := word_blocks_of_check p Block.checked

end
end JFlat.Disk.MarkedInput
