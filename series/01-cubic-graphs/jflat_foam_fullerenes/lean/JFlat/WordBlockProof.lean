/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.WordBlock
import JFlat.RankTransport

/-! Soundness of the additional W4 word checks. Recover the two
field products and the ranks of the indicated submatrices without
using a closed polynomiality hypothesis. -/
namespace JFlat.Disk.Points.Block
noncomputable section
open Matrix Spherical.Fixed

theorem lift_eq (m n : ℕ) (b : Bits) : liftBits m n b = (decode m n b).map bits := by
  ext i j : 1
  simp only [liftBits,of_apply,Matrix.map_apply,decode,digit]
  split <;> simp

structure Spans {n k : ℕ} (A : M 180 n) (p : Fin k → Fin n) : Prop where
  selected : (A.submatrix id p).rank = k
  basis : ∃ C : M k n, A = A.submatrix id p * C
  total : A.rank = k

theorem basis_of_check {n k : ℕ} {A : M 180 n} {p : Fin k → Fin n} (h : spanning A p = true) :
    Spans A p := by
  simp only [spanning,equal_iff,tabulate_eq,times_eq,Bool.and_eq_true] at h
  have e := rank_of_left h.1
  refine ⟨e,⟨_,h.2.symm⟩,?_⟩
  have lo := A.rank_submatrix_le id p
  have hi := rank_mul_le_left (A.submatrix id p) (matrix (proposal (A.submatrix id p)) * A)
  rw [h.2,e] at hi
  exact Nat.le_antisymm hi (e ▸ lo)

variable {a : Input} {w : Lists} {b : Bits} {s : Pick}

def product (cs : Array Paint) (w : Lists) (p : Point) :=
  (vectors cs p w.pos)ᵀ * vectors cs p w.neg

theorem witness_ok (h : witness s b = true) :
    s.rows ∘ test = testIndex ∧ s.cols ∘ source = sourceIndex ∧
    ((decode 432 324 b).submatrix testIndex sourceIndex).rank = 19 := by
  simp only [witness,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,forall_const,
    beq_iff_eq,equal_iff,lift_eq] at h
  have k : (decode 432 324 b).submatrix testIndex sourceIndex =
      decode 19 19 (extract s b) := by
    ext i j : 1
    apply bits.injective
    exact congrFun (congrFun h.2 i) j
  exact ⟨funext fun i => (h.1.1 i).1, funext fun i => (h.1.1 i).2, k ▸ rank_sound h.1.2⟩

structure Values (cs : Array Paint) (w : Lists) (s : Pick) (b : Bits) : Prop where
  atX : product cs w x = (decode 432 324 b).map bits
  atY : product cs w y = (decode 432 324 b).map bits
  left : Spans (vectors cs x w.neg) s.cols
  right : Spans (vectors cs x w.pos) s.rows
  small : (decode 432 324 b).submatrix s.rows s.cols = decode 49 30 (cut s b)
  fixed : s.rows ∘ test = testIndex ∧ s.cols ∘ source = sourceIndex ∧
    ((decode 432 324 b).submatrix testIndex sourceIndex).rank = 19
  lower : (decode 49 30 (cut s b)).rank = 19

structure Valid (a : Input) (w : Lists) : Prop where
  sizes : (wordsAt a (-1)).size = 324 ∧ (wordsAt a 1).size = 432
  neg : ∀ i, Supported a.web[0]! true (one (w.neg i)) ∧ (w.neg i).deg = -1
  pos : ∀ i, Supported a.web[0]! true (one (w.pos i)) ∧ (w.pos i).deg = 1

theorem sound (h : check a w b s = true) : Valid a w ∧ Values a.colors[0]! w s b := by
  simp only [check,compare,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,
    forall_const,List.contains_iff_mem,beq_iff_eq,tabulate_eq,equal_iff,times_eq,
    lift_eq,and_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨l,r⟩,m⟩,u⟩,v⟩,k⟩,witnessed⟩,e⟩,hx,L,R⟩,hy⟩ := h
  refine ⟨⟨⟨l,r⟩,fun i => ⟨support m (u i).1,(u i).2⟩,fun i =>
    ⟨support m (v i).1,(v i).2⟩⟩,hx,hy,basis_of_check L,basis_of_check R,?_,witness_ok witnessed,rank_sound k⟩
  ext i j : 1
  apply bits.injective
  exact congrFun (congrFun e i) j

theorem Values.ranks {cs : Array Paint} (h : Values cs w s b) (r : (decode 432 324 b).rank = 19)
    (p : Point) (hp : p = x ∨ p = y) :
    (product cs w p).rank = 19 ∧ ((product cs w p).submatrix s.rows s.cols).rank = 19 := by
  have e : product cs w p = (decode 432 324 b).map bits := by
    rcases hp with rfl|rfl
    · exact h.atX
    · exact h.atY
  rw [e,Samples.extend,r]
  change 19 = 19 ∧ (((decode 432 324 b).submatrix s.rows s.cols).map bits).rank = 19
  rw [Samples.extend,h.small,h.lower]
  exact ⟨rfl,rfl⟩

end
end JFlat.Disk.Points.Block
