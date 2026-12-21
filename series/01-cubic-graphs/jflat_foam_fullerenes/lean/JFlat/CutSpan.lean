/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CutSamples
import JFlat.CutTransfer

/-! A prepared undivided row is the class of one actual word. This
also accounts for the choice of a representative in Placed.reps.
The four Gram certificates then suffice to restrict all testers. -/
namespace JFlat.Disk.MarkedInput.CutTests
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint Unbounded.Shell.Joint.Tables
open Standard Standard.Slab Standard.Slab.WebObject
open Cellular.Intrinsic Film.Boundary
variable {w : Web} {b : Bool} {V : View w} {m : (w,b) ∈ Disk.marked}
open W4Index JFlat.Boundary.Restriction
variable {t : Frame} {j n : ℕ} {A : Boundary} {K : Type} [Field K] {R : Roots K}
  {D : Form R A (size t j)} {U : Rows t j n}

theorem single_row (Z : Placed D U) (l : Z.Lifts) (p : t.prepared j n false = true)
    (i : Fin n) : ∃ u, A.classOf (Z.reps l i) = A.classOf (A.gen (Z.part i u)) := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp p).2 i (List.mem_finRange i)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have nd := Bool.eq_false_iff.mpr (undivided p i)
  have len : (t.original j i.val).terms.length = 1 := by simpa [nd] using h.1.1.2
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp len
  let u : Supported.Index (t.original j i.val) := ⟨a,by simp [ha]⟩
  have one : Z.pieces i = [Z.part i u] := by
    obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp
      (show (Z.pieces i).length = 1 by simp [Placed.pieces,len])
    have k : Z.part i u ∈ Z.pieces i :=
      List.mem_map.mpr ⟨u,List.mem_attach _ _,rfl⟩
    rw [hx,List.mem_singleton] at k
    rwa [k]
  have delay : Rows.delay i.val t j = 0 := by simp [Rows.delay,offset,nd]
  refine ⟨u,?_⟩
  apply A.inspect_injective
  funext y
  have mult : D.Multiple (Rows.delay i.val t j) (Form.sum A (Z.pieces i)) (Z.reps l i) :=
    (Z.available l i).choose_spec
  have e := mult (A.gen y) 0
  rw [delay,ite_eq_left le_rfl,Nat.sub_zero,D.zero,D.zero,inspect_test,inspect_test,one] at e
  simpa only [Form.sum,List.map_singleton,List.sum_singleton] using e.symm

variable {G : Geometry t.input} {X : View t.input.web[j]!} {M : Active t.input j}
  {B : Mat n n}

theorem Site.full (S : Site X M.marked)
    (r : Site.Realizes (V:=X) (b:=j == 0)) (P : Points.Expansion (familyAt G X M.marked))
    (cap : P.law.Rank (enumerate t.input.web[j]!).size) (card : t.input.colors[j]!.size = n)
    (U : Rows t j n) (p : t.prepared j n false = true)
    (g : U.closedGram Scalar64.roots B) (rank : Matrix.rank B = n) :
    Full (A:=P.law.boundary) (S.pick G) := by
  let Z := P.law.place U (contains M U)
  have l : Z.Lifts := fun i hi => False.elim (undivided p i hi)
  have bound : P.law.boundary.Bound n :=
    reduced_bound (P.law.bound (by rw [← card,M.colors]; exact cap))
  refine ⟨symmetric M.marked P,of_sample _ (P.law.boundary.saturation bound
    (Z.gram l g) rank).1.2 ?_⟩
  intro i
  obtain ⟨u,e⟩ := single_row Z l p i
  obtain ⟨A,_,eq⟩ := S.supported P.law r (U.supported i) u (Z.part i u) rfl
  exact ⟨S.cut A,e.trans eq⟩

end
end JFlat.Disk.MarkedInput.CutTests
