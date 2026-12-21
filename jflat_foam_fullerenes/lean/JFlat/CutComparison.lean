/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MarkedWord

/-! The specialization gives the entire pairing with a tester at degree
zero. If no boundary coloring passes, every pairing vanishes in every
degree. No choice of degree for a zero state is needed. -/
namespace JFlat.Disk.MarkedInput.CutTests
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint Unbounded.Shell.Joint.Tables
open Standard Standard.Slab Standard.Slab.WebObject
variable {w : Web} {b : Bool} {e : Expression} {V : View w}
  {C : Ordinary.Family V} {K : Type} [Field K] {R : Roots K}
  (L : C.ClosedLaw R)

theorem unit (x y : C.Generator) :
    binary (K:=K) (unitValue (L.poly x y)) = Roots.scalar (enumerate w).size
      (R.entriesOf x.val.entries) (R.entriesOf y.val.entries) :=
  (L.value x y).symm.trans
    (R.cut_formula ((L.cuts rfl).split x y) ((L.cuts rfl).closed.even x y))

theorem same_state (x y : C.Generator)
    (eq : ∀ i, i < (enumerate w).size →
      R.entriesOf x.val.entries i = R.entriesOf y.val.entries i)
    (grade : x.val.degree = y.val.degree ∨
      ∀ i, i < (enumerate w).size → R.entriesOf x.val.entries i = 0) :
    L.boundary.classOf (L.boundary.gen x) = L.boundary.classOf (L.boundary.gen y) := by
  apply (L.boundary.class_eq _ _).mpr
  intro (z : C.Generator)
  rw [L.boundary.close_gen x,L.boundary.close_gen y]
  change L.poly x z 0 = L.poly y z 0
  rw [constant_term (L.homogeneous x z),constant_term (L.homogeneous y z)]
  have val : unitValue (L.poly x z) = unitValue (L.poly y z) := by
    apply binary_injective (K:=K)
    rw [unit L,unit L]
    unfold Roots.scalar
    congr 1
    exact List.map_congr_left fun i hi => by rw [eq i (List.mem_range.mp hi)]
  rw [← val]
  rcases grade with h|h
  · rw [h]
  · have zero : unitValue (L.poly x z) = 0 := by
      apply binary_injective (K:=K)
      rw [unit L]
      simp only [binary,ite_true,Roots.scalar]
      apply List.sum_eq_zero
      intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      rw [h _ (List.mem_range.mp hi),zero_mul]
    simp [zero]

theorem enumerated {i : ℕ} (hi : i < (enumerate w).size) :
    (enumerate w)[i]! ∈ (enumerate w).toList := by
  rw [getElem!_pos (enumerate w) i hi]
  exact Array.getElem_mem_toList hi

theorem exhibit_entries (P : Supported w b e) (u : Supported.Index e)
    (V : View w) (R : Roots K) (i : ℕ) (hi : i < (enumerate w).size) :
    R.entriesOf (P.exhibit V u).entries i =
      (atCube R).coordinate u.val.path (enumerate w)[i]! u.val.dots := by
  have hc := enumerated hi
  have hp := P.paths _ u.property
  rw [Roots.entriesOf,P.records_eq V u,Supported.summand,dite_eq_left hi,Aligned.cellsOf_eq]
  change R.total (P.tableOf u i) = _
  rw [P.table_entry u hi,(Cells.cell_formula P.marked hp hc).2,
    ← ((all_supports P.marked hp).2.2 _ hc).1,R.disk_sum,cube_coordinate,R.weight]

end
end JFlat.Disk.MarkedInput.CutTests
