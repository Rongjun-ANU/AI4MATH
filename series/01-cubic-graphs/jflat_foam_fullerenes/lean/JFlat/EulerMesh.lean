/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SignedMesh

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
noncomputable section
open Set Topology Rays
open scoped Classical

/-! The V−E+F count on a closed subcomplex depends only on its
underlying subset, even if the two triangulations have unrelated
vertices and edges. -/

def Uncut (S U : Piece) := ∀ x ∈ U, x ∈ S → U ⊆ S

theorem count_pieces {S : Piece} (c : IsClosed S) (l : List Signed)
    (a : ∀ u ∈ l, Simplex u.1 u.2) (b : ∀ u ∈ l, Uncut S u.1) :
    Sweep.Measure 2 (fun x => if x ∈ S then multiplicity l x else 0) (tally S l) := by
  induction l with
  | nil =>
    simpa [tally,multiplicity] using Sweep.zero 2
  | cons u l ih =>
    have v := ih (fun z m => a z (by simp [m])) (fun z m => b z (by simp [m]))
    have r : Sweep.Measure 2 (fun x => if x ∈ S then Sweep.char u.1 x else 0)
        (if closure u.1 ⊆ S then u.2 else 0) := by
      split
      · rename_i h
        convert (a u (by simp)).weight using 1
        ext x
        by_cases e : x ∈ u.1
        · exact ite_eq_left (h (subset_closure e))
        · simp [Sweep.char,e]
      · rename_i h
        convert Sweep.zero 2 using 1
        ext x
        by_cases e : x ∈ u.1
        · have n : x ∉ S := fun m => h (closure_minimal (b u (by simp) x e m) c)
          exact ite_eq_right n
        · simp [Sweep.char,e]
    convert r.add v using 1
    · ext x
      by_cases h : x ∈ S <;> simp [multiplicity,h]
    · simp [tally]

theorem count_union {S T : Piece} (c : IsClosed S) (l : List Signed)
    (a : ∀ u ∈ l, Simplex u.1 u.2) (b : ∀ u ∈ l, Uncut S u.1)
    (m : multiplicity l = Sweep.char T) :
    Sweep.Measure 2 (Sweep.char (S ∩ T)) (tally S l) := by
  have g := count_pieces c l a b
  rw [m] at g
  convert g using 1
  ext x
  by_cases h : x ∈ S <;> simp [Sweep.char,h]

theorem Mesh.euler_measure {M : Mesh} {S : Piece} (p : M.Strata S) :
    Sweep.Measure 2 (Sweep.char (S ∩ M.support)) (M.euler S) := by
  rw [← M.by_cells]
  exact count_union p.1 _ M.simple (fun u m => p.2 _ (M.signed_mem u m)) M.once

theorem Mesh.independent {M N : Mesh} {S T : Piece} (p : M.Strata S) (q : N.Strata T)
    (e : S ∩ M.support = T ∩ N.support) : M.euler S = N.euler T := by
  have h := euler_measure p
  rw [e] at h
  exact h.unique (euler_measure q)

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
