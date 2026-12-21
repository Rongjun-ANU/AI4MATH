/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MeshColors

/-! Count the closed simplices in the retained subset itself. The count
is the simplicial Euler characteristic of a subcomplex, with the
singular arcs and the boundary counted once. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh
noncomputable section
open Set Topology Rays
open scoped Classical

def number (S : Piece) (l : List Piece) : ℤ := l.countP fun U => decide (closure U ⊆ S)

variable (M : Mesh)

def euler (S : Piece) : ℤ :=
  number S M.vertices - number S M.wires + number S M.tiles

def cells : Tester.Cells (Components M.regular) :=
  ⟨M.vertices.map M.label,M.wires.map M.label,M.tiles.attach.map M.owner⟩

theorem singular_closed : IsClosed M.singular := by
  let _ : Finite M.Wire := M.wires.finite_toSet
  have e : M.singular = ⋃ E : {E : M.Wire // (M.star E.val).length = 3}, closure E.val.val := by
    ext x
    simp [singular]
  rw [e]
  exact isClosed_iUnion_of_finite fun _ => isClosed_closure

theorem face_label (A : M.Tile) : M.label A.val = some (M.owner A) := by
  have h : ∃ x ∈ A.val, x ∈ M.regular :=
    ⟨_,(M.connected _ A.property).1.choose_spec,
      M.tile_regular A (M.connected _ A.property).1.choose_spec⟩
  rw [label,dite_eq_left h]
  exact congrArg some (M.incident A (subset_closure h.choose_spec.1) h.choose_spec.2).symm

theorem tiles_map : M.cells.faces.map some = M.tiles.map M.label := by
  rw [cells,List.map_map]
  rw [show some ∘ M.owner = M.label ∘ Subtype.val from funext fun A => (M.face_label A).symm,
      ← List.map_map,List.attach_map_subtype_val]

theorem counts {S : Piece} (cs : IsClosed S) (r : Option (Components M.regular) → Bool)
    (eq : ∀ U ∈ M.pieces, r (M.label U) = true ↔ U ⊆ S)
    (l : List Piece) (m : ∀ U ∈ l, U ∈ M.pieces) :
    ((l.map M.label).countP r : ℤ) = number S l := by
  rw [List.countP_map,number]
  apply congrArg Nat.cast
  apply List.countP_congr
  intro U h
  rw [Function.comp_apply,eq U (m U h),decide_eq_true_eq]
  exact ⟨fun a => closure_minimal a cs,fun b => subset_closure.trans b⟩

theorem alternating {S : Piece} (cs : IsClosed S) (r : Option (Components M.regular) → Bool)
    (eq : ∀ U ∈ M.pieces, r (M.label U) = true ↔ U ⊆ S) :
    (M.cells.vertices.countP r : ℤ) - M.cells.arcs.countP r +
      (M.cells.faces.map some).countP r = M.euler S := by
  rw [M.tiles_map]
  have a := M.counts cs r eq M.vertices (by simp [pieces]; grind)
  have b := M.counts cs r eq M.wires (by simp [pieces]; grind)
  have c := M.counts cs r eq M.tiles (by simp [pieces]; grind)
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·) a b) c

theorem total : M.cells.chi = M.euler M.support := by
  have h := M.alternating M.compact.isClosed (fun _ => true) fun U m =>
    ⟨fun _ _ hx => M.covered.mpr ⟨U,m,hx⟩,fun _ => rfl⟩
  simpa [Tester.Cells.chi] using h

theorem singular_count : M.cells.singular = M.euler M.singular := by
  have h := M.alternating M.singular_closed Option.isNone (by
    intro U m
    unfold label
    split
    · rename_i h
      exact ⟨by simp,fun k => (h.choose_spec.2.2 (k h.choose_spec.1)).elim⟩
    · rename_i h
      refine ⟨fun _ x hx => ?_,fun _ => rfl⟩
      by_contra n
      exact h ⟨x,hx,M.covered.mpr ⟨_,m,hx⟩,n⟩)
  simpa [Tester.Cells.singular,Tester.special,List.countP_map,Function.comp_def] using h

variable (f : Components M.regular → ℕ) (i : ℕ)

theorem retained_count (p : M.Proper f) :
    M.cells.retain f i = M.euler (band f (· ≠ i)) := by
  rw [← M.surface]
  exact M.alternating (M.closed f i) (Tester.leftIn f i) fun _ m => M.labelled f i m p

theorem subcomplex :
    band f (· ≠ i) = {x | ∃ U ∈ M.pieces, closure U ⊆ band f (· ≠ i) ∧ x ∈ closure U} := by
  rw [← M.surface]
  ext x
  constructor
  · rintro ⟨A,n,m⟩
    exact ⟨A.val,by simp [pieces,A.property],fun _ h => ⟨A,n,h⟩,m⟩
  · rintro ⟨U,_,k,h⟩
    exact k h

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh
