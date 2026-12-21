/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MeshEuler

/-! Local stars of the embedded triangulation. Each vertex link has an
edge for each incident triangle. At the upper cut the extra ray numbered
zero continues the product collar, as in the strip construction. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh
noncomputable section
open Set Topology Rays
open scoped Classical

variable (M : Mesh)

def OnLid (c : ℝ) (U : Piece) := ∀ x ∈ U, PL.up x = c

def directions (c : ℝ) (U : Piece) : List M.Wire :=
  M.wires.attach.filter fun E => decide (U ⊆ closure E.val ∧ OnLid c E.val)

def Sides (U : Piece) (id : M.Wire → ℕ) (pair : M.Tile → ℕ × ℕ) :=
  ∀ A ∈ M.star U, ∃ E F : M.Wire, E ≠ F ∧ pair A = (id E,id F) ∧
    ∀ G : M.Wire, U ⊆ closure G.val ∧ G.val ⊆ closure A.val ↔ G = E ∨ G = F

def LinkAt (c : ℝ) (U : Piece) (l : Link) :=
  ∃ (id : M.Wire → ℕ) (pair : M.Tile → ℕ × ℕ),
    Function.Injective id ∧ (∀ E, 0 < id E) ∧ M.Sides U id pair ∧
    Germ.Model ((M.star U).map pair ++ (M.directions c U).map fun E => (0,id E)) l

structure OrdinaryAt (c : ℝ) : Prop where
  edges : ∀ E : M.Wire, let n := (M.star E.val).length
    (n = 1 ↔ OnLid c E.val) ∧ (n = 1 ∨ n = 2 ∨ n = 3)
  vertices : ∀ U ∈ M.vertices, ∃ l : Link, M.LinkAt c U l ∧
    (l = .regular ↔ U ⊆ M.regular) ∧ (OnLid c U → l ≠ .tetra)

/-- Remove every closed simplex missing the point. The remaining open
neighborhood meets exactly the simplices of the star. -/
theorem isolate (x : XYZ) : ∃ O : Set XYZ, IsOpen O ∧ x ∈ O ∧
    ∀ U ∈ M.pieces, ∀ y ∈ O, y ∈ closure U → x ∈ closure U := by
  let B := {U | U ∈ M.pieces ∧ x ∉ closure U}
  have f : B.Finite := M.pieces.finite_toSet.subset fun _ h => h.1
  refine ⟨(⋃ U ∈ B, closure U)ᶜ,(f.isClosed_biUnion fun _ _ => isClosed_closure).isOpen_compl,
    ?_,?_⟩
  · intro m
    obtain ⟨U,h,k⟩ := mem_iUnion₂.mp m
    exact h.2 k
  · intro U h y hy m
    by_contra n
    exact hy (mem_iUnion₂.mpr ⟨U,⟨h,n⟩,m⟩)

theorem local_star {x : XYZ} {U : Piece} (u : U ∈ M.pieces) (hx : x ∈ U) :
    ∃ O : Set XYZ, IsOpen O ∧ x ∈ O ∧
      ∀ y ∈ O, y ∈ M.support ↔ ∃ A ∈ M.star U, y ∈ closure A.val := by
  obtain ⟨O,op,m,k⟩ := M.isolate x
  refine ⟨O,op,m,fun y hy => ⟨?_,?_⟩⟩
  · rintro ⟨A,h⟩
    have t : A.val ∈ M.pieces := by simp [pieces,A.property]
    exact ⟨A,M.star_iff.mpr (M.frontier U u _ t x hx (k _ t y hy h)),h⟩
  · rintro ⟨A,_,h⟩
    exact ⟨A,h⟩

theorem lonely (A : M.Tile) : M.star A.val = [A] := by
  have h : (M.star A.val).Nodup :=
    (List.nodup_append.mp M.unique).2.1.attach.filter _
  have a : A ∈ M.star A.val := M.star_iff.mpr subset_closure
  have b : ∀ B ∈ M.star A.val, B = A := by
    intro B m
    obtain ⟨x,k⟩ := (M.connected _ A.property).1
    exact Subtype.ext (M.face _ A.property _ B.property x k (M.star_iff.mp m k)).symm
  generalize M.star A.val = l at *
  cases l with
  | nil => contradiction
  | cons B l =>
    obtain rfl := b B (by simp)
    rw [List.nodup_cons] at h
    cases l with
    | nil => rfl
    | cons C l =>
      have e := b C (by simp)
      exact (h.1 (by simp [e])).elim

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh
