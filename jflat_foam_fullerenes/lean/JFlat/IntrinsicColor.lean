/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MeshTester

/-! Geometric characterization of the coloring condition. At every
singular point all three pigments must occur arbitrarily close on
the regular locus. This test does not refer to a chosen triangulation. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
noncomputable section
open Set Topology Rays

def nearColor {U : Piece} (f : Components U → ℕ) (k : ℕ) :=
  closure {x | ∃ h : x ∈ U, f (atom h) = k}

namespace Mesh
variable (M : Mesh) (f : Components M.regular → ℕ) (k : ℕ)

theorem near_iff (x : XYZ) :
    x ∈ nearColor f k ↔ ∃ A : M.Tile, f (M.owner A) = k ∧ x ∈ closure A.val := by
  let S := {x | ∃ A : M.Tile, f (M.owner A) = k ∧ x ∈ closure A.val}
  have c : IsClosed S := by
    let _ : Finite M.Tile := M.tiles.finite_toSet
    have h : S = ⋃ A : {A : M.Tile // f (M.owner A) = k}, closure A.val.val := by
      ext y
      simp [S]
    rw [h]
    exact isClosed_iUnion_of_finite fun _ => isClosed_closure
  constructor
  · have b : nearColor f k ⊆ S := by
      refine closure_minimal ?_ c
      rintro y ⟨r,h⟩
      obtain ⟨A,m⟩ := r.1
      exact ⟨A,(congrArg f (M.incident A m r)).trans h,m⟩
    exact fun h => b h
  · rintro ⟨A,z,h⟩
    refine closure_mono ?_ h
    exact fun y hy => ⟨M.tile_regular A hy,by rw [← M.incident A (subset_closure hy),z]⟩

theorem singular_point {x : XYZ} :
    x ∈ M.singular ↔ x ∈ M.support ∧ x ∉ M.regular := by
  constructor
  · rintro ⟨E,h,r⟩
    obtain ⟨A,B,C,e⟩ := List.length_eq_three.mp h
    have sub : E.val ⊆ closure A.val := M.star_iff.mp (by rw [e]; simp)
    exact ⟨⟨A,closure_minimal sub isClosed_closure r⟩,fun a => a.2 ⟨E,h,r⟩⟩
  · rintro ⟨s,r⟩
    exact of_not_not fun h => r ⟨s,h⟩

theorem all_three : M.Proper f ↔
    ∀ x ∈ M.support, x ∉ M.regular → ∀ k < 3, x ∈ nearColor f k := by
  constructor
  · intro p x s n k l
    obtain ⟨E,h,r⟩ := M.singular_point.mpr ⟨s,n⟩
    obtain ⟨A,B,C,e⟩ := List.length_eq_three.mp h
    have j : (f (M.owner A),f (M.owner B),f (M.owner C)) ∈ permutations3 :=
      p _ ⟨E,A,B,C,e,rfl⟩
    have v : f (M.owner A) = k ∨ f (M.owner B) = k ∨ f (M.owner C) = k := by
      simp [permutations3] at j
      omega
    obtain ⟨T,z,g⟩ : ∃ T ∈ M.star E.val, f (M.owner T) = k := by
      rw [e]
      simp [v]
    exact (M.near_iff f k x).mpr ⟨T,g,closure_minimal (M.star_iff.mp z) isClosed_closure r⟩
  · rintro p _ ⟨E,A,B,C,e,rfl⟩
    have m : E.val ∈ M.pieces := by simp [pieces,E.property]
    obtain ⟨x,hx⟩ := M.present m
    have u : x ∈ M.singular := ⟨E,by rw [e];rfl,subset_closure hx⟩
    obtain ⟨s,n⟩ := M.singular_point.mp u
    have b (i : ℕ) (l : i < 3) :
        f (M.owner A) = i ∨ f (M.owner B) = i ∨ f (M.owner C) = i := by
      obtain ⟨T,h,t⟩ := (M.near_iff f i x).mp (p x s n i l)
      have z := M.star_iff.mpr (M.frontier _ m _ (by simp [T.property]) x hx t)
      rw [e] at z
      simp only [List.mem_cons,List.not_mem_nil,or_false] at z
      rcases z with rfl|rfl|rfl <;> simp [h]
    have z := b 0 (by decide)
    have o := b 1 (by decide)
    have t := b 2 (by decide)
    simp [permutations3]
    omega

end Mesh

variable {w : Web} {V : View w}
theorem Drawing.intrinsic (D : Drawing V) (c : Paint) (f : Components D.mesh.regular → ℕ) :
    D.body.legal c f ↔ (∀ i, f i < 3) ∧
    (∀ x ∈ D.mesh.support, x ∉ D.mesh.regular → ∀ k < 3, x ∈ nearColor f k) ∧
    (∀ e ∈ edges w, ∀ u, rim V e u → ∀ h : PL.atLevel u (D.height + 1) ∈ D.mesh.regular,
      f (atom h) = hue c e) := by
  rw [← D.mesh.all_three]
  rfl

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
