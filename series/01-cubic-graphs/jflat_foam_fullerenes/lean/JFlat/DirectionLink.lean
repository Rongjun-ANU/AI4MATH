/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SectorStar
import JFlat.GeometricResults

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
noncomputable section
open Set Topology Filter PL.Cone
open Rays (XYZ)
open scoped Classical

/-! Identify wire sectors at vertices with the open rays and
recognize the link using intersections of actual directions. -/

variable {x y : XYZ} {U : Piece}

def Pencil (x y : XYZ) : Piece := {z | ∃ r : ℝ, 0 < r ∧ z = ray x y r}

theorem extend_line (x y : XYZ) :
    sector x {z | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z = ray x y t} = Pencil x y := by
  ext z
  constructor
  · rintro ⟨s,p,t,h,_,e⟩
    refine ⟨_,mul_pos (inv_pos.mpr p) h,?_⟩
    rw [← ray_ray,← e,ray_ray,inv_mul_cancel₀ p.ne']
    simp [ray]
  · rintro ⟨s,p,rfl⟩
    have d : 0 < s+1 := by linarith
    refine ⟨(s+1)⁻¹,inv_pos.mpr d,_,mul_pos (inv_pos.mpr d) p,?_,ray_ray _ _ _ _⟩
    rw [inv_mul_eq_div,div_lt_one d]
    linarith

theorem end_ray (h : Segment U) (m : x ∈ closure U) (k : x ∉ U) :
    ∃ y, x ≠ y ∧ sector x U = Pencil x y := by
  obtain ⟨a,b,d,e,c⟩ := h
  rw [c] at m
  rcases m with q|rfl|rfl
  · contradiction
  · exact ⟨_,d,by rw [e]; exact extend_line _ _⟩
  · refine ⟨_,d.symm,?_⟩
    have u : U = {z | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z = ray x a t} := by
      rw [e]
      ext z
      constructor <;> rintro ⟨t,p,q,rfl⟩ <;>
        exact ⟨1-t,by linarith,by linarith,by unfold ray; rw [sub_sub_cancel,add_comm]⟩
    rw [u]
    exact extend_line _ _

namespace Mesh
variable (M : Mesh)

theorem wire_ray (p : {x} ∈ M.vertices) (E : M.Wire) (g : x ∈ closure E.val) :
    ∃ y, x ≠ y ∧ sector x E.val = Pencil x y := by
  have u := (List.nodup_append.mp (List.nodup_append.mp M.unique).1).2.2
  have k : ({x} : Piece) ≠ E.val := u _ p _ E.property
  exact end_ray (M.wire _ E.property) g (disjoint_left.mp
    (M.separate _ (by simp [p]) _ (by simp [E.property]) k) rfl)

def DirectionLink (c : ℝ) (x : XYZ) (l : Link) :=
  ∃ (id : M.Wire → ℕ) (pair : M.Tile → ℕ × ℕ),
    Function.Injective id ∧ (∀ E, 0 < id E) ∧
    (∀ A ∈ M.star {x}, ∃ E F : M.Wire, E ≠ F ∧ pair A = (id E,id F) ∧
      ∀ G : M.Wire, x ∈ closure G.val ∧
        (sector x G.val ∩ closure (sector x A.val)).Nonempty ↔ G = E ∨ G = F) ∧
    Germ.Model ((M.star {x}).map pair ++ (M.directions c {x}).map fun E => (0,id E)) l

theorem direction_link {l : Link} {c : ℝ} (p : M.LinkAt c {x} l) :
    M.DirectionLink c x l := by
  obtain ⟨id,pair,a,b,u,h⟩ := p
  refine ⟨id,pair,a,b,?_,h⟩
  intro A m
  obtain ⟨E,F,e,g,r⟩ := u A m
  refine ⟨E,F,e,g,fun G => ?_⟩
  rw [← r,Set.singleton_subset_iff]
  exact and_congr_right fun k => M.touches G A k (M.star_iff.mp m (mem_singleton _))

def Cones (M : Mesh) (c : ℝ) :=
  (∀ x ∈ M.support, ∀ᶠ y in 𝓝 x, y ∈ M.support ↔
    ∃ A : M.Tile, x ∈ closure A.val ∧ y ∈ closure (sector x A.val)) ∧
  ∀ x : XYZ, {x} ∈ M.vertices →
    (∀ E : M.Wire, x ∈ closure E.val → ∃ y, x ≠ y ∧ sector x E.val = Pencil x y) ∧
    ∃ l, M.DirectionLink c x l ∧ (l = .regular ↔ x ∈ M.regular) ∧ (PL.up x = c → l ≠ .tetra)

theorem cones {c : ℝ} (a : M.OrdinaryAt c) : M.Cones c := by
  constructor
  · intro x hx
    obtain ⟨U,u,k⟩ := M.covered.mp hx
    filter_upwards [M.star_cone u k] with y e
    rw [e]
    refine exists_congr fun A => and_congr_left fun _ => ?_
    exact M.star_iff.trans ⟨fun h => h k,fun h =>
      M.frontier U u _ (by simp [A.property]) x k h⟩
  · intro x p
    obtain ⟨l,r,s,t⟩ := a.vertices _ p
    exact ⟨M.wire_ray p,l,M.direction_link r,s.trans singleton_subset_iff,fun h => t (by simpa [OnLid] using h)⟩

end Mesh

open MarkedInput

def LocalModels {a : Input} (G : Geometry a) :=
  (∀ S, Occurs G S → ∀ x, ∃ r : ℝ, 0 < r ∧ ∀ v ∈ PL.Cone.box,
    x + r • v ∈ S.support ↔ x + v ∈ tangent S.support x) ∧
  (∀ {w : Web} {V : View w} (D : Drawing V), D.mesh.Cones (D.height + 1))

theorem local_models {a : Input} (G : Geometry a) : LocalModels G :=
  ⟨fun S _ x => small_box S.polyhedral x,fun D => D.mesh.cones D.links⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
