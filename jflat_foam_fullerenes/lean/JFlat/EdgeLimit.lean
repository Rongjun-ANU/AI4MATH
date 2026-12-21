/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.HalfValue
import JFlat.MarkedSquares

/-! Open edges are dense in the whole projected segment. At a boundary
vertex the Tait condition supplies all three limiting colors. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Extension
open PL (xy atLevel)
open Sewn.Film Sewn.Film.Boundary
variable {s : ℤ} {r : Spherical.Ring}

theorem dense_except {X : Type} [TopologicalSpace X] [T1Space X] {S U : Set X}
    (h : IsPreconnected S) (n : (S ∩ U).Nonempty) (f : (S \ U).Finite) :
    S ⊆ closure U := by
  intro x m
  by_contra e
  have a : (S \ closure U).Finite := f.subset (sdiff_subset_sdiff_right subset_closure)
  have k : S ⊆ closure U ∪ (S \ closure U) := fun y v => by
    by_cases t : y ∈ closure U
    · exact .inl t
    exact .inr ⟨v,t⟩
  obtain ⟨_,_,p,_,q⟩ := isPreconnected_closed_iff.mp h _ _ isClosed_closure a.isClosed k
    (n.mono (inter_subset_inter_right _ subset_closure)) ⟨_,m,m,e⟩
  exact q p

theorem edge_dense (D : Boundary.Drawing V s r) (o : AtRim V) {e : ℕ} (a : e ∈ edges w) :
    stroke V e ⊆ closure {u | rim V e u} := by
  apply dense_except
  · rw [(D.edges_drawn e a).2]
    have conn (u v : PL.Plane) : IsPreconnected (Boundary.segment u v) := by
      have y : Boundary.segment u v = blend u v '' Icc (0:ℝ) 1 := by ext; simp [Boundary.segment,and_assoc]
      rw [y]
      exact isPreconnected_Icc.image _ (by unfold blend; fun_prop)
    exact conn _ _
  · obtain ⟨u,y⟩ := o.2.1 e a
    refine ⟨_,?_,y⟩
    obtain ⟨z,h,_,rfl⟩ := y
    exact ⟨z,h,rfl⟩
  · refine ((knots w).finite_toSet.image (fun v => draw V (point v))).subset ?_
    rintro _ ⟨⟨z,h,rfl⟩,n⟩
    by_cases k : ∃ v ∈ knots w, z = point v
    · obtain ⟨v,b,rfl⟩ := k
      exact ⟨v,b,rfl⟩
    exact (n ⟨z,h,k,rfl⟩).elim

theorem vertex_site (D : Boundary.Drawing V s r) {v : Rays.Vec} (p : v ∈ knots w) :
    ∃ i < w.length, draw V (point v) = Boundary.site V i := by
  simp only [knots,List.mem_eraseDups,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at p
  obtain ⟨e,a,k⟩ := p
  have q := (D.edges_drawn e a).1
  rcases k with rfl|rfl
  · exact ⟨_,q.2.2.1,rfl⟩
  · exact ⟨_,q.2.2.2.1,rfl⟩

theorem star_color {c : Paint} (t : Exhaust.Tait w (hue c)) {i : ℕ} (p : i < w.length)
    (k : ℕ) (a : k < 3) : ∃ e ∈ labels w[i]!, hue c e = k := by
  rw [getElem!_pos w i p]
  have z := t _ (List.getElem_mem p)
  simp [labels]
  dsimp at z
  omega

namespace Half
variable (A : Half V) {c : Paint} {f : Components A.regular → ℕ}

def EdgeColors (c : Paint) (f : Components A.regular → ℕ) :=
  ∀ e ∈ edges w, ∀ u, rim V e u → ∀ m : atLevel u A.level ∈ A.regular,
    f (atom m) = hue c e

theorem site {u : PL.Plane} (D : Boundary.Drawing V s r) (p : u ∈ A.sites) :
    ∃ i < w.length, u = Boundary.site V i := by
  obtain ⟨_,⟨z,⟨e,he,hz⟩,rfl⟩,rfl⟩ := (A.lid u).mp (A.inside p)
  by_cases h : ∃ v ∈ knots w, z = point v
  · obtain ⟨v,hv,rfl⟩ := h
    exact vertex_site D hv
  exact False.elim (((A.edge _).mpr ⟨e,he,z,hz,h,rfl⟩).2 p)

theorem colors_at_rim (D : Boundary.Drawing V s r) (o : AtRim V) (t : Exhaust.Tait w (hue c))
    (m : A.EdgeColors c f) : ∀ u ∈ A.sites, ∀ k < 3, u ∈ A.nearRim f k := by
  intro u p k a
  obtain ⟨i,b,rfl⟩ := A.site D p
  obtain ⟨e,y,g⟩ := star_color t b k a
  obtain ⟨he,_,v⟩ := D.star i b e y
  have l : Boundary.site V i ∈ stroke V e := by rw [v]; exact left_mem
  refine closure_mono ?_ (edge_dense D o he l)
  intro x h
  have j := (A.edge x).mpr ⟨e,he,h⟩
  exact ⟨j,(m e he x h j).trans g⟩

end Half

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
