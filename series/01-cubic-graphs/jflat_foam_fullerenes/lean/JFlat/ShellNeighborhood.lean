/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellRotation

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)

/-- The two pointed spaces have isomorphic open neighborhoods. The
common domain and the two open embeddings record the identification. -/
def Neighborhood {Y : Type} [TopologicalSpace Y]
    (S : Set Space) (x : Space) (T : Set Y) (y : Y) :=
  ∃ (X : Type) (_ : TopologicalSpace X) (p : X) (i : X → S) (j : X → T),
    IsOpenEmbedding i ∧ IsOpenEmbedding j ∧ (i p).val = x ∧ (j p).val = y

theorem Neighborhood.forward {Y : Type} [TopologicalSpace Y] {L : Set Y} {b : Y}
    (n : Neighborhood S x L b) (e : S ≃ₜ T) (m : x ∈ S) :
    Neighborhood T (e ⟨x,m⟩).val L b := by
  obtain ⟨X,t,p,i,j,a,g,h,k⟩ := n
  refine ⟨X,t,p,e ∘ i,j,e.isOpenEmbedding.comp a,g,?_,k⟩
  exact congrArg (fun s => (e s).val) (Subtype.ext h)

theorem Neighborhood.push {Y : Type} [TopologicalSpace Y] {L : Set Y} {b : Y}
    (n : Neighborhood S x T y) (e : T ≃ₜ L) (k : ∀ a : T, a.val = y → (e a).val = b) :
    Neighborhood S x L b := by
  obtain ⟨X,t,p,i,j,a,g,h,l⟩ := n
  exact ⟨X,t,p,i,e ∘ j,a,e.isOpenEmbedding.comp g,h,k _ l⟩

theorem translate_near (hx : x ∈ S) (m : ∀ᶠ y in 𝓝 x, y ∈ S ↔ y-x ∈ T) :
    Neighborhood S x T 0 := by
  obtain ⟨A,b,d,q⟩ := mem_nhds_iff.mp m
  let U : Set S := Subtype.val ⁻¹' A
  let W : Set T := (fun z => z.val+x) ⁻¹' A
  have o : IsOpen U := d.preimage continuous_subtype_val
  have r : IsOpen W := d.preimage (by fun_prop)
  let e : U ≃ₜ W := {
    toFun y := ⟨⟨y.val.val-x,(b y.property).mp y.val.property⟩,by
      change y.val.val - x + x ∈ A
      rw [sub_add_cancel]
      exact y.property⟩
    invFun z := ⟨⟨z.val.val+x,(b z.property).mpr (by rw [add_sub_cancel_right]; exact z.val.property)⟩,
      z.property⟩
    left_inv := fun y => Subtype.ext (Subtype.ext (sub_add_cancel _ _))
    right_inv := fun y => Subtype.ext (Subtype.ext (add_sub_cancel_right _ _))
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact ⟨U,inferInstance,⟨⟨x,hx⟩,q⟩,Subtype.val,Subtype.val ∘ e,
    o.isOpenEmbedding_subtypeVal,r.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding,
    rfl,sub_self _⟩

def StandardPoint (S Z : Set Space) (x : Space) :=
  (x ∉ Z ∧ Neighborhood S x {a : PL.Plane | PL.Cap.radius a ≤ 1} 0) ∨
  ∃ s : Site, Model s.star.graph s.kind ∧ (s.kind = .regular ↔ x ∉ Z) ∧
    Neighborhood S x (wedges s.star.graph) 0

theorem OrdinaryAt.standard (h : OrdinaryAt S Z x) (u : x ∈ S) :
    StandardPoint S Z x := by
  obtain ⟨a,s,b,c,e,m⟩ := h
  exact .inr ⟨s,b,c,(translate_near u a).push e m⟩

theorem StandardPoint.forward (h : StandardPoint S Z x) (e : S ≃ₜ T)
    (m : x ∈ S) (a : (e ⟨x,m⟩).val ∈ V ↔ x ∈ Z) :
    StandardPoint T V (e ⟨x,m⟩).val := by
  rcases h with ⟨i,j⟩|⟨s,b,c,g⟩
  · exact .inl ⟨mt a.mp i,j.forward e m⟩
  · exact .inr ⟨s,b,c.trans (not_congr a.symm),g.forward e m⟩

end Joint
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)

theorem Sectioned.standard (t : Sectioned C L₀ V Z) (f : Beam.Fit C L₀)
    (m : x ∈ Beam.body C L₀) (b : size x < Beam.height L₀) :
    StandardPoint (Beam.body C L₀) Z x := by
  by_cases y : x = 0
  · subst x
    have l : size 0 < 1 := by simp [size]
    obtain ⟨q,e,h⟩ := t.center f
    have u : ∀ᶠ y : Space in 𝓝 0, y ∈ Beam.body C L₀ ↔ y-0 ∈ cone C := by
      filter_upwards [(continuous_size.tendsto 0).eventually (gt_mem_nhds l)] with y hy
      rw [sub_zero]
      exact (q _ hy).1
    refine .inl ⟨(q 0 l).2,(translate_near m u).push e ?_⟩
    intro j a
    have r := h j
    rw [a] at r
    simp [PL.Cap.radius,size] at r
    have i : |(e j).val.1| = 0 := by linarith [abs_nonneg (e j).val.1,abs_nonneg (e j).val.2]
    have k : |(e j).val.2| = 0 := by linarith
    exact Prod.ext (abs_eq_zero.mp i) (abs_eq_zero.mp k)
  · exact (t.layer f m (Solid.size_pos y) b).standard m

def productBand (S : Set Space) : Beam := ⟨S,S,∅⟩

theorem Sectioned.extend (t : Sectioned C L₀ V Z)
    (u : OnSphere V) :
    Sectioned C (productBand (Beam.boundary C L₀)::L₀) V
      (Z ∪ sweep V (Beam.height L₀) (Beam.height L₀+1)) := by
  have e : branch (Beam.height L₀) Z V V =
      Z ∪ sweep V (Beam.height L₀) (Beam.height L₀+1) := by
    rw [branch,union_assoc,union_eq_self_of_subset_left (lower (lt_add_one _).le)]
  rw [← e]
  refine .rise t u u Subset.rfl Subset.rfl t.top ?_
  simpa [productBand,Upright] using t.top

theorem Sectioned.longer (t : Sectioned C L₀ V Z) (f : Beam.Fit C L₀)
    (u : OnSphere V) :
    ∀ x ∈ Beam.body C L₀ ∪ sweep (Beam.boundary C L₀) (Beam.height L₀) (Beam.height L₀+1),
      size x < Beam.height L₀+1 →
      StandardPoint (Beam.body C L₀ ∪ sweep (Beam.boundary C L₀) (Beam.height L₀) (Beam.height L₀+1))
        (Z ∪ sweep V (Beam.height L₀) (Beam.height L₀+1)) x := by
  have a := f.result
  have v : (productBand (Beam.boundary C L₀)).Valid :=
    ⟨a.2.1,a.1.rim,.empty,fun _ h => h.elim,subset_union_left⟩
  intro x m l
  have b := t.extend u
  have e : Beam.body C (productBand (Beam.boundary C L₀)::L₀) =
      Beam.body C L₀ ∪ sweep (Beam.boundary C L₀) (Beam.height L₀) (Beam.height L₀+1) := by
    simp [Beam.body,productBand,attach,level]
  rw [← e] at m ⊢
  exact b.standard (.add v rfl f) m (by rwa [Beam.height_cons])

end Joint
end
end JFlat.Disk.Unbounded.Shell
