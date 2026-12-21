/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.StripScale
import JFlat.OrdinaryPairs

/-! Compare an unscaled registered half with the corresponding cut.
The regular and singular loci determine the local coloring rule. -/
namespace JFlat.Disk.MarkedInput.CutTests
noncomputable section
open Set Topology
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint
open Standard Standard.Slab Standard.Slab.WebObject
open Cellular Cellular.Intrinsic Film.Boundary
open PL (Space Plane atLevel xy)
open scoped Classical

namespace Stage

variable {w : Web} {V : View w} {A : Raw} {D : Body V} {c : Paint}
  {b : Bool} {m : (w,b) ∈ Disk.marked} {K : Type} [Field K]

structure Alignment (A : Raw) (D : Body V) where
  map : Space ≃ₜ Space
  support : map '' A.support = D.support
  seams : map '' A.seams = D.support \ D.regular
  top : ∀ u, map (atLevel u 1) = D.lid u
  dots : A.dots.map map = D.marks.map Subtype.val

namespace Alignment
variable (h : Alignment A D)

theorem smooth : h.map '' A.regular = D.regular := by
  rw [← A.parts,image_sdiff h.map.injective,h.support,h.seams,
    sdiff_sdiff_cancel_left D.subset]

def parts := transfer h.map.isEmbedding h.smooth

def pull (f : Components D.regular → ℕ) := f ∘ h.parts

theorem at_point {x : Space} (r : x ∈ A.regular) (q : h.map x ∈ D.regular)
    (f : Components D.regular → ℕ) : h.pull f (atom r) = f (atom q) :=
  congrArg f (transfer_at h.map.isEmbedding h.smooth r q)

theorem mem {x : Space} : h.map x ∈ D.regular ↔ x ∈ A.regular := by
  rw [← h.smooth,h.map.injective.mem_set_image]

theorem near (f : Components D.regular → ℕ) (k : ℕ) :
    h.map '' nearColor (h.pull f) k = nearColor f k := by
  rw [nearColor,nearColor,h.map.image_closure]
  apply congrArg closure
  ext y
  constructor
  · rintro ⟨x,⟨r,l⟩,rfl⟩
    exact ⟨h.mem.mpr r,by rwa [← h.at_point r (h.mem.mpr r) f]⟩
  · rintro ⟨q,l⟩
    obtain ⟨x,rfl⟩ := h.map.surjective y
    exact ⟨x,⟨h.mem.mp q,by rwa [h.at_point _ q]⟩,rfl⟩

theorem retained (f : Components D.regular → ℕ) (k : ℕ) :
    h.map '' Spherical.Fixed.band (h.pull f) (· ≠ k) = Spherical.Fixed.band f (· ≠ k) := by
  let _ := A.finite
  let _ := D.finite
  rw [← closure_chosen,← closure_chosen,h.map.image_closure]
  apply congrArg closure
  ext y
  constructor
  · rintro ⟨x,⟨r,l⟩,rfl⟩
    exact ⟨h.mem.mpr r,by rwa [← h.at_point r (h.mem.mpr r) f]⟩
  · rintro ⟨q,l⟩
    obtain ⟨x,rfl⟩ := h.map.surjective y
    exact ⟨x,⟨h.mem.mp q,by rwa [h.at_point _ q]⟩,rfl⟩


theorem paint (T : Site V m) (t : D.Traced) (f : Components D.regular → ℕ) :
    Native D c f ↔ Standard.Color w (prescription V) A.regular A.seams c (h.pull f) := by
  constructor
  · rintro ⟨l,s,d⟩
    refine ⟨fun _ => l _,fun x z k u => ?_,?_⟩
    · have r := s _ (h.seams ▸ mem_image_of_mem h.map z) k u
      rwa [← h.near,h.map.injective.mem_set_image] at r
    intro i u a v
    have r := h.mem.mpr v
    rw [h.at_point v r]
    have g : D.lid u ∈ D.regular := h.top u ▸ r
    have k : u ∉ vertexSet V := ((smooth_ends T u).mp ((t.top u).mp g)).2
    refine Eq.trans (congrArg f ?_)
      (d i.val i.property u ((prescription_rim m T.draw i.property).mp ⟨a,k⟩) g)
    apply Subtype.ext
    simp only [atom]
    rw [h.top]
  · rintro ⟨l,s,d⟩
    refine ⟨?_,?_,?_⟩
    · intro i
      obtain ⟨j,rfl⟩ := h.parts.surjective i
      exact l j
    · intro x z k u
      rw [← h.seams] at z
      obtain ⟨y,v,rfl⟩ := z
      rw [← h.near]
      exact mem_image_of_mem _ (s y v k u)
    · intro i hi u a v
      have r : h.map (atLevel u 1) ∈ D.regular := by rwa [h.top]
      have q := d ⟨i,hi⟩ u ((prescription_rim m T.draw hi).mpr a).1 (h.mem.mp r)
      rw [h.at_point _ r] at q
      exact (congrArg f (by apply Subtype.ext; simp only [atom]; rw [h.top])).trans q

def paints (T : Site V m) (t : D.Traced) (l : LocalRule D) (hc : c ∈ (enumerate w).toList) :
    D.Color c ≃ A.Painting (prescription V) w c :=
  (Equiv.arrowCongr h.parts.symm (Equiv.refl ℕ)).subtypeEquiv
    (fun f => (l c hc f).trans (h.paint T t f))

theorem count (e : Correct D) (f : D.Color c) (k : ℕ) (hk : k < 3) :
    D.count _ f k = Sweep.euler (Spherical.Fixed.band (h.pull f.val) (· ≠ k)) := by
  have q := e f k hk
  refine (Sweep.read q.2).symm.trans (image_count (A.covered_band _ _) q.1 h.map ?_).symm
  exact h.retained f.val k

end Alignment

end Stage

end
end JFlat.Disk.MarkedInput.CutTests
