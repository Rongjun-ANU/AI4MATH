/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellStack
import JFlat.CapDisk

/-! If the last trace is a circle, its actual cone is a disk.
The homeomorphism carries the circle to the unit diamond and the
tip to the origin. -/
namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {a b r t : ℝ} {x y : Space}

namespace Fill

def ringSet := {x : PL.Plane | |x.1| + |x.2| = 1}

def standard : PL.Circle ringSet :=
  ⟨Subtype.val,continuous_subtype_val,Subtype.val_injective,by ext x; exact ⟨by rintro ⟨t,rfl⟩; exact t.2,fun m => ⟨⟨x,m⟩,rfl⟩⟩⟩

abbrev Base := (PL.Cap.filling ringSet standard.compact).Dom

def send (h : PL.Rim ≃ₜ S) (p : PL.Cap.Rays ringSet) : Space := p.2.val • (h p.1).val

theorem same (d : OnSphere S) (h : PL.Rim ≃ₜ S) (p q : PL.Cap.Rays ringSet) :
    send h p = send h q ↔ PL.Cap.tip p q := by
  constructor
  · intro e
    have m := d _ (h p.1).property
    have n := d _ (h q.1).property
    have r : p.2.val = q.2.val :=
      (radial m p.2.property.1).symm.trans ((congrArg size e).trans (radial n q.2.property.1))
    rcases p.2.property.1.eq_or_lt with l|l
    · exact Or.inr ⟨l.symm,r.symm.trans l.symm⟩
    · have i := (contact m n l (l.trans_eq r)).mp e
      exact Or.inl (Prod.ext (h.injective (Subtype.ext i.2)) (Subtype.ext r))
  · rintro (rfl|⟨i,j⟩)
    · rfl
    · simp [send,i,j]

def realize (d : OnSphere S) (h : PL.Rim ≃ₜ S) (u : Base) : cone S :=
  ⟨PL.sew (send h) (same d h) u,by
    induction u using Quot.inductionOn with
    | _ p => exact ⟨_,(h p.1).property,_,p.2.property,rfl⟩⟩

def chart (d : OnSphere S) (h : PL.Rim ≃ₜ S) : Base ≃ₜ cone S := by
  let _ : CompactSpace ringSet := isCompact_iff_compactSpace.mp standard.compact
  have bi : Function.Bijective (realize d h) := by
    refine ⟨fun _ _ e => (PL.sew (send h) (same d h)).injective (congrArg Subtype.val e),?_⟩
    rintro ⟨_,x,m,t,i,rfl⟩
    refine ⟨Quot.mk _ (h.symm ⟨x,m⟩,⟨t,i⟩),Subtype.ext ?_⟩
    change t • (h (h.symm ⟨x,m⟩)).val = _
    rw [Homeomorph.apply_symm_apply]
  apply Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective (realize d h) bi)
  have c : Continuous (send h) := (continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp (h.continuous.comp continuous_fst))
  exact (PL.closed_sew c (same d h)).continuous.subtype_mk _

def disk (d : OnSphere S) (h : PL.Rim ≃ₜ S) : cone S ≃ₜ PL.Cap.Diamond :=
  (chart d h).symm.trans (PL.Cap.diskHomeo standard)

theorem radius (d : OnSphere S) (h : PL.Rim ≃ₜ S) (x : cone S) :
    PL.Cap.radius (disk d h x).val = size x.val := by
  obtain ⟨u,rfl⟩ := (chart d h).surjective x
  rw [disk,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  induction u using Quot.inductionOn with
  | _ p =>
    change PL.Cap.radius (PL.Cap.ray standard p) = size (send h p)
    rw [PL.Cap.radius_ray,send,radial (d _ (h p.1).property) p.2.property.1]

theorem boundary (d : OnSphere S) (h : PL.Rim ≃ₜ S) (x : cone S) :
    PL.Cap.radius (disk d h x).val = 1 ↔ x.val ∈ S := by
  rw [radius]
  refine ⟨?_,d _⟩
  rcases x with ⟨_,y,m,t,i,rfl⟩
  change size (t • y) = 1 → t • y ∈ S
  rw [radial (d _ m) i.1]
  rintro rfl
  simpa using m

end Fill
end
end JFlat.Disk.Unbounded.Shell
