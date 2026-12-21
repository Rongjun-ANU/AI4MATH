/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Reflection
import Mathlib.Topology.Homeomorph.Lemmas

/-! A terminal cap is a disk, with the rim precisely at the gluing
height. The cap need not be star-shaped in the plane of the web. -/
namespace JFlat.PL
noncomputable section
open Topology Set

variable {C : Set Plane}

def Circle.homeo (c : Circle C) : Rim ≃ₜ C := by
  let _ : CompactSpace Rim := isCompact_iff_compactSpace.mp rim_compact
  let f : Rim → C := fun p => ⟨c.draw p,c.image.le (mem_range_self p)⟩
  have inj : Function.Injective f := fun _ _ h => c.inj (congrArg Subtype.val h)
  have sur : Function.Surjective f := by
    intro y
    have h : y.val ∈ Set.range c.draw := c.image.ge y.property
    obtain ⟨x,hx⟩ := h
    exact ⟨x,Subtype.ext hx⟩
  exact Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f ⟨inj,sur⟩)
    (c.cont.subtype_mk _)

namespace Cap

def radius (p : Plane) := |p.1| + |p.2|
abbrev Diamond := {p : Plane // radius p ≤ 1}

def ray (c : Circle C) (p : Rays C) : Plane :=
  (p.2.val * (c.homeo.symm p.1).val.1,p.2.val * (c.homeo.symm p.1).val.2)

theorem radius_ray (c : Circle C) (p : Rays C) : radius (ray c p) = p.2.val := by
  unfold ray radius
  simp only [abs_mul,abs_of_nonneg p.2.property.1,← mul_add,(c.homeo.symm p.1).property,mul_one]

theorem ray_contact (c : Circle C) (p q : Rays C) :
    ray c p = ray c q ↔ tip p q := by
  constructor
  · intro h
    have e : p.2.val = q.2.val := by rw [← radius_ray c p,← radius_ray c q,h]
    by_cases hz : p.2.val = 0
    · exact Or.inr ⟨hz,e.symm.trans hz⟩
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    simp only [ray,← e] at a b
    exact Or.inl (Prod.ext (c.homeo.symm.injective (Subtype.ext
      (Prod.ext (mul_left_cancel₀ hz a) (mul_left_cancel₀ hz b)))) (Subtype.ext e))
  · rintro (rfl|⟨a,b⟩)
    · rfl
    · simp [ray,a,b]

theorem ray_onto (c : Circle C) (x : Diamond) : ∃ p : Rays C, ray c p = x.val := by
  have nn : 0 ≤ radius x.val := add_nonneg (abs_nonneg _) (abs_nonneg _)
  by_cases hz : radius x.val = 0
  · have a : x.val.1 = 0 := abs_eq_zero.mp (by unfold radius at hz; linarith [abs_nonneg x.val.1,abs_nonneg x.val.2])
    have b : x.val.2 = 0 := abs_eq_zero.mp (by unfold radius at hz; linarith [abs_nonneg x.val.1,abs_nonneg x.val.2])
    let r : Rim := ⟨(1,0),by simp⟩
    refine ⟨(c.homeo r,⟨0,le_rfl,zero_le_one⟩),?_⟩
    simp [ray,Prod.ext_iff,a,b]
  let r : Rim := ⟨(x.val.1 / radius x.val,x.val.2 / radius x.val),by
    simp only [abs_div,abs_of_nonneg nn,← add_div]
    exact div_self hz⟩
  refine ⟨(c.homeo r,⟨radius x.val,nn,x.property⟩),?_⟩
  simp [ray,r,mul_div_cancel₀ _ hz]

def radial (c : Circle C) : (filling C c.compact).Dom → Diamond := fun x =>
  ⟨sew (ray c) (ray_contact c) x,by
    induction x using Quot.inductionOn with
    | _ p =>
      change radius (ray c p) ≤ 1
      rw [radius_ray]
      exact p.2.property.2⟩

def diskHomeo (c : Circle C) : (filling C c.compact).Dom ≃ₜ Diamond := by
  have bi : Function.Bijective (radial c) := by
    refine ⟨fun _ _ h => (sew (ray c) (ray_contact c)).injective (congrArg Subtype.val h),?_⟩
    intro x
    obtain ⟨p,h⟩ := ray_onto c x
    exact ⟨Quot.mk _ p,Subtype.ext h⟩
  apply Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective (radial c) bi)
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp c.compact
  have h : Continuous (ray c) := by unfold ray; fun_prop
  exact (closed_sew h (ray_contact c)).continuous.subtype_mk _

theorem cap_boundary (c : Circle C) (x : (filling C c.compact).Dom) :
    radius (diskHomeo c x).val = 1 ↔ up ((filling C c.compact).pt x) = 1 := by
  induction x using Quot.inductionOn with
  | _ p =>
    change radius (ray c p) = 1 ↔ (p.2.val+1)/2 = 1
    rw [radius_ray]
    constructor <;> intro h <;> linarith

end Cap
end
end JFlat.PL
