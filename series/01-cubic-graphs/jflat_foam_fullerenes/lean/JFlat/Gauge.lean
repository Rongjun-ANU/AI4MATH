/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Fixed
import JFlat.Blocks

/-! A common system of supporting planes reads off the radius from
the ambient point, even in two different subdivisions of the web. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Rays Radial

structure Level (ps : List Plane) (r : ℝ) (y : XYZ) : Prop where
  bound : ∀ p ∈ ps, proj p.v y ≤ r * (p.k : ℝ)
  hits : ∃ p ∈ ps, 0 < (p.k : ℝ) ∧ proj p.v y = r * (p.k : ℝ)

variable {ps : List Plane} {r s : ℝ} {y : XYZ} {a : Table} {ts : Web} {x : Coeff}

theorem Level.le (h : Level ps r y) (g : Level ps s y) : r ≤ s := by
  obtain ⟨p,hp,k,e⟩ := h.hits
  exact le_of_mul_le_mul_right (e.symm.trans_le (g.bound p hp)) k

theorem Level.unique (h : Level ps r y) (g : Level ps s y) : r = s :=
  le_antisymm (h.le g) (g.le h)

theorem level_of_cone (h : supports a ps ts = true) (hx : x ∈ Cone ts) :
    Level ps (radius a x) (Rays.collapse a x) := by
  simp only [supports,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    Array.all_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨pos,t,ht,sub⟩ := hx
  constructor
  · intro p hp
    rw [Rays.projected,radius,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have k := Finset.mem_range.mp hi
    have m : ray a i = a[i] := by simp [ray,Array.getD,k]
    rw [m]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (h.1 p hp).2 i k) (pos i)
  · obtain ⟨p,hp,e⟩ := h.2 t ht
    refine ⟨p,hp,by exact_mod_cast (h.1 p hp).1,?_⟩
    rw [Rays.projected,radius,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases k : i ∈ labels t
    · rw [e i k]
    · simp [sub i k]

theorem Level.scale (h : Level ps r y) (t : ℝ) (ht : 0 ≤ t) :
    Level ps (t*r) (t • y) := by
  have e (v : Vec) : proj v (t • y) = t * proj v y := by
    simp [proj]
    ring
  constructor
  · intro p hp
    rw [e,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.bound p hp) ht
  · obtain ⟨p,hp,k,u⟩ := h.hits
    exact ⟨p,hp,k,by rw [e,u,mul_assoc]⟩

theorem radius_scale (a : Table) (t : ℝ) (x : Coeff) :
    radius a (t • x) = t * radius a x := by simp [radius,Finset.mul_sum]

theorem collapse_scale (a : Table) (t : ℝ) (x : Coeff) :
    Rays.collapse a (t • x) = t • Rays.collapse a x := by
  simp [Rays.collapse,Finset.mul_sum,mul_assoc]

end
end JFlat.Disk.Spherical.Fixed
