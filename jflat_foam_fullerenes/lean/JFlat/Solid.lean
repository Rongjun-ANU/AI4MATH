/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Gauge
import JFlat.BallMap
import Mathlib.Tactic.FieldSimp

/-! A bounded solid cut out by the supporting planes and a large
octahedron. The last constraint ensures a finite radius on every ray,
including directions which miss all the pages. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Rays PL.BallMap

def score (p : Plane) (y : XYZ) :=
  if 0 < p.k then proj p.v y / (p.k : ℝ) else 0

def envelope : List Plane → XYZ → ℝ
  | [], _ => 0
  | p::l, y => max (score p y) (envelope l y)

theorem envelope_cont (l : List Plane) : Continuous (envelope l) := by
  induction l with
  | nil => exact continuous_const
  | cons p l ih =>
    have c : Continuous (score p) := by
      change Continuous fun x => score p x
      by_cases h : 0 < p.k
      · simp only [score,h,ite_true,proj]
        fun_prop
      · simp only [score,h,ite_false]
        exact continuous_const
    exact c.max ih

theorem envelope_scale (l : List Plane) (x : XYZ) {t : ℝ} (ht : 0 ≤ t) :
    envelope l (t • x) = t * envelope l x := by
  induction l with
  | nil => simp [envelope]
  | cons p l ih =>
    have e : score p (t • x) = t * score p x := by
      have u : proj p.v (t • x) = t * proj p.v x := by simp [proj]; ring
      unfold score
      split <;> simp [u,mul_div_assoc]
    rw [envelope,envelope,e,ih,mul_max_of_nonneg _ _ ht]

theorem envelope_le {l : List Plane} {x : XYZ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ p ∈ l, score p x ≤ r) : envelope l x ≤ r := by
  induction l with
  | nil => exact hr
  | cons p l ih =>
    exact max_le (h p List.mem_cons_self) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem score_le {p : Plane} {l : List Plane} (h : p ∈ l) (x : XYZ) :
    score p x ≤ envelope l x := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl|u
    · exact le_max_left _ _
    · exact (ih u).trans (le_max_right _ _)

theorem Level.value {l : List Plane} {r : ℝ} {x : XYZ}
    (h : Level l r x) (hr : 0 ≤ r) : envelope l x = r := by
  apply le_antisymm
  · apply envelope_le hr
    intro p hp
    unfold score
    split
    · rename_i k
      exact (div_le_iff₀ (by exact_mod_cast k : 0 < (p.k : ℝ))).mpr (h.bound _ hp)
    · exact hr
  · obtain ⟨p,hp,u,v⟩ := h.hits
    have k : 0 < p.k := by exact_mod_cast u
    have eq : score p x = r := by rw [score,ite_eq_left k,v,mul_div_cancel_right₀ _ u.ne']
    exact eq.ge.trans (score_le hp _)

structure Solid where
  sides : List Plane
  width : ℝ
  positive : 0 < width

namespace Solid
variable (D : Solid)

def level (y : XYZ) := max (envelope D.sides y) (size y / D.width)

theorem cont : Continuous D.level :=
  (envelope_cont _).max (by unfold size; fun_prop)

theorem size_scale (x : XYZ) {t : ℝ} (ht : 0 ≤ t) :
    size (t • x) = t * size x := by
  simp only [size,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_nonneg ht,mul_add]

theorem scaling (x : XYZ) {t : ℝ} (ht : 0 ≤ t) :
    D.level (t • x) = t * D.level x := by
  rw [level,level,envelope_scale _ _ ht,size_scale x ht,mul_max_of_nonneg _ _ ht,mul_div_assoc]

theorem nonnegative (x : XYZ) : 0 ≤ D.level x :=
  (div_nonneg (nonneg x) D.positive.le).trans (le_max_right _ _)

theorem positive_on (x : XYZ) (hx : 0 < size x) : 0 < D.level x :=
  (div_pos hx D.positive).trans_le (le_max_right _ _)

theorem positive_unit (x : Sphere) : 0 < D.level x.val :=
  D.positive_on x.val (by rw [x.property]; exact zero_lt_one)

theorem size_pos {x : XYZ} (h : x ≠ 0) : 0 < size x := by
  by_contra! k
  have e := le_antisymm k (nonneg x)
  unfold size at e
  have a : x.1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg x.1,abs_nonneg x.2.1,abs_nonneg x.2.2])
  have b : x.2.1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg x.1,abs_nonneg x.2.1,abs_nonneg x.2.2])
  have c : x.2.2 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg x.1,abs_nonneg x.2.1,abs_nonneg x.2.2])
  exact h (Prod.ext a (Prod.ext b c))

theorem read_level {x : XYZ} {r : ℝ} (h : Level D.sides r x) (hr : 0 ≤ r)
    (hx : size x ≤ r * D.width) : D.level x = r := by
  rw [level,h.value hr,max_eq_left ((div_le_iff₀ D.positive).mpr hx)]

abbrev Region (D : Solid) := {x : XYZ // D.level x ≤ 64}

def along (x : PL.BallMap.Rays) : XYZ :=
  (64 * x.2.val / D.level x.1.val) • x.1.val

theorem continuous_along : Continuous D.along := by
  have e : Continuous (fun x : PL.BallMap.Rays => D.level x.1.val) :=
    D.cont.comp continuous_fst.subtype_val
  exact ((continuous_const.mul continuous_snd.subtype_val).div e
    (fun x => (D.positive_unit x.1).ne')).smul continuous_fst.subtype_val

theorem radial (x : PL.BallMap.Rays) : D.level (D.along x) = 64 * x.2.val := by
  have p := D.positive_unit x.1
  rw [along,D.scaling _ (div_nonneg (mul_nonneg (by norm_num) x.2.property.1) p.le),
    div_mul_cancel₀ _ p.ne']

theorem scale_injective {t : ℝ} (nz : t ≠ 0) {x y : XYZ} (e : t • x = t • y) :
    x = y := by
  rw [← inv_smul_smul₀ nz x,e,inv_smul_smul₀ nz y]

theorem contact (x y : PL.BallMap.Rays) : D.along x = D.along y ↔ tip x y := by
  constructor
  · intro e
    have m := congrArg D.level e
    rw [D.radial,D.radial] at m
    have same : x.2.val = y.2.val := by linarith
    by_cases z : x.2.val = 0
    · exact Or.inr ⟨z,same.symm.trans z⟩
    have t (p : PL.BallMap.Rays) : 0 ≤ 64 * p.2.val / D.level p.1.val :=
      div_nonneg (mul_nonneg (by norm_num) p.2.property.1) (D.positive_unit _).le
    have k := congrArg size e
    rw [along,along,size_scale _ (t x),size_scale _ (t y),x.1.property,y.1.property,
      mul_one,mul_one] at k
    have nz := div_ne_zero (mul_ne_zero (show (64:ℝ) ≠ 0 by norm_num) z)
      (D.positive_unit x.1).ne'
    rw [along,along,← k] at e
    exact Or.inl (Prod.ext (Subtype.ext (scale_injective nz e)) (Subtype.ext same))
  · rintro (rfl|⟨u,v⟩)
    · rfl
    · simp [along,u,v]

theorem onto (x : D.Region) : ∃ y : PL.BallMap.Rays, D.along y = x.val := by
  by_cases z : x.val = 0
  · exact ⟨(⟨(1,0,0),by simp [size]⟩,⟨0,le_rfl,zero_le_one⟩),by simp [along,z]⟩
  have p := size_pos z
  have g := D.positive_on x.val p
  let a : Sphere := ⟨(size x.val)⁻¹ • x.val,by
    rw [size_scale _ (inv_nonneg.mpr p.le),inv_mul_cancel₀ p.ne']⟩
  let t : PL.Segment ℝ := ⟨D.level x.val / 64,by
    constructor <;> linarith [x.property]⟩
  refine ⟨(a,t),?_⟩
  change (64 * (D.level x.val / 64) / D.level ((size x.val)⁻¹ • x.val)) •
    ((size x.val)⁻¹ • x.val) = x.val
  rw [D.scaling _ (inv_nonneg.mpr p.le),smul_smul]
  have eq : 64 * (D.level x.val / 64) / ((size x.val)⁻¹ * D.level x.val) *
      (size x.val)⁻¹ = 1 := by field_simp
  rw [eq,one_smul]

def chart (x : Quot tip) : D.Region :=
  ⟨PL.sew D.along D.contact x,by
    induction x using Quot.inductionOn with
    | _ p =>
      change D.level (D.along p) ≤ 64
      rw [D.radial]
      linarith [p.2.property.2]⟩

def model : Quot tip ≃ₜ D.Region := by
  have bi : Function.Bijective D.chart := by
    refine ⟨fun _ _ eq => (PL.sew D.along D.contact).injective (congrArg Subtype.val eq),?_⟩
    intro x
    obtain ⟨z,e⟩ := D.onto x
    exact ⟨Quot.mk _ z,Subtype.ext e⟩
  apply Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective D.chart bi)
  exact (PL.closed_sew D.continuous_along D.contact).continuous.subtype_mk _

def standard := D.model.symm.trans (PL.BallMap.model (Homeomorph.refl Sphere))

theorem radial_standard (x : D.Region) :
    64 * size (D.standard x).val = D.level x.val := by
  obtain ⟨a,rfl⟩ := D.model.surjective x
  induction a using Quot.inductionOn with
  | _ p =>
    rw [standard,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
    exact (congrArg (fun t : ℝ => 64 * t) (PL.BallMap.radius (Homeomorph.refl Sphere) p)).trans
      (D.radial p).symm

end Solid
end
end JFlat.Disk.Spherical.Fixed
