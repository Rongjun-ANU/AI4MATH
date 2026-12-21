/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.TriangleSlice

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep
noncomputable section
open Rays Set Filter Topology
open scoped Classical

/-! The Euler count of an open nondegenerate triangle is +1. -/
open Tri Sewn.Film

variable {a b c : XYZ} {t : ℝ}

theorem relative {A B C y l u r s w : ℝ} (h : A < C)
    (hb : l * (C-A) = B-A) (hy : u * (C-A) = y-A) (f : r+s+w = 1) :
    r*A+s*B+w*C = y ↔ w = u-l*s := by
  have e : (w-(u-l*s)) * (C-A) = r*A+s*B+w*C-y := by
    linarith only [hy,congrArg (· * s) hb,congrArg (· * A) f]
  rw [← sub_eq_zero,← e,mul_eq_zero,or_iff_left (sub_pos.mpr h).ne',sub_eq_zero]

theorem band {l u s : ℝ} (p : 0 < l) (q : l < 1) :
    s < min (u/l) ((1-u)/(1-l)) ↔ 0 < u-l*s ∧ 0 < 1-u-(1-l)*s := by
  rw [lt_min_iff,lt_div_iff₀ p,lt_div_iff₀ (sub_pos.mpr q)]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem inside (p : height t a < height t b) (q : height t b < height t c)
    {y : ℝ} (h : (fiber (region a b c) t y).Nonempty) :
    height t a < y ∧ y < height t c := by
  obtain ⟨_,⟨r,s,w,e,f,g,k,rfl⟩,rfl⟩ := h
  simp only [bary,map_add,map_smul,smul_eq_mul]
  constructor
  · linarith only [congrArg (· * height t a) k,mul_pos f (sub_pos.mpr p),
      mul_pos g (sub_pos.mpr (p.trans q))]
  · linarith only [congrArg (· * height t c) k,mul_pos e (sub_pos.mpr (p.trans q)),
      mul_pos f (sub_pos.mpr q)]

theorem cross_section (d : Independent a b c)
    (p : height t a < height t b) (q : height t b < height t c)
    {y : ℝ} (hy : height t a < y ∧ y < height t c) :
    ∃ x z, x ≠ z ∧ fiber (region a b c) t y = line x z := by
  let D := height t c - height t a
  let l := (height t b - height t a)/D
  let u := (y-height t a)/D
  let m := min (u/l) ((1-u)/(1-l))
  have k : 0 < D := sub_pos.mpr (p.trans q)
  have pl : 0 < l := div_pos (sub_pos.mpr p) k
  have ql : l < 1 := (div_lt_one k).mpr (by unfold D; linarith)
  have pu : 0 < u := div_pos (sub_pos.mpr hy.1) k
  have qu : u < 1 := (div_lt_one k).mpr (by unfold D; linarith [hy.2])
  have pm : 0 < m := lt_min (div_pos pu pl) (div_pos (sub_pos.mpr qu) (sub_pos.mpr ql))
  have cutHeight (r s w : ℝ) (v : r+s+w = 1) :
      height t (bary a b c r s w) = y ↔ w = u-l*s := by
    simp only [bary,map_add,map_smul,smul_eq_mul]
    exact relative (p.trans q) (div_mul_cancel₀ _ k.ne') (div_mul_cancel₀ _ k.ne') v
  refine ⟨_,_,ends d l u pm,?_⟩
  ext x
  constructor
  · rintro ⟨⟨r,s,w,j,h,g,v,rfl⟩,e⟩
    obtain rfl := (cutHeight _ _ _ v).mp e
    have r0 : r = 1-u-(1-l)*s := by linarith
    have sm : s < m := (band pl ql).mpr ⟨g,r0 ▸ j⟩
    refine ⟨s/m,div_pos h pm,(div_lt_one pm).mpr sm,?_⟩
    rw [← interpolate,div_mul_cancel₀ _ pm.ne',r0]
    rfl
  · rintro ⟨v,h,j,rfl⟩
    rw [← interpolate]
    have h' := mul_pos h pm
    have r := (band pl ql).mp (show v*m < m by simpa using mul_lt_mul_of_pos_right j pm)
    refine ⟨⟨_,_,_,r.2,h',r.1,by ring,rfl⟩,?_⟩
    exact (cutHeight _ _ _ (by ring)).mpr rfl

theorem triangle (d : Independent a b c) : Measure 2 (char (region a b c)) 1 := by
  have h : (1 : ℤ) = -(-1) := by norm_num
  rw [h]
  apply open_band
  filter_upwards [ordered d] with t m
  obtain ⟨x,y,z,g,e,p,q⟩ := m
  rw [e]
  refine ⟨_,_,p.trans q,fun w => ⟨fun k => ?_,inside p q⟩⟩
  obtain ⟨_,_,r,h⟩ := cross_section g p q k
  rw [h]
  exact edge 0 r

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep
