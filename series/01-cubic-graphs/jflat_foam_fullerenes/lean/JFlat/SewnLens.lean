/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnCollar

/-! The camera acts on a segment by a positive fractional change of
    parameter. Its endpoints and relative interior are respected,
    and the inverse change gives every point of the drawn segment. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
noncomputable section
open Rays

def weight (a b t : ℝ) := (1-t)*a+t*b
def ratio (a b t : ℝ) := t*b / weight a b t

namespace Ratio
variable {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (lt : t ≤ 1)
include ha hb ht lt

theorem pos : 0 < weight a b t := by
  rcases ht.eq_or_lt with e|h
  · subst t
    simpa [weight] using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr lt) ha.le) (mul_pos h hb)

theorem range : 0 ≤ ratio a b t ∧ ratio a b t ≤ 1 :=
  ⟨div_nonneg (mul_nonneg ht hb.le) (pos ha hb ht lt).le,
    (div_le_one (pos ha hb ht lt)).mpr (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr lt) ha.le))⟩

omit ht lt in
theorem strict (h : 0 < t) (l : t < 1) : 0 < ratio a b t ∧ ratio a b t < 1 :=
  ⟨div_pos (mul_pos h hb) (pos ha hb h.le l.le),
    (div_lt_one (pos ha hb h.le l.le)).mpr (lt_add_of_pos_left _ (mul_pos (sub_pos.mpr l) ha))⟩

theorem one_sub : 1 - ratio a b t = (1-t)*a / weight a b t := by
  conv_lhs => lhs; rw [← div_self (pos ha hb ht lt).ne']
  rw [ratio,← sub_div,weight,add_sub_cancel_right]

theorem recover : ratio a b (ratio b a t) = t := by
  have w := (pos hb ha ht lt).ne'
  have h : weight a b (ratio b a t) = a*b / weight b a t := by
    rw [weight,one_sub hb ha ht lt,ratio]
    field_simp
    ring
  rw [ratio,h,ratio]
  field_simp

theorem scale (x y : ℝ) :
    weight x y t / weight a b t = weight (x/a) (y/b) (ratio a b t) := by
  unfold weight
  rw [one_sub ha hb ht lt,ratio]
  unfold weight
  have w := (pos ha hb ht lt).ne'
  unfold weight at w
  field_simp

end Ratio

variable {w : Web}

def draw (V : View w) (x : XYZ) := PL.xy (V.project ((64:ℝ) • x))
def dist (V : View w) (x : XYZ) := V.gap ((64:ℝ) • x)

theorem cast_gap (V : View w) (p : Rays.Vec) :
    dist V (point p) = 64 * ((Rays.dot V.front.v V.v - Rays.dot V.front.v p : Int) : ℝ) := by
  rw [dist,View.gap,View.apex,View.lin,View.lin,View.cast_dot,View.cast_dot,Int.cast_sub,mul_sub]

theorem node_xy (k : sighted w = true) (i h : Nat) (o : Bool) :
    PL.xy (node w o h i).point = draw (chart w k) (point (ray (vertices w) i)) := by
  let p := ray (vertices w) i
  let V := chart w k
  let q := (Rays.dot V.front.v V.v - Rays.dot V.front.v p : Int)
  have r : ∀ x y : Int, (↑(x-y) : ℝ)/q = (64*x-64*y)/(64*q) := by
    intro x y
    rw [Int.cast_sub,← mul_sub,mul_div_mul_left _ _ (by norm_num : (64:ℝ) ≠ 0)]
  change ((↑(p.1-V.v.1) : ℝ)/q, (↑(p.2.1-V.v.2.1) : ℝ)/q) =
    ((64*(p.1:ℝ)-64*(V.v.1:ℝ))/dist V (point p),
     (64*(p.2.1:ℝ)-64*(V.v.2.1:ℝ))/dist V (point p))
  rw [cast_gap,r,r]

theorem node_pos (k : sighted w = true) {i h : Nat} {o : Bool} (m : 0 < (node w o h i).d) :
    0 < dist (chart w k) (point (ray (vertices w) i)) := by
  rw [cast_gap]
  exact mul_pos (by norm_num) (Int.cast_pos.mpr m)

theorem linear_interp {f : XYZ → ℝ} (hf : Tri.Linear f) (x y : XYZ) (t : ℝ) :
    f ((64:ℝ) • mix x y t) = weight (f ((64:ℝ) • x)) (f ((64:ℝ) • y)) t := by
  have e := hf ((64:ℝ) • x) ((64:ℝ) • y) y (1-t) t 0 (by ring)
  rw [mix,smul_add,smul_comm (64:ℝ) (1-t),smul_comm (64:ℝ) t]
  simpa only [Tri.bary,zero_smul,zero_mul,add_zero,weight] using e

theorem interpolates (V : View w) {x y : XYZ} (hx : 0 < dist V x) (hy : 0 < dist V y)
    {t : ℝ} (ht : 0 ≤ t) (lt : t ≤ 1) :
    draw V (mix x y t) = blend (draw V x) (draw V y) (ratio (dist V x) (dist V y) t) := by
  obtain ⟨p,q,r⟩ := V.horizontal
  have u := linear_interp p x y t
  have v := linear_interp q x y t
  rw [draw,View.project,PL.xy,u,v,linear_interp r]
  exact Prod.ext (Ratio.scale hx hy ht lt _ _) (Ratio.scale hx hy ht lt _ _)

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
