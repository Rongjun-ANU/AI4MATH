import Mathlib.Tactic

namespace Toroidal

/-- Four entries of the integral homology matrix, three total half-lengths, and
the four total endpoint errors. Multiplying the paper's means by m avoids
division throughout the proof. -/
structure PeriodData (a b m : ℤ) where
  p : ℤ
  q : ℤ
  r : ℤ
  t : ℤ
  x : ℝ
  y : ℝ
  z : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  detA : |p*t-q*r| = m
  lx : (m : ℝ) / 2 ≤ x
  ly : (m : ℝ) / 2 ≤ y
  lz : (m : ℝ) / 2 ≤ z
  be : |e| ≤ 2*m
  bf : |f| ≤ 2*m
  bg : |g| ≤ 2*m
  bh : |h| ≤ 2*m
  w11 : (a : ℝ)*p + b*r = x+y+e
  w12 : (a : ℝ)*q + b*t = y+f
  w21 : -(b : ℝ)*p + (a+b)*r = y+g
  w22 : -(b : ℝ)*q + (a+b)*t = y+z+h

def normSq (a b : ℤ) : ℤ := a*a+a*b+b*b

private theorem linear_box {a b i j V : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : |i| ≤ V) (hj : |j| ≤ V) : |a*i-b*j| ≤ (a+b)*V := calc
  _ ≤ |a*i| + |b*j| := abs_sub _ _
  _ = a*|i|+b*|j| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hi ha, mul_le_mul_of_nonneg_left hj hb]

private theorem det_box {a b c d V : ℝ}
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V) (hd : |d| ≤ V) :
    |a*d-b*c| ≤ 2*V^2 := calc
  _ ≤ |a*d|+|b*c| := abs_sub _ _
  _ = |a| * |d| + |b| * |c| := by rw [abs_mul, abs_mul]
  _ ≤ _ := by nlinarith [mul_le_mul ha hd (abs_nonneg _) ((abs_nonneg _).trans ha),
    mul_le_mul hb hc (abs_nonneg _) ((abs_nonneg _).trans hb)]

/-- A nonzero integral column, acted on by W, cannot be small in both coordinates. -/
private theorem short_column {a b : ℤ} (ha : b < a) (hb : 0 < b)
    (i j : ℤ) (hn : i ≠ 0 ∨ j ≠ 0) {v w V : ℝ}
    (hv : (a : ℝ)*i+b*j = v) (hw : -(b : ℝ)*i+(a+b)*j = w)
    (bv : |v| ≤ V) (bw : |w| ≤ V) :
    (normSq a b : ℝ) ≤ 3*a*V := by
  have A : (0 : ℝ) < a := by exact_mod_cast (lt_trans hb ha)
  have B : (0 : ℝ) < b := by exact_mod_cast hb
  have AB : (b : ℝ) < a := by exact_mod_cast ha
  have V0 := (abs_nonneg v).trans bv
  have K : (0 : ℝ) ≤ (a : ℝ)*a+a*b+b*b := by positivity
  unfold normSq
  push_cast
  rcases hn with hi | hj
  · have I : (1 : ℝ) ≤ |(i : ℝ)| := by exact_mod_cast (show (1 : ℤ) ≤ |i| by have := abs_pos.mpr hi; omega)
    have eq : ((a : ℝ)*a+a*b+b*b)*i = (a+b)*v-b*w := by rw [← hv, ← hw]; ring
    have bd := linear_box (by linarith : (0:ℝ) ≤ a+b) B.le bv bw
    rw [← eq, abs_mul, abs_of_nonneg K] at bd
    nlinarith [mul_le_mul_of_nonneg_left I K, mul_nonneg (sub_nonneg.mpr AB.le) V0]
  · have J : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast (show (1 : ℤ) ≤ |j| by have := abs_pos.mpr hj; omega)
    have eq : ((a : ℝ)*a+a*b+b*b)*j = b*v-a*(-w) := by rw [← hv, ← hw]; ring
    have bd' := linear_box B.le A.le bv (show |-w| ≤ V by simpa using bw)
    rw [← eq, abs_mul, abs_of_nonneg K] at bd'
    nlinarith [mul_le_mul_of_nonneg_left J K, mul_nonneg (sub_nonneg.mpr AB.le) V0,
      mul_nonneg A.le V0]

namespace PeriodData
variable {a b m : ℤ} (D : PeriodData a b m)

theorem determinant :
    |(D.x+D.y+D.e)*(D.y+D.z+D.h)-(D.y+D.f)*(D.y+D.g)| =
        (normSq a b : ℝ)*m := by
  rw [← D.w11, ← D.w12, ← D.w21, ← D.w22]
  have eq : ((a : ℝ)*D.p+b*D.r)*(-(b : ℝ)*D.q+(a+b)*D.t) -
      ((a : ℝ)*D.q+b*D.t)*(-(b : ℝ)*D.p+(a+b)*D.r) =
      (normSq a b : ℝ) * ((D.p:ℝ)*D.t-D.q*D.r) := by unfold normSq; push_cast; ring
  rw [eq, abs_mul]
  have kpos : (0 : ℤ) ≤ normSq a b := by
    unfold normSq; nlinarith [sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
  have det : |(D.p:ℝ)*D.t-D.q*D.r| = m := by exact_mod_cast D.detA
  rw [abs_of_nonneg (by exact_mod_cast kpos), det]

private theorem entry_bound {u v : ℝ} (hu : 0 ≤ u) (hv : |v| ≤ 2*m) :
    |u+v| ≤ u+2*m := (abs_add_le ..).trans (by rw [abs_of_nonneg hu]; linarith)

theorem skew (ha : b < a) (hb : 0 < b) (hm : 0 < m) :
    |(normSq a b : ℝ)*(D.r-D.q : ℤ) - b*(D.x+D.y+D.z)| ≤ 12*a*m := by
  have A : (0 : ℝ) ≤ a := by exact_mod_cast (le_of_lt (lt_trans hb ha))
  have B : (0 : ℝ) ≤ b := by exact_mod_cast hb.le
  have AB : (b : ℝ) ≤ a := by exact_mod_cast ha.le
  have M : (0:ℝ) ≤ m := by exact_mod_cast hm.le
  have eq : (normSq a b : ℝ)*(D.r-D.q : ℤ) - b*(D.x+D.y+D.z) =
      b*D.e + a*D.g - (a+b)*D.f + b*D.h := by
    unfold normSq; push_cast
    linear_combination (b:ℝ)*D.w11 + (a:ℝ)*D.w21 - (a+b:ℝ)*D.w12 + (b:ℝ)*D.w22
  rw [eq]
  have h1 := linear_box B A D.be (show |-D.g| ≤ 2*m by simpa using D.bg)
  have h2 := linear_box B (add_nonneg A B) D.bh D.bf
  have ht := abs_add_le ((b:ℝ)*D.e-a*(-D.g)) (b*D.h-(a+b)*D.f)
  rw [show (b:ℝ)*D.e + a*D.g - (a+b)*D.f + b*D.h =
      (b*D.e-a*(-D.g))+(b*D.h-(a+b)*D.f) by ring]
  nlinarith [mul_nonneg (sub_nonneg.mpr AB) M, mul_nonneg A M]

private theorem perturbed_det {x y z e f g h m : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (he : |e| ≤ 2*m) (hf : |f| ≤ 2*m) (hg : |g| ≤ 2*m) (hh : |h| ≤ 2*m) :
    |(x+y+e)*(y+z+h)-(y+f)*(y+g) - (x*y+y*z+z*x)| ≤ 8*m*(x+y+z)+8*m^2 := by
  have M := (abs_nonneg e).trans he
  have h1 := linear_box (add_nonneg hx hy) (add_nonneg hy hz) hh
    (show |-e| ≤ 2*m by simpa using he)
  have h2 := linear_box hy hy hf (show |-g| ≤ 2*m by simpa using hg)
  have h3 := det_box he hf hg hh
  let U := (x+y)*h-(y+z)*(-e)
  let V := y*f-y*(-g)
  let W := e*h-f*g
  have t1 := abs_sub U V
  have t2 := abs_add_le (U-V) W
  have eq : (x+y+e)*(y+z+h)-(y+f)*(y+g)-(x*y+y*z+z*x)=(U-V)+W := by
    dsimp [U,V,W]; ring
  rw [eq]
  change |U| ≤ _ at h1
  change |V| ≤ _ at h2
  change |W| ≤ _ at h3
  nlinarith [mul_nonneg hx M, mul_nonneg hy M, mul_nonneg hz M]

/-- This is the elongation estimate of Step 2 expressed using total half-lengths. -/
theorem length_bound (ha : b < a) (hb : 0 < b) (hm : 0 < m) (small : 1000*m < a) :
    D.x+D.y+D.z ≤ 36*a*m := by
  have A : (0:ℝ) < a := by exact_mod_cast (lt_trans hb ha)
  have B : (0:ℝ) < b := by exact_mod_cast hb
  have M : (0:ℝ) < m := by exact_mod_cast hm
  have sm : (1000:ℝ)*m < a := by exact_mod_cast small
  have K : (a:ℝ)^2 < normSq a b := by
    unfold normSq; push_cast; nlinarith [mul_pos A B, sq_nonneg (b:ℝ)]
  have X : 0 ≤ D.x := by linarith [D.lx]
  have Y : 0 ≤ D.y := by linarith [D.ly]
  have Z : 0 ≤ D.z := by linarith [D.lz]
  have nd : D.p*D.t-D.q*D.r ≠ 0 := by
    intro eq
    have h := D.detA
    rw [eq, abs_zero] at h
    omega
  have cd := short_column ha hb (D.p-D.q) (D.r-D.t)
    (by by_contra! hh; apply nd; obtain ⟨h,j⟩ := hh; rw [sub_eq_zero.mp h, sub_eq_zero.mp j]; ring)
    (v := D.x+D.e-D.f) (w := -D.z+D.g-D.h) (V := D.x+D.z+4*m)
    (by push_cast; linarith [D.w11,D.w12]) (by push_cast; linarith [D.w21,D.w22])
  let s := max D.x (max D.y D.z)
  let S := D.x+D.y+D.z
  let u := S-s
  have sx : D.x ≤ s := le_max_left .. 
  have sy : D.y ≤ s := (le_max_left ..).trans (le_max_right ..)
  have sz : D.z ≤ s := (le_max_right ..).trans (le_max_right ..)
  have cases_s : s = D.x ∨ s = D.y ∨ s = D.z := by
    rcases max_choice D.x (max D.y D.z) with h|h
    · exact Or.inl h
    · rcases max_choice D.y D.z with h'|h'
      · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr (h.trans h'))
  have L : (normSq a b : ℝ) ≤ 3*a*(u+4*m) := by
    have c1 : (normSq a b : ℝ) ≤ 3*a*(D.x+D.y+4*m) := by
      apply short_column ha hb D.p D.r (by by_contra! hh; apply nd; simp [hh]) D.w11 D.w21
      · linarith [entry_bound (add_nonneg X Y) D.be]
      · linarith [entry_bound Y D.bg]
    have c2 : (normSq a b : ℝ) ≤ 3*a*(D.y+D.z+4*m) := by
      apply short_column ha hb D.q D.t (by by_contra! hh; apply nd; simp [hh]) D.w12 D.w22
      · linarith [entry_bound Y D.bf]
      · linarith [entry_bound (add_nonneg Y Z) D.bh]
    have c3 : (normSq a b : ℝ) ≤ 3*a*(D.x+D.z+4*m) := by
      apply cd
      · rw [abs_le]; obtain ⟨_,_⟩ := abs_le.mp D.be; obtain ⟨_,_⟩ := abs_le.mp D.bf; constructor <;> linarith
      · rw [abs_le]; obtain ⟨_,_⟩ := abs_le.mp D.bg; obtain ⟨_,_⟩ := abs_le.mp D.bh; constructor <;> linarith
    rcases cases_s with h|h|h <;> dsimp [u,S] <;> rw [h] <;> linarith
  have am : 1000*(a:ℝ)*m < a^2 := by nlinarith [mul_pos A (sub_pos.mpr sm)]
  have ku : (normSq a b : ℝ) ≤ 6*a*u := by linarith only [L,K,am,mul_nonneg A.le M.le]
  have um : 160*(m:ℝ) < u := by
    by_contra! H
    nlinarith [mul_le_mul_of_nonneg_left H A.le]
  let Q := D.x*D.y+D.y*D.z+D.z*D.x
  have su : s*u ≤ Q := by
    rcases cases_s with h|h|h <;> dsimp [Q,u,S] <;> rw [h] <;>
      nlinarith [mul_nonneg X Y, mul_nonneg Y Z, mul_nonneg X Z]
  have S3 : S ≤ 3*s := by dsimp [S]; linarith
  have Ms : (m:ℝ)/2 ≤ s := D.lx.trans sx
  have error := perturbed_det X Y Z D.be D.bf D.bg D.bh
  have err40 : 8*(m:ℝ)*S+8*(m:ℝ)^2 ≤ 40*m*s := by
    nlinarith [mul_le_mul_of_nonneg_left S3 M.le, mul_le_mul_of_nonneg_left Ms M.le]
  have Qbig : 160*(m:ℝ)*s ≤ Q := by nlinarith [mul_le_mul_of_nonneg_left um.le (X.trans sx)]
  have Qsmall : Q ≤ 2*(normSq a b : ℝ)*m := by
    have hi := (abs_le.mp error).1
    have hd := D.determinant
    have ub := (le_abs_self _).trans hd.le
    change _ ≤ _ - Q at hi
    change _ ≤ 40*(m:ℝ)*s at err40
    dsimp [S] at err40
    linarith only [hi,err40,ub,Qbig,mul_nonneg M.le (X.trans sx)]
  have ks : (normSq a b : ℝ)*s ≤ 12*(normSq a b : ℝ)*a*m := by
    nlinarith [mul_le_mul_of_nonneg_right ku (X.trans sx),
      mul_le_mul_of_nonneg_left su A.le, mul_le_mul_of_nonneg_left Qsmall A.le]
  have kp : (0 : ℝ) < normSq a b := by linarith [sq_nonneg (a:ℝ)]
  have sb : s ≤ 12*a*m := by
    apply le_of_mul_le_mul_left (a := (normSq a b : ℝ)) _ kp
    nlinarith
  change S ≤ _
  linarith

theorem zero_skew (ha : b < a) (hb : 0 < b) (hm : 0 < m) (eq : D.r = D.q) :
    b*b ≤ 1584*m := by
  have A : (0:ℝ) < a := by exact_mod_cast (lt_trans hb ha)
  have B : (0:ℝ) < b := by exact_mod_cast hb
  have M : (0:ℝ) < m := by exact_mod_cast hm
  let S := D.x+D.y+D.z
  have sl : 3*(m:ℝ)/2 ≤ S := by dsimp [S]; linarith [D.lx,D.ly,D.lz]
  have S0 : 0 ≤ S := by linarith
  have sk := D.skew ha hb hm
  rw [eq, sub_self, Int.cast_zero, mul_zero, zero_sub, abs_neg] at sk
  change |(b:ℝ)*S| ≤ _ at sk
  have bs := (le_abs_self _).trans sk
  have X : 0 ≤ D.x := by linarith [D.lx]
  have Y : 0 ≤ D.y := by linarith [D.ly]
  have Z : 0 ≤ D.z := by linarith [D.lz]
  have E : (normSq a b : ℝ)*m ≤ 2*(S+2*m)^2 := by
    rw [← D.determinant]
    apply det_box <;> dsimp [S] <;>
      first | linarith [entry_bound (add_nonneg X Y) D.be] | linarith [entry_bound Y D.bf] |
        linarith [entry_bound Y D.bg] | linarith [entry_bound (add_nonneg Y Z) D.bh]
  have hsq : 2*(S+2*m)^2 ≤ 11*S^2 := by
    have cmp : 3*(S+2*m) ≤ 7*S := by linarith
    nlinarith [mul_self_le_mul_self (show 0 ≤ 3*(S+2*m) by linarith) cmp, sq_nonneg S]
  have prod := mul_le_mul_of_nonneg_right (E.trans hsq) (sq_nonneg (b:ℝ))
  have sq := mul_self_le_mul_self (mul_nonneg B.le S0) bs
  have K : (a:ℝ)^2 ≤ normSq a b := by unfold normSq; push_cast; nlinarith [mul_nonneg A.le B.le, sq_nonneg (b:ℝ)]
  have k2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right K M.le) (sq_nonneg (b:ℝ))
  have AA : (0:ℝ) < a^2*m := by positivity
  have scale : ((a:ℝ)^2*m)*(b*b) ≤ ((a:ℝ)^2*m)*(1584*m) := by nlinarith
  exact_mod_cast (le_of_mul_le_mul_left scale AA)

include D in
theorem universal_of_period (ha : b < a) (hb : 0 < b) (hm : 0 < m) :
    b*b ≤ 1584*m ∨ a ≤ 1584*b*m := by
  by_cases small : 1000*m < a
  · by_cases eq : D.r = D.q
    · exact Or.inl (D.zero_skew ha hb hm eq)
    · right
      have sm : (1000:ℝ)*m < a := by exact_mod_cast small
      have A : (0:ℝ) < a := by exact_mod_cast (lt_trans hb ha)
      have B : (0:ℝ) < b := by exact_mod_cast hb
      have M : (0:ℝ) < m := by exact_mod_cast hm
      have S0 : 0 ≤ D.x+D.y+D.z := by linarith [D.lx,D.ly,D.lz]
      have K : (a:ℝ)^2 < normSq a b := by unfold normSq; push_cast; nlinarith [mul_pos A B,sq_nonneg (b:ℝ)]
      have am := mul_pos A (sub_pos.mpr sm)
      have sk := abs_le.mp (D.skew ha hb hm)
      have qpos : (1:ℤ) ≤ D.r-D.q := by
        by_contra! hn
        have nz : D.r-D.q ≤ -1 := by omega
        have zz : ((D.r-D.q : ℤ):ℝ) ≤ -1 := by exact_mod_cast nz
        nlinarith [mul_le_mul_of_nonneg_left zz (show (0:ℝ) ≤ normSq a b by nlinarith [sq_nonneg (a:ℝ)]),mul_nonneg B.le S0,sk.1]
      have qp : (1:ℝ) ≤ (D.r-D.q : ℤ) := by exact_mod_cast qpos
      have us := mul_le_mul_of_nonneg_left (D.length_bound ha hb hm small) B.le
      have qk := mul_le_mul_of_nonneg_left qp (show (0:ℝ) ≤ normSq a b by nlinarith [sq_nonneg (a:ℝ)])
      have cmp : (a:ℝ)*a ≤ (a:ℝ)*(1584*b*m) := by nlinarith [sk.2,mul_nonneg (mul_nonneg A.le B.le) M.le]
      exact_mod_cast (le_of_mul_le_mul_left cmp A)
  · right
    nlinarith [mul_nonneg (show 0 ≤ b-1 by omega) (show 0 ≤ m by omega)]

end PeriodData
end Toroidal
