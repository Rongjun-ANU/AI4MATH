import Toroidal.Period
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.Finite

namespace Toroidal.PeriodData
open Filter
open scoped Topology

variable {a b m : ℤ} (D : PeriodData a b m)

theorem off_diagonal :
    |a*(D.q-D.r)+b*(D.p+D.t-D.r)| ≤ 4*m := by
  have e : (a:ℝ)*(D.q-D.r)+b*(D.p+D.t-D.r)=D.f-D.g := by
    linear_combination D.w12-D.w21
  have bound := (abs_sub D.f D.g).trans (add_le_add D.bf D.bg)
  rw [← e] at bound
  exact_mod_cast (show |(a:ℝ)*(D.q-D.r)+b*(D.p+D.t-D.r)| ≤ 4*m by linarith)

theorem skew_coeff_bound (ha : b<a) (hb : 0<b) (hm : 0<m) (sm : 1000*m<a) :
    |D.q-D.r| ≤ 48*m := by
  let S := D.x+D.y+D.z
  have A : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have B : (0:ℝ) ≤ b := by exact_mod_cast hb.le
  have M : (0:ℝ) < m := by exact_mod_cast hm
  have ab : (b:ℝ) ≤ a := by exact_mod_cast ha.le
  have S0 : 0 ≤ S := by dsimp [S]; linarith [D.lx,D.ly,D.lz]
  have K : (a:ℝ)^2 ≤ normSq a b := by
    unfold normSq; push_cast; nlinarith [mul_nonneg (show (0:ℝ) ≤ a by linarith) B,sq_nonneg (b:ℝ)]
  have pos : (0:ℝ)<normSq a b := by nlinarith [sq_nonneg ((a:ℝ)-1)]
  have e := D.skew ha hb hm
  have sl := D.length_bound ha hb hm sm
  change S ≤ _ at sl
  have ub : |(normSq a b:ℝ)*((D.r-D.q:ℤ):ℝ)| ≤ (b:ℝ)*S+12*a*m := by
    have t := abs_add_le ((normSq a b:ℝ)*((D.r-D.q:ℤ):ℝ)-b*S) (b*S)
    rw [sub_add_cancel,abs_of_nonneg (mul_nonneg B S0)] at t
    change |_ - (b:ℝ)*S| ≤ _ at e
    linarith
  rw [abs_mul,abs_of_pos pos] at ub
  have bound : (normSq a b:ℝ)*|((D.r-D.q:ℤ):ℝ)| ≤ (normSq a b:ℝ)*(48*m) := by
    nlinarith [mul_le_mul_of_nonneg_right ab S0,mul_le_mul_of_nonneg_left sl (show (0:ℝ)≤a by linarith),
      mul_le_mul_of_nonneg_right K M.le,
      mul_nonneg (mul_nonneg (show (0:ℝ)≤a by linarith) (sub_nonneg.mpr A)) M.le]
  rw [abs_sub_comm]
  exact_mod_cast (le_of_mul_le_mul_left bound pos)

/-- Irrational limits are separated from every bounded finite set of integral
linear relations. Applies pointwise to the matrices of escaping colorings. -/
theorem irrational_growth {A B M : ℕ → ℤ} {ρ : ℝ} (rho : Irrational ρ)
    (ab : ∀ n, B n<A n) (hb : ∀ n, 0<B n) (hm : ∀ n, 0<M n)
    (C : ∀ n, PeriodData (A n) (B n) (M n))
    (bg : Tendsto B atTop atTop)
    (ratio : Tendsto (fun n => (A n : ℝ)/B n) atTop (𝓝 ρ)) :
    Tendsto M atTop atTop := by
  classical
  apply tendsto_atTop.2
  intro N
  let T := max 1 N
  have TN : N ≤ T := le_max_right ..
  have T0 : 0 ≤ T := (by dsimp [T]; omega)
  obtain ⟨R,Rgt⟩ := exists_int_gt (|ρ|+1)
  have R0 : 0 < R := by exact_mod_cast (show (0:ℝ)<R by linarith [abs_nonneg ρ])
  have ratioLt := ratio.eventually_lt_const (show ρ < (R:ℝ) by linarith [le_abs_self ρ])
  let L := (48*R+4)*T
  let I := Finset.Icc (-48*T) (48*T)
  let J := Finset.Icc (-L) L
  have big := (tendsto_atTop.1 bg) (1584*T+2)
  have br : Tendsto (fun n => (B n:ℝ)) atTop atTop := tendsto_intCast_atTop_atTop.comp bg
  have err : Tendsto (fun n => (4*(T:ℝ))/(B n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop br
  have avoid : ∀ᶠ n in atTop, ∀ u ∈ I, ∀ v ∈ J, u≠0 →
        4*(T:ℝ)/B n < |(A n:ℝ)/B n*u+v| := by
    apply I.eventually_all.2
    intro u _
    apply J.eventually_all.2
    intro v _
    by_cases zero : u=0
    · exact Eventually.of_forall fun _ ne => (ne zero).elim
    · have ne : ρ*u+v≠0 := by
        intro he
        apply rho.ne_rational (-v) u
        apply (eq_div_iff (by exact_mod_cast zero)).2
        push_cast; linarith
      have lim := ((ratio.mul_const (u:ℝ)).add_const (v:ℝ)).abs
      exact (err.eventually_lt lim (abs_pos.mpr ne)).mono (fun _ hh _ => hh)
  filter_upwards [big,ratioLt,avoid] with n bn rn av
  by_contra! bad
  have mt : M n ≤ T := by omega
  have sm : 1000*M n < A n := by have := ab n; omega
  let u := (C n).q-(C n).r
  let v := (C n).p+(C n).t-(C n).r
  have U : |u| ≤ 48*T := (skew_coeff_bound (C n) (ab n) (hb n) (hm n) sm).trans (by omega)
  have ol : |A n*u+B n*v| ≤ 4*T := (off_diagonal (C n)).trans (by omega)
  have bpos : (0:ℝ)<B n := by exact_mod_cast hb n
  have AR : A n ≤ R*B n := by
    exact_mod_cast ((div_lt_iff₀ bpos).mp rn).le
  have V : |v| ≤ L := by
    have t := abs_sub (A n*u+B n*v) (A n*u)
    rw [add_sub_cancel_left,abs_mul,abs_mul,abs_of_pos ((hb n).trans (ab n)),abs_of_pos (hb n)] at t
    have scaled : B n*|v| ≤ B n*L := by
      dsimp [L]
      nlinarith [mul_le_mul_of_nonneg_left U ((hb n).trans (ab n)).le,
        mul_le_mul_of_nonneg_right AR T0, mul_nonneg (show 0 ≤ B n-1 by have := hb n; omega) T0]
    exact le_of_mul_le_mul_left scaled (hb n)
  by_cases hu : u=0
  · have q := (C n).zero_skew (ab n) (hb n) (hm n) (sub_eq_zero.mp hu).symm
    nlinarith [mul_nonneg (show 0 ≤ B n-1 by have := hb n; omega) (hb n).le]
  · have ui : u ∈ I := by simp only [I,Finset.mem_Icc]; have := abs_le.mp U; omega
    have vi : v ∈ J := Finset.mem_Icc.mpr (abs_le.mp V)
    have x := av u ui v vi hu
    have oi : |(A n:ℝ)*u+B n*v| ≤ 4*T := by exact_mod_cast ol
    have eq : (A n:ℝ)/B n*u+v=(A n*u+B n*v)/(B n:ℝ) := by
      push_cast; field_simp
    rw [eq,abs_div,abs_of_pos bpos] at x
    exact (not_lt_of_ge (div_le_div_of_nonneg_right oi bpos.le)) x

end Toroidal.PeriodData
