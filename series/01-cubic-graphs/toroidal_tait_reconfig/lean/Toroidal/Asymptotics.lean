import Toroidal.Threshold
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Fibonacci

namespace Toroidal
open Asymptotics Filter
open scoped Topology

def diagonalOrder (b : ℕ) : ℕ :=
  let a := b^3+1
  2*(a^2+a*b+b^2)

noncomputable def diagonalCanonical (b : ℕ) : ℝ := canonicalBeta ((b^3+1:ℕ):ℤ) b
noncomputable def diagonalGraph (b : ℕ) : ℝ := graphBeta ((b^3+1:ℕ):ℤ) b
noncomputable def cubeRootOrder (b : ℕ) : ℝ := (diagonalOrder b:ℝ) ^ ((3:ℝ)⁻¹)

private theorem diagonal_real (b : ℕ) (hb : 0<b) :
    diagonalCanonical b ≤ 6*cubeRootOrder b ∧ cubeRootOrder b ≤ 2376*diagonalCanonical b ∧
    diagonalCanonical b ≤ diagonalGraph b := by
  obtain ⟨low,up,nl,nu,gl⟩ := diagonal b hb
  have l : (b:ℝ)^2 ≤ 792*diagonalCanonical b := by unfold diagonalCanonical; exact_mod_cast low
  have u : diagonalCanonical b ≤ 6*(b:ℝ)^2 := by unfold diagonalCanonical; exact_mod_cast up
  have w : (b:ℝ)^2 ≤ cubeRootOrder b := by
    apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num : (0:ℝ)<3)).2
    rw [show (3:ℝ)=(3:ℕ) by norm_num, Real.rpow_natCast]
    have e : 2*(b:ℝ)^6 ≤ diagonalOrder b := by exact_mod_cast nl
    nlinarith [sq_nonneg ((b:ℝ)^3)]
  have v : cubeRootOrder b ≤ 3*(b:ℝ)^2 := by
    apply (Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num : (0:ℝ)<3)).2
    rw [show (3:ℝ)=(3:ℕ) by norm_num, Real.rpow_natCast]
    have e : (diagonalOrder b:ℝ) ≤ 14*(b:ℝ)^6 := by exact_mod_cast nu
    norm_num only [Nat.cast_ofNat]
    nlinarith [sq_nonneg ((b:ℝ)^3)]
  exact ⟨by linarith,by linarith,by unfold diagonalCanonical diagonalGraph; exact_mod_cast gl⟩

theorem sharp_diagonal :
    diagonalCanonical =Θ[atTop] cubeRootOrder ∧ cubeRootOrder =O[atTop] diagonalGraph ∧
    Tendsto (fun b => graphBeta ((b^3+1:ℕ):ℤ) b) atTop atTop := by
  have nonneg (b : ℕ) : 0 ≤ cubeRootOrder b := Real.rpow_nonneg (by positivity) _
  have cc (b : ℕ) : 0 ≤ diagonalCanonical b := by unfold diagonalCanonical; positivity
  have gc (b : ℕ) : 0 ≤ diagonalGraph b := by unfold diagonalGraph; positivity
  refine ⟨⟨isBigO_iff.2 ⟨6,?_⟩,isBigO_iff.2 ⟨2376,?_⟩⟩,isBigO_iff.2 ⟨2376,?_⟩,?_⟩
  · filter_upwards [eventually_ge_atTop 1] with b hb
    simpa [Real.norm_eq_abs,abs_of_nonneg (cc b),abs_of_nonneg (nonneg b)] using (diagonal_real b hb).1
  · filter_upwards [eventually_ge_atTop 1] with b hb
    simpa [Real.norm_eq_abs,abs_of_nonneg (cc b),abs_of_nonneg (nonneg b)] using (diagonal_real b hb).2.1
  · filter_upwards [eventually_ge_atTop 1] with b hb
    simp only [Real.norm_eq_abs,abs_of_nonneg (gc b),abs_of_nonneg (nonneg b)]
    linarith [(diagonal_real b hb).2.1,(diagonal_real b hb).2.2]
  · apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop (792*N+1)] with b h
    have pos : 0<b := by omega
    obtain ⟨l,_,_,_,g⟩ := diagonal b pos
    have sq : b ≤ b^2 := by nlinarith [Nat.mul_le_mul_left b (show 1≤b by omega)]
    omega

/-- Counterexamples to any proposed uniform constant on arbitrarily large
denominators. Consecutive Fibonacci numbers have bounded irrational limit slope. -/
theorem no_uniform_upper (C : ℝ) (B₀ : ℕ) :
    ∃ a b : ℕ, IsCoprime (a:ℤ) (b:ℤ) ∧ 0<b ∧ b<a ∧ B₀≤b ∧
      C * min ((b:ℝ)^2) ((a:ℝ)/b) < canonicalBeta a b := by
  let A := fun n => Nat.fib (n+2+1)
  let B := fun n => Nat.fib (n+2)
  have bg : Tendsto B atTop atTop := Nat.fib_add_two_strictMono.tendsto_atTop
  have ab (n) : B n<A n := Nat.fib_add_two_strictMono (Nat.lt_succ_self n)
  have hb (n) : 0<B n := Nat.fib_pos.mpr (by omega)
  have cop (n) : IsCoprime (A n:ℤ) (B n:ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa [A,B] using (Nat.fib_coprime_fib_succ (n+2)).symm)
  have lim := tendsto_fib_succ_div_fib_atTop.comp (tendsto_add_atTop_nat 2)
  have growth := irrational_beta Real.goldenRatio_irrational ab hb cop bg lim
  obtain ⟨K,hK⟩ := exists_nat_gt (2*|C|)
  obtain ⟨n,hn,gn⟩ := ((tendsto_atTop.1 bg B₀).and (tendsto_atTop.1 growth K)).exists
  refine ⟨A n,B n,cop n,hb n,ab n,hn,?_⟩
  have a2 : A n ≤ 2*B n := by
    change Nat.fib ((n+1)+2) ≤ _
    rw [Nat.fib_add_two]
    have e := Nat.fib_le_fib_succ (n := n+1)
    change Nat.fib (n+1)+Nat.fib (n+1+1) ≤ 2*Nat.fib (n+1+1)
    omega
  have rb : (A n:ℝ)/B n ≤ 2 := (div_le_iff₀ (by exact_mod_cast hb n)).2 (by exact_mod_cast a2)
  have yl := (min_le_right ((B n:ℝ)^2) _).trans rb
  have yl0 : 0 ≤ min ((B n:ℝ)^2) ((A n:ℝ)/B n) := le_min (sq_nonneg _) (by positivity)
  have small := mul_le_mul (le_abs_self C) yl yl0 (abs_nonneg C)
  have groot : (K:ℝ) ≤ canonicalBeta (A n) (B n) := by exact_mod_cast gn
  linarith

end Toroidal
