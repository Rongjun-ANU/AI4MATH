import ParityTunneling.FiveMomentFormula
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.Lemmas

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The bounded cap correction for the exact Vigneron residue and sector S₂.
In fact the error converges on each of the four length/residue choices. -/
namespace ParityTunneling.FiveMoment
open Filter Asymptotics
open scoped Topology
noncomputable section

private theorem root_bounds : 0<rate 0 ∧ ∀ j : Four, j≠0 → |rate j/rate 0|<1 := by
  have sq : Real.sqrt 5^2=5 := Real.sq_sqrt (by norm_num)
  have lo : 2<Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hi : Real.sqrt 5<5/2 := by nlinarith [Real.sqrt_nonneg 5]
  have pos : 0<rate 0 := by norm_num [rate,rad]; linarith
  refine ⟨pos,fun j ne => ?_⟩
  rw [abs_div,abs_of_pos pos,div_lt_one pos,abs_lt]
  fin_cases j <;> norm_num [rate,rad] at * <;> constructor <;> linarith

private theorem cap_pos (e h : Bool) : 0<observe e h (massCoeff 0) := by
  have sq : Real.sqrt 5^2=5 := Real.sq_sqrt (by norm_num)
  have lo := Real.sqrt_nonneg 5
  cases e <;> cases h <;> norm_num [observe,massCoeff,rad,boundary,Fin.sum_univ_four] <;> nlinarith

def mean (e h : Bool) (n : Nat) : ℝ :=
  totalMoment e (residueFor e h) n / (population e (residueFor e h) n : ℝ)

theorem centered_limit (e h : Bool) :
    Tendsto (fun n : Nat => mean e h n - n*bulk) atTop
      (𝓝 (observe e h (offsetCoeff 0) / observe e h (massCoeff 0))) := by
  let A (j : Four) := observe e h (massCoeff j)
  let B (j : Four) := observe e h (offsetCoeff j)
  let C (j : Four) := observe e h (slopeCoeff j)
  let u (j : Four) := rate j / rate 0
  let Z (n : Nat) := ∑ j : Four, u j^n*A j
  let Y (n : Nat) := ∑ j : Four, (u j^n*B j + (n*u j^n)*(C j-bulk*A j))
  have u0 : u 0=1 := div_self root_bounds.1.ne'
  have c0 : C 0=bulk*A 0 := by
    dsimp [C,A,observe]; simp only [leading_slope,Finset.mul_sum,mul_assoc]
  have vanish (j : Four) (ne : j≠0) : Tendsto (fun n : Nat => u j^n) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_mul_const_pow_of_abs_lt_one 0 (root_bounds.2 j ne)
  have massLim : Tendsto Z atTop (𝓝 (A 0)) := by
    have H (j : Four) : Tendsto (fun n : Nat => u j^n*A j) atTop (𝓝 (if j=0 then A 0 else 0)) := by
      by_cases hj : j=0
      · subst j; simp [u0]
      · simpa [hj] using (vanish j hj).mul_const (A j)
    simpa [Z] using tendsto_finsetSum Finset.univ (fun j _ => H j)
  have momentLim : Tendsto Y atTop (𝓝 (B 0)) := by
    have H (j : Four) : Tendsto (fun n : Nat => u j^n*B j+(n*u j^n)*(C j-bulk*A j))
        atTop (𝓝 (if j=0 then B 0 else 0)) := by
      by_cases hj : j=0
      · subst j; simp [u0,c0]
      · have H' := tendsto_self_mul_const_pow_of_abs_lt_one (root_bounds.2 j hj)
        simpa [u,hj] using ((vanish j hj).mul_const (B j)).add (H'.mul_const (C j-bulk*A j))
    simpa [Y] using tendsto_finsetSum Finset.univ (fun j _ => H j)
  have sumDiv (f : Four → ℝ) (v : ℝ) : (∑ j, f j)/v=∑ j, f j/v := by simp only [div_eq_mul_inv,Finset.sum_mul]
  have z (n : Nat) : Z n=150*(population e (residueFor e h) n : ℝ)/rate 0^n := by
    rw [(closed_formula e h n).1,sumDiv]; apply Finset.sum_congr rfl
    intro j _; dsimp [u,A]; rw [div_pow]; ring
  have y (n : Nat) : Y n=
      (150*(totalMoment e (residueFor e h) n : ℝ) - n*bulk*(150*(population e (residueFor e h) n : ℝ)))/rate 0^n := by
    rw [(closed_formula e h n).1,(closed_formula e h n).2,Finset.mul_sum,← Finset.sum_sub_distrib,sumDiv]
    apply Finset.sum_congr rfl; intro j _
    dsimp [u,A,B,C]; rw [div_pow]; ring
  apply (momentLim.div massLim (cap_pos e h).ne').congr'
  filter_upwards [massLim.eventually_ne (cap_pos e h).ne'] with n hn
  have p : (population e (residueFor e h) n : ℝ)≠0 := by intro eq; exact hn (by simp [z,eq])
  change Y n/Z n=_
  rw [z,y,mean]
  field_simp [p,root_bounds.1.ne']

/-- Here k is the actual number of circumferential cuts: 2n+1 or 2n+2. -/
theorem conditioned_mean_bigO (e h : Bool) :
    (fun n : Nat => mean e h n - bulk*((GradedGluing.belts e n + 1 : Nat) : ℝ)/2)
      =O[atTop] (fun _ : Nat => (1:ℝ)) := by
  let c : ℝ := if e then 1 else 1/2
  have H := (centered_limit e h).sub_const (bulk*c)
  have lim : Tendsto (fun n : Nat => mean e h n - bulk*((GradedGluing.belts e n + 1 : Nat) : ℝ)/2)
      atTop (𝓝 (observe e h (offsetCoeff 0)/observe e h (massCoeff 0)-bulk*c)) := by
    apply H.congr
    intro n; cases e <;> simp [GradedGluing.belts,c] <;> ring
  exact lim.isBigO_one ℝ
end
end ParityTunneling.FiveMoment
