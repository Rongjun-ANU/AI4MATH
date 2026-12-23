import Mathlib.NumberTheory.Bertrand
import SATG.CGLBridge
import SATG.L1Energy
import SATG.Maximum
import SATG.Defect
import SATG.MainTheorem
import SATG.L3Asymptotic

/-!
KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz · 23 December 2026

Explicit finite, sequential and critical-window consequences used in A1.
-/

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace SATG
namespace Data
noncomputable section
set_option autoImplicit false

variable (d : Data)

theorem intervalIndex_bijective :
    Function.Bijective (fun i : Fin d.L =>
      (⟨d.intervalIndex i, Finset.mem_Ioc.mpr (intervalIndex_bounds d i)⟩ :
        {n // n ∈ Finset.Ioc d.L (2 * d.L)})) := by
  constructor
  · intro i j h
    have he : d.intervalIndex i = d.intervalIndex j := congrArg Subtype.val h
    apply Fin.ext
    unfold intervalIndex at he
    omega
  · rintro ⟨n, hn⟩
    obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hn
    refine ⟨⟨n - d.L - 1, by omega⟩, Subtype.ext ?_⟩
    change d.L + (n - d.L - 1) + 1 = n
    omega

theorem twisted_interval_injective :
    Function.Injective (fun i => d.h * d.intervalResidue i) :=
  fun _ _ h => Character.intervalResidue_injective d (mul_left_cancel₀ d.hh h)

theorem expP_intCast (j : ℤ) :
    d.expP (j : ZMod d.p) =
      Complex.exp (2 * Real.pi * Complex.I * j / d.p) :=
  ZMod.stdAddChar_coe j

theorem defect_common_witness (u v w : Weight d.L) :
    ∃ χ : DirichletCharacter ℂ d.p, χ ≠ 1 ∧ ∃ ζu ζv ζw : Circle,
      d.phaseDistance u χ ζu = d.phaseMin u χ ∧
      d.phaseDistance v χ ζv = d.phaseMin v χ ∧
      d.phaseDistance w χ ζw = d.phaseMin w χ ∧
      d.defect u v w = max (d.phaseDistance u χ ζu)
        (max (d.phaseDistance v χ ζv) (d.phaseDistance w χ ζw)) := by
  obtain ⟨χ, hχ, hd⟩ := d.defect_attained u v w
  obtain ⟨s, t, r, hu, hv, hw⟩ := Character.phaseMin_attained_triple d u v w χ
  exact ⟨χ, hχ, s, t, r, hu, hv, hw, by rw [hu, hv, hw, hd]⟩

theorem gram_hermitian (F : LargeSet d) : (d.gram F).IsHermitian := by
  change (d.gram F).conjTranspose = d.gram F
  ext i j
  simp [gram, Matrix.conjTranspose_apply, star_sum, mul_comm]

theorem gram_singleton_norm (χ : DirichletCharacter ℂ d.p) :
    ‖d.gram {χ}‖ = 1 := by
  classical
  let : Nonempty {ψ // ψ ∈ ({χ} : LargeSet d)} := ⟨⟨χ, Finset.mem_singleton_self _⟩⟩
  have h : d.gram {χ} = 1 := by
    ext i j
    have he : i = j := Subtype.ext
      ((Finset.mem_singleton.mp i.property).trans (Finset.mem_singleton.mp j.property).symm)
    subst j
    rw [gram_diagonal, Matrix.one_apply_eq]
  rw [h, norm_one]

theorem gram_empty_norm : ‖d.gram ∅‖ = 0 := by
  have h : d.gram ∅ = 0 := by
    ext i
    exact (Finset.notMem_empty _ i.property).elim
  rw [h, norm_zero]

theorem charCoefficient_eq_gaussNormalised (χ : DirichletCharacter ℂ d.p) :
    d.charCoefficient χ = (Real.sqrt d.p : ℂ) / d.N * d.gaussNormalised χ * χ d.h := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
  have hs : (Real.sqrt d.p : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
  rw [Character.charCoefficient_eq_gaussSum, gaussNormalised]
  simp only [expP]
  rw [Character.sum_units_eq_gaussSum]
  field_simp [hs, d.N_ne_zero]

theorem full_zero_consequences (a b : Weight d.L) (he : d.energyFull a b = 0) :
    (∀ y, d.bilinear a b y = 0) ∧ d.P a b = 0 ∧
      d.centredDefect a b = 0 ∧ d.offDiagonal a b = 0 := by
  have ha := d.A0_eq_zero_of_energyFull_eq_zero a b he
  refine ⟨?_, ?_, d.centredDefect_eq_zero_of_energyFull_eq_zero a b he,
    d.offDiagonal_eq_zero_of_energyFull_eq_zero a b he⟩
  · intro y
    by_cases hy : y = 0
    · rw [hy, d.bilinear_zero, ha]
    · have hu := isUnit_iff_ne_zero.mpr hy
      simpa only [hu.unit_spec] using d.bilinear_unit_eq_zero_of_energyFull_eq_zero a b he hu.unit
  · have h := d.second_dual a b
    rw [he, ha, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] at h
    have hp := d.hp.pos
    have hn := d.N_pos
    have hl := d.hL
    exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)

/-- The minimum is taken after normalising all three physical energies. -/
def leastPairEnergy (u v w : Weight d.L) : ℝ :=
  min ((d.N : ℝ) / (d.L : ℝ) ^ 5 * d.energyAt v w)
    (min ((d.N : ℝ) / (d.L : ℝ) ^ 5 * d.energyAt u w)
      ((d.N : ℝ) / (d.L : ℝ) ^ 5 * d.energyAt u v))

theorem one_le_leastPairEnergy {u v w : Weight d.L} (hm : d.Q = ‖d.trilinearSum u v w‖) :
    1 ≤ d.leastPairEnergy u v w := by
  obtain ⟨h1, h2, h3⟩ := d.uncentred_obstruction_of_attained hm
  exact le_min h1 (le_min h2 h3)

theorem leastPairEnergy_not_tendsto_zero (s : ℕ → Data)
    (u v w : ∀ j, Weight (s j).L)
    (hm : ∀ j, (s j).Q = ‖(s j).trilinearSum (u j) (v j) (w j)‖) :
    ¬ Tendsto (fun j => (s j).leastPairEnergy (u j) (v j) (w j)) atTop (𝓝 0) := by
  intro h
  obtain ⟨j, hj⟩ := ((tendsto_order.mp h).2 1 zero_lt_one).exists
  exact (not_lt_of_ge ((s j).one_le_leastPairEnergy (hm j))) hj

/-- The step from the common central product (3.12) to the three moduli. -/
theorem central_moduli_tendsto_one (s : ℕ → Data)
    (u v w : ∀ j, Weight (s j).L) (χ : ∀ j, DirichletCharacter ℂ (s j).p)
    (h : Tendsto (fun j => ‖(s j).x (u j) (χ j) * (s j).x (v j) (χ j) *
        (s j).x (w j) (χ j)‖) atTop (𝓝 1)) :
    Tendsto (fun j => ‖(s j).x (u j) (χ j)‖) atTop (𝓝 1) ∧
    Tendsto (fun j => ‖(s j).x (v j) (χ j)‖) atTop (𝓝 1) ∧
    Tendsto (fun j => ‖(s j).x (w j) (χ j)‖) atTop (𝓝 1) := by
  have hl (j : ℕ) := central_moduli_lower (s j) (u j) (v j) (w j) (χ j) _ le_rfl
  have hu (a : ∀ j, Weight (s j).L) (j : ℕ) := stability_x_norm_le_one (s j) (a j) (χ j)
  refine ⟨?_, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
      (Eventually.of_forall fun j => (hl j).1) (Eventually.of_forall (hu u))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
      (Eventually.of_forall fun j => (hl j).2.1) (Eventually.of_forall (hu v))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
      (Eventually.of_forall fun j => (hl j).2.2) (Eventually.of_forall (hu w))

theorem deficit_bound_at_maximiser {u v w : Weight d.L} {C κ : ℝ} (hk : 0 < κ)
    (hm : d.Q = ‖d.trilinearSum u v w‖)
    (h : d.defect u v w ≤ C * (1 - ‖d.trilinearSum u v w‖ / d.Q) ^ κ) :
    d.defect u v w = 0 := by
  rw [d.trilinear_ratio_eq_one_of_attained hm, sub_self, Real.zero_rpow hk.ne', mul_zero] at h
  exact le_antisymm h (d.defect_nonneg u v w)

/-- A prime is available for every sufficiently large integral length. -/
theorem eventually_admissible {β : ℝ} (hβ : 1 < β) :
    ∀ᶠ L : ℕ in atTop, ∃ e : Data, e.L = L ∧ e.InRange β := by
  have hpow : Tendsto (fun L : ℕ => (L : ℝ) ^ (β - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hβ)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, hpow.eventually (eventually_ge_atTop 4)] with L hL h
  obtain ⟨p, hp, h2, h4⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * L) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨⟨L, p, 1, hL, hp, h2, one_ne_zero⟩, rfl, ?_⟩
  change (p : ℝ) ≤ (L : ℝ) ^ β
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  calc
    (p : ℝ) ≤ 4 * (L : ℝ) := by exact_mod_cast (show p ≤ 4 * L by omega)
    _ ≤ (L : ℝ) ^ (β - 1) * L := mul_le_mul_of_nonneg_right h hl.le
    _ = _ := by rw [← Real.rpow_add_one hl.ne', sub_add_cancel]

theorem admissible_sequence {β : ℝ} (hβ : 1 < β) :
    ∃ s : ℕ → Data, (∀ j, (s j).InRange β) ∧ Tendsto (fun j => (s j).L) atTop atTop := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp (eventually_admissible hβ)
  have h (j : ℕ) := hm (m + j) (by omega)
  choose s hL hr using h
  refine ⟨s, hr, tendsto_atTop.2 ?_⟩
  intro b
  filter_upwards [eventually_ge_atTop b] with j hj
  rw [hL]
  omega

/-- The sequence of weights is fixed before either real constant is quantified. -/
theorem scaled_sequence_obstruction (s : ℕ → Data)
    (hL : Tendsto (fun j => (s j).L) atTop atTop) :
    ∃ u v w : ∀ j, Weight (s j).L,
      Tendsto (fun j => ‖(s j).trilinearSum (u j) (v j) (w j)‖ / (s j).Q) atTop (𝓝 1) ∧
      ∀ C c : ℝ, 0 < c → ∀ᶠ j in atTop,
        C / ((s j).L : ℝ) ^ c < (s j).defect (u j) (v j) (w j) := by
  have h (j : ℕ) : ∃ u v w : Weight (s j).L, 1 ≤ Real.log ((s j).L : ℝ) →
      ‖(s j).trilinearSum u v w‖ / (s j).Q = (1 - 1 / Real.log ((s j).L : ℝ)) ^ 3 ∧
        1 / (Real.log ((s j).L : ℝ)) ^ 2 ≤ (s j).defect u v w := by
    by_cases hlog : 1 ≤ Real.log ((s j).L : ℝ)
    · obtain ⟨u,v,w,he⟩ := (s j).scaled_maximiser_log_example hlog
      exact ⟨u,v,w,fun _ => he⟩
    · obtain ⟨u,v,w,_⟩ := (s j).Q_attained
      exact ⟨u,v,w,fun hk => (hlog hk).elim⟩
  choose u v w hw using h
  have hr : Tendsto (fun j => ((s j).L : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hL
  have hl : ∀ᶠ j in atTop, 1 ≤ Real.log ((s j).L : ℝ) :=
    (Real.tendsto_log_atTop.comp hr).eventually (eventually_ge_atTop 1)
  refine ⟨u,v,w, (tendsto_log_scaled_ratio_along s hL).congr' ?_, ?_⟩
  · filter_upwards [hl] with j hj
    exact (hw j hj).1.symm
  · intro C c hc
    filter_upwards [hl, hr.eventually (eventually_power_lt_inv_log_sq C c hc)] with j hj he
    exact he.trans_le (hw j hj).2

theorem eventually_critical_frozen (c₁ c₂ : ℝ) :
    ∃ L₀ : ℕ, ∀ e : Data, L₀ ≤ e.L → e.CriticalRange c₁ c₂ → e.FrozenRange := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) ^ (1/6 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/6)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨m, hm⟩ := eventually_atTop.mp (h.eventually (eventually_ge_atTop c₂))
  refine ⟨m, ?_⟩
  intro e he hc
  have hL : (0 : ℝ) < e.L := by exact_mod_cast e.hL
  refine hc.2.trans ((mul_le_mul_of_nonneg_right (hm e.L he) (by positivity)).trans_eq ?_)
  rw [← Real.rpow_add hL]
  norm_num

theorem critical_window_of_cgl (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (H : CGLAsymptoticStatement) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ e : Data, L₀ ≤ e.L → e.CriticalRange c₁ c₂ →
      (Real.sqrt c₂)⁻¹ * (e.L : ℝ) ^ (5/6 : ℝ) ≤ e.M ∧
      e.M ≤ C * (e.L : ℝ) ^ (8/9 + ε) := by
  obtain ⟨m, hm⟩ := eventually_critical_frozen c₁ c₂
  obtain ⟨C, hC, hu⟩ := criticalUpperBound_of_cgl c₁ c₂ hc₁ hc₂ H.toAll ε hε
  exact ⟨C, hC, m, fun e he hc =>
    ⟨e.critical_lower_bound hc₂ hc, hu e (hm e he hc) hc⟩⟩

theorem critical_exponent_gap : (8/9 : ℝ) - 5/6 = 1/18 := by norm_num

/-- Zero is excluded from (4.1). These are the two sides at zero for a=b=1. -/
theorem completed_dual_zero_example :
    ∃ a : Weight d.L, (∀ i, (a i : ℂ) = 1) ∧
      d.dualB a a 0 = 0 ∧
      ((d.N : ℂ) * d.bilinear a a (d.h * 0) + d.A0 a a) /
        ((Real.sqrt d.p : ℂ) * (d.L : ℂ)^2) = (Real.sqrt d.p : ℂ) := by
  let a : Weight d.L := fun _ => ⟨1, by simp [Metric.mem_closedBall]⟩
  have ha (i : Fin d.L) : (a i : ℂ) = 1 := rfl
  refine ⟨a, ha, ?_, ?_⟩
  · unfold dualB
    apply Finset.sum_eq_zero
    intro χ _
    rw [MulChar.map_nonunit _ (not_isUnit_zero), mul_zero]
  · have hA : d.A0 a a = (d.L : ℂ)^2 := by
      simp [A0, D_one, ha, pow_two]
    have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
    have hs : (Real.sqrt d.p : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
    have hs2 : (Real.sqrt d.p : ℂ)^2 = d.p := by exact_mod_cast Real.sq_sqrt hp.le
    have hN : (d.N : ℂ) + 1 = d.p := by
      exact_mod_cast (show d.N + 1 = d.p by unfold N; have := d.hp.pos; omega)
    rw [mul_zero, d.bilinear_zero, hA, div_eq_iff (mul_ne_zero hs (pow_ne_zero 2 d.L_ne_zero))]
    linear_combination (d.L : ℂ)^2 * hN - (d.L : ℂ)^2 * hs2

/-- Simultaneous small and full moment bounds with the exact losses of §3.1. -/
theorem moment_powers_of_cgl {β : ℝ} (hβ : β < 9/7) (H : CGLAsymptoticStatement) :
    let γ := min (9/7 - β) (1/70)
    ∃ S F : ℝ, 0 ≤ S ∧ 0 ≤ F ∧ ∀ e : Data, e.InRange β → ∀ a : Weight e.L,
      (∑ χ ∈ e.smallSet a, ‖e.x a χ.1‖ ^ 3) ≤ S * (e.L : ℝ) ^ (-5*γ/6) ∧
      (∑ χ : {χ : DirichletCharacter ℂ e.p // χ ≠ 1}, ‖e.x a χ.1‖ ^ 3) ≤
        F * (e.L : ℝ) ^ (γ/6) := by
  intro γ
  have hγ : 0 < γ := lt_min (sub_pos.mpr hβ) (by norm_num)
  have hη : γ ≤ eta := (min_le_right _ _).trans (by norm_num [eta])
  have heps : 0 < γ/6 := by positivity
  obtain ⟨s, hs, hsmall⟩ := uniformSmallThirdMoment_of_cgl H.toAll _ heps
  obtain ⟨f, hf, hfull⟩ := uniformFullThirdMoment_of_cgl H.toAll _ heps
  refine ⟨4*s, 4*f, by positivity, by positivity, ?_⟩
  intro e he a
  have ht := frozenRange_of_inRange_of_beta_le e he (by linarith)
  have hL : (1 : ℝ) ≤ e.L := by exact_mod_cast e.hL
  have hL' : (0 : ℝ) < e.L := zero_lt_one.trans_le hL
  have hE : e.E ≤ 3 * (e.L : ℝ) ^ (-γ) := E_le_three_rpow_neg e he hβ
  have h1 : (e.L : ℝ)^(-eta) ≤ (e.L : ℝ)^(-γ) :=
    Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg hη)
  have h2 : (e.L : ℝ)^(-γ) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL (neg_nonpos.mpr hγ.le)
  constructor
  · refine (hsmall e ht a).trans ?_
    calc
      _ ≤ s * (e.L : ℝ)^(γ/6) * (4 * (e.L : ℝ)^(-γ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * s * ((e.L : ℝ)^(γ/6) * (e.L : ℝ)^(-γ)) := by ring
      _ = _ := by rw [← Real.rpow_add hL', show γ/6 + -γ = -5*γ/6 by ring]
  · refine (hfull e ht a).trans ?_
    calc
      _ ≤ f * (e.L : ℝ)^(γ/6) * 4 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring

/-- The quantitative loss allocation used in the text after (3.3). -/
theorem discarded_power_of_cgl {β : ℝ} (hβ : β < 9/7) (H : CGLAsymptoticStatement) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e : Data, e.InRange β → ∀ u v w : Weight e.L,
      (∑ χ ∈ smallUnion e u v w, ‖e.x u χ.1 * e.x v χ.1 * e.x w χ.1‖) ≤
        K * (e.L : ℝ) ^ (-(min (9/7 - β) (1/70)) / 6 : ℝ) := by
  let γ := min (9/7 - β) (1/70)
  have hγ : 0 < γ := lt_min (sub_pos.mpr hβ) (by norm_num)
  have hη : γ ≤ 1/20 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨s, f, hs, hf, hb⟩ := smallUnion_product_le_discardedMajorant
    (uniformTruncatedThirdMoment_of_cgl H.toAll) (show 0 < γ / 6 by positivity)
  refine ⟨3 * ((4*s) ^ (1/3 : ℝ) * (4*f) ^ (1/3 : ℝ) * (4*f) ^ (1/3 : ℝ)),
    by positivity, ?_⟩
  intro e he u v w
  have hfrozen := frozenRange_of_inRange_of_beta_le e he (by linarith)
  refine (hb e hfrozen u v w).trans ?_
  have hb' := discardedMajorant_le_power (d := e) (ε := γ/6) hs hf hγ.le hη
    le_rfl (E_le_three_rpow_neg e he hβ)
  rw [show γ/6 - γ/3 = -γ/6 by ring, ← mul_assoc] at hb'
  exact hb'

theorem gram_exponent_calculation : (11/100 : ℝ) + 9/14 - 1 = -173/700 := by norm_num

/-- Theorem 1.1, including both equivalent normalisations and both forms of stability. -/
theorem paper_main {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 9/7)
    (H : CGLAsymptoticStatement) :
    UniformMagnitudeStatement β ∧ UniformMStatement β ∧
      SequenceStabilityStatement β ∧ UniformStabilityStatement β :=
  ⟨sharp_magnitude_of_cgl hβ₁ hβ₂ H.toAll,
    sharp_magnitude_M_of_cgl hβ₁ hβ₂ H.toAll,
    common_character_stability_of_cgl hβ₁ hβ₂ H.toAll,
    common_character_stability_uniform_of_cgl hβ₁ hβ₂ H.toAll⟩

end
end Data
end SATG
