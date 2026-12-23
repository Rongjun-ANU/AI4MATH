import SATG.L2CGL

open Filter Topology

namespace SATG
noncomputable section
set_option autoImplicit false

lemma exists_nat_neg_rpow_le {c : ℝ} (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → (L : ℝ) ^ (-c) ≤ δ := by
  have ht : Tendsto (fun L : ℕ => (L : ℝ) ^ (-c)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht δ hδ
  refine ⟨N, fun L hL => ?_⟩
  have h := hN L hL
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h
  exact h.le

namespace Data

/-- Uniform vanishing of `E` on the fixed subcritical range. -/
def UniformErrorVanishingStatement (ε : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ d : Data,
    SubcriticalRange d ε → N ≤ d.L → d.E ≤ δ

lemma E_nonneg (d : Data) : 0 ≤ d.E := by
  dsimp [E]
  positivity

theorem uniformErrorVanishing {ε : ℝ} (hε : 0 < ε) :
    UniformErrorVanishingStatement ε := by
  intro δ hδ
  have hc₁ : 0 < 1 / 28 + 3 * ε / 4 := by positivity
  have hc₂ : 0 < 7 * ε / 6 := by positivity
  have hc₃ : 0 < 1 / 70 + ε := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_neg_rpow_le hc₁ (show 0 < δ / 3 by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_neg_rpow_le hc₂ (show 0 < δ / 3 by positivity)
  obtain ⟨N₃, hN₃⟩ := exists_nat_neg_rpow_le hc₃ (show 0 < δ / 3 by positivity)
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro d hd hN
  have h₁ : (d.L : ℝ) ^ (-1 / 28 - 3 * ε / 4) ≤ δ / 3 := by
    have h := hN₁ d.L (le_trans (le_max_left _ _) hN)
    convert h using 1
    congr 1
    ring
  have h₂ : (d.L : ℝ) ^ (-7 * ε / 6) ≤ δ / 3 := by
    have h := hN₂ d.L ((le_max_left N₂ N₃).trans (le_max_right N₁ _) |>.trans hN)
    convert h using 1
    congr 1
    ring
  have h₃ : (d.L : ℝ) ^ (-1 / 70 - ε) ≤ δ / 3 := by
    have h := hN₃ d.L ((le_max_right N₂ N₃).trans (le_max_right N₁ _) |>.trans hN)
    convert h using 1
    congr 1
    ring
  exact (E_le_slack d hε.le hd).trans (by linarith)

end Data

lemma cubeRoot_nat_cube {K : ℝ} (hK : 0 ≤ K) :
    (K ^ 3) ^ (1 / 3 : ℝ) = K := by
  rw [← Real.rpow_natCast K 3, ← Real.rpow_mul hK]
  norm_num

lemma cubeRoot_C_rpow_product {C L a b c ρ : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (C * L ^ ρ * a) ^ (1 / 3 : ℝ) *
        (C * L ^ ρ * b) ^ (1 / 3 : ℝ) *
          (C * L ^ ρ * c) ^ (1 / 3 : ℝ) =
      C * L ^ ρ * (a * b * c) ^ (1 / 3 : ℝ) := by
  have hCL : 0 ≤ C * L ^ ρ := mul_nonneg hC (Real.rpow_nonneg hL _)
  calc
    _ = ((C * L ^ ρ * a) * (C * L ^ ρ * b) * (C * L ^ ρ * c)) ^ (1 / 3 : ℝ) := by
      symm
      rw [Real.mul_rpow (mul_nonneg (mul_nonneg hCL ha) (mul_nonneg hCL hb))
        (mul_nonneg hCL hc),
        Real.mul_rpow (mul_nonneg hCL ha) (mul_nonneg hCL hb)]
    _ = (((C * L ^ ρ) ^ 3) * (a * b * c)) ^ (1 / 3 : ℝ) := by congr 1; ring
    _ = ((C * L ^ ρ) ^ 3) ^ (1 / 3 : ℝ) * (a * b * c) ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (pow_nonneg hCL _) (mul_nonneg (mul_nonneg ha hb) hc)]
    _ = _ := by rw [cubeRoot_nat_cube hCL]

lemma cubeRoot_eight_neg {L η : ℝ} (hL : 0 < L) :
    (8 * L ^ (-η)) ^ (1 / 3 : ℝ) = 2 * L ^ (-η / 3) := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
  rw [h8, Real.mul_rpow (by positivity) (Real.rpow_nonneg hL.le _),
    cubeRoot_nat_cube (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul hL.le]
  congr 2
  ring

lemma cubeRoot_sixtyFour_neg {L γ : ℝ} (hL : 0 < L) :
    (64 * L ^ (-γ)) ^ (1 / 3 : ℝ) = 4 * L ^ (-γ / 3) := by
  have h64 : (64 : ℝ) = (4 : ℝ) ^ 3 := by norm_num
  rw [h64, Real.mul_rpow (by positivity) (Real.rpow_nonneg hL.le _),
    cubeRoot_nat_cube (by norm_num : (0 : ℝ) ≤ 4), ← Real.rpow_mul hL.le]
  congr 2
  ring

lemma cubeRoot_triple_bound {Sf Sg Sh small full C L ρ γ : ℝ}
    (hSf : 0 ≤ Sf) (hSg : 0 ≤ Sg) (hSh : 0 ≤ Sh)
    (hsf : Sf ≤ C * L ^ ρ * small) (hsg : Sg ≤ C * L ^ ρ * full)
    (hsh : Sh ≤ C * L ^ ρ * full) (hC : 0 ≤ C) (hL : 0 < L)
    (hsmall : 0 ≤ small) (hfull : 0 ≤ full)
    (hsmallUp : small ≤ 4 * L ^ (-γ)) (hfullUp : full ≤ 4) :
    Sf ^ (1 / 3 : ℝ) * Sg ^ (1 / 3 : ℝ) * Sh ^ (1 / 3 : ℝ) ≤
      4 * C * L ^ (ρ - γ / 3) := by
  have hCL : 0 ≤ C * L ^ ρ := mul_nonneg hC (Real.rpow_nonneg hL.le _)
  have hb₁ := Real.rpow_le_rpow hSf hsf (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hb₂ := Real.rpow_le_rpow hSg hsg (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hb₃ := Real.rpow_le_rpow hSh hsh (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hK₁ : 0 ≤ C * L ^ ρ * small := mul_nonneg hCL hsmall
  have hK₂ : 0 ≤ C * L ^ ρ * full := mul_nonneg hCL hfull
  have h₁₂ := mul_le_mul hb₁ hb₂ (Real.rpow_nonneg hSg _) (Real.rpow_nonneg hK₁ _)
  have h₁₂₃ := mul_le_mul h₁₂ hb₃ (Real.rpow_nonneg hSh _)
    (mul_nonneg (Real.rpow_nonneg hK₁ _) (Real.rpow_nonneg hK₂ _))
  have hprod : small * full * full ≤ 64 * L ^ (-γ) := by
    have h₁ := mul_le_mul hsmallUp hfullUp hfull (by positivity)
    have h₂ := mul_le_mul h₁ hfullUp hfull (by positivity)
    nlinarith
  have hprod0 : 0 ≤ small * full * full := mul_nonneg (mul_nonneg hsmall hfull) hfull
  calc
    _ ≤ (C * L ^ ρ * small) ^ (1 / 3 : ℝ) *
        (C * L ^ ρ * full) ^ (1 / 3 : ℝ) *
          (C * L ^ ρ * full) ^ (1 / 3 : ℝ) := h₁₂₃
    _ = C * L ^ ρ * (small * full * full) ^ (1 / 3 : ℝ) :=
      cubeRoot_C_rpow_product hC hL.le hsmall hfull hfull
    _ ≤ C * L ^ ρ * (64 * L ^ (-γ)) ^ (1 / 3 : ℝ) := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hprod0 hprod (by norm_num : (0 : ℝ) ≤ 1 / 3)) hCL
    _ = C * L ^ ρ * (4 * L ^ (-γ / 3)) := by rw [cubeRoot_sixtyFour_neg hL]
    _ = 4 * C * (L ^ ρ * L ^ (-γ / 3)) := by ring
    _ = 4 * C * L ^ (ρ + -γ / 3) := by rw [← Real.rpow_add hL]
    _ = _ := by congr 1; ring

namespace Data

lemma frozenRange_of_subcritical (d : Data) {ε : ℝ} (hε : 0 ≤ ε)
    (hL : 1 ≤ (d.L : ℝ)) (hd : SubcriticalRange d ε) : FrozenRange d := by
  exact hd.trans (Real.rpow_le_rpow_of_exponent_le hL (by linarith))

lemma small_leg_holder_bound (d : Data) (a b c : Weight d.L) {C ρ γ : ℝ}
    (hC : 0 ≤ C) (hL1 : 1 ≤ (d.L : ℝ)) (hγ : 0 ≤ γ)
    (HT : ∀ a : Weight d.L, ∀ Y : ℝ, 1 ≤ Y → Y ≤ (d.L : ℝ) →
      (∑ χ ∈ d.truncatedSet a Y, ‖d.D a χ.1‖ ^ 3) ≤
        C * (d.L : ℝ) ^ ρ * ((d.L : ℝ) ^ 2 * Y +
          Real.sqrt (d.A * ((d.p : ℝ) * d.L))))
    (hE : d.E ≤ 3 * (d.L : ℝ) ^ (-γ))
    (hEta : (d.L : ℝ) ^ (-eta) ≤ (d.L : ℝ) ^ (-γ)) :
    (∑ χ ∈ d.smallSet a, ‖d.x a χ.1‖ ^ 3) ^ (1 / 3 : ℝ) *
        (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.x b χ.1‖ ^ 3) ^ (1 / 3 : ℝ) *
          (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.x c χ.1‖ ^ 3) ^ (1 / 3 : ℝ) ≤
      4 * C * (d.L : ℝ) ^ (ρ - γ / 3) := by
  have hSf := smallSet_thirdMoment_fixed d a (HT a)
  have hSg := full_thirdMoment_fixed d b (HT b)
  have hSh := full_thirdMoment_fixed d c (HT c)
  have hL : 0 < (d.L : ℝ) := by linarith
  have hpow : (d.L : ℝ) ^ (-γ) ≤ 1 := by
    have h := Real.rpow_le_rpow_of_exponent_le hL1 (show -γ ≤ (0 : ℝ) by linarith)
    simpa using h
  have hsmall : (d.L : ℝ) ^ (-eta) + d.E ≤ 4 * (d.L : ℝ) ^ (-γ) := by linarith
  have hfull : 1 + d.E ≤ 4 := by linarith
  exact cubeRoot_triple_bound
    (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity) hSf hSg hSh hC hL
    (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (E_nonneg d))
    (by linarith [E_nonneg d]) hsmall hfull

lemma smallUnion_product_le_fixed (d : Data) (u v w : Weight d.L) {C ρ γ : ℝ}
    (hC : 0 ≤ C) (hL1 : 1 ≤ (d.L : ℝ)) (hγ : 0 ≤ γ)
    (HT : ∀ a : Weight d.L, ∀ Y : ℝ, 1 ≤ Y → Y ≤ (d.L : ℝ) →
      (∑ χ ∈ d.truncatedSet a Y, ‖d.D a χ.1‖ ^ 3) ≤
        C * (d.L : ℝ) ^ ρ * ((d.L : ℝ) ^ 2 * Y +
          Real.sqrt (d.A * ((d.p : ℝ) * d.L))))
    (hE : d.E ≤ 3 * (d.L : ℝ) ^ (-γ))
    (hEta : (d.L : ℝ) ^ (-eta) ≤ (d.L : ℝ) ^ (-γ)) :
    (∑ χ ∈ d.smallUnion u v w, ‖d.x u χ.1‖ * ‖d.x v χ.1‖ * ‖d.x w χ.1‖) ≤
      12 * C * (d.L : ℝ) ^ (ρ - γ / 3) := by
  have h := smallUnion_product_le d u v w
  have hu := small_leg_holder_bound d u v w hC hL1 hγ HT hE hEta
  have hv := small_leg_holder_bound d v u w hC hL1 hγ HT hE hEta
  have hw := small_leg_holder_bound d w u v hC hL1 hγ HT hE hEta
  exact h.trans (by nlinarith)

/-- Uniform vanishing of the discarded small-union contribution. -/
def UniformSmallUnionVanishingStatement (α : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ d : Data,
    SubcriticalRange d α → N ≤ d.L → ∀ u v w : Weight d.L,
      (∑ χ ∈ d.smallUnion u v w, ‖d.x u χ.1‖ * ‖d.x v χ.1‖ * ‖d.x w χ.1‖) ≤ δ

theorem uniformSmallUnionVanishing_of_thirdMoment {α : ℝ} (hα : 0 < α)
    (H : UniformTruncatedThirdMomentStatement) : UniformSmallUnionVanishingStatement α := by
  let γ := min (1 / 70 : ℝ) (7 * α / 6) / 2
  let ρ := γ / 6
  have hγ1 : γ ≤ 1 / 70 := by dsimp [γ]; have h := min_le_left (1 / 70 : ℝ) (7 * α / 6); linarith
  have hγ2 : γ ≤ 7 * α / 6 := by dsimp [γ]; have h := min_le_right (1 / 70 : ℝ) (7 * α / 6); linarith
  have hγ : 0 < γ := by
    have hmin : 0 < min (1 / 70 : ℝ) (7 * α / 6) := lt_min (by norm_num) (by positivity)
    dsimp [γ]
    positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨C, hC, HC⟩ := H ρ hρ
  intro δ hδ
  let K := 12 * C + 1
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨N, hN⟩ := exists_nat_neg_rpow_le (c := γ / 6) hρ (show 0 < δ / K by positivity)
  refine ⟨max 1 N, ?_⟩
  intro d hd hNlen u v w
  have hN0 : N ≤ d.L := le_trans (le_max_right _ _) hNlen
  have hL1 : 1 ≤ (d.L : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hNlen
  have hγeta : γ ≤ eta := by
    have h := hγ1
    dsimp [eta]
    norm_num at h ⊢
    linarith
  have hγ28 : γ ≤ 1 / 28 := by linarith
  have h₁ : (d.L : ℝ) ^ (-1 / 28 - 3 * α / 4) ≤ (d.L : ℝ) ^ (-γ) := by
    apply Real.rpow_le_rpow_of_exponent_le hL1
    linarith
  have h₂ : (d.L : ℝ) ^ (-7 * α / 6) ≤ (d.L : ℝ) ^ (-γ) := by
    apply Real.rpow_le_rpow_of_exponent_le hL1
    linarith
  have h₃ : (d.L : ℝ) ^ (-1 / 70 - α) ≤ (d.L : ℝ) ^ (-γ) := by
    apply Real.rpow_le_rpow_of_exponent_le hL1
    linarith
  have hE : d.E ≤ 3 * (d.L : ℝ) ^ (-γ) :=
    (E_le_slack d hα.le hd).trans (by linarith)
  have hEta : (d.L : ℝ) ^ (-eta) ≤ (d.L : ℝ) ^ (-γ) := by
    apply Real.rpow_le_rpow_of_exponent_le hL1
    linarith
  have hmain := smallUnion_product_le_fixed d u v w hC hL1 hγ.le
    (HC d (frozenRange_of_subcritical d hα.le hL1 hd)) hE hEta
  have hexp : ρ - γ / 3 = -(γ / 6) := by dsimp [ρ]; ring
  rw [hexp] at hmain
  have hpow := hN d.L hN0
  calc
    _ ≤ 12 * C * (d.L : ℝ) ^ (-(γ / 6)) := hmain
    _ ≤ K * (d.L : ℝ) ^ (-(γ / 6)) := by
      apply mul_le_mul_of_nonneg_right
      · dsimp [K]
        linarith
      · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ ≤ K * (δ / K) := mul_le_mul_of_nonneg_left hpow hK.le
    _ = δ := by field_simp

/-- Uniform (3.9), with the small-union error bounded by an arbitrary positive `δ`. -/
def UniformTUpperStatement (α : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ d : Data,
    SubcriticalRange d α → N ≤ d.L → ∀ u v w : Weight d.L,
      ‖d.trilinearSum u v w‖ / d.Q0 ≤
        1 / Real.sqrt d.N + Real.sqrt ((d.p : ℝ) / d.N) *
          (δ + ∑ χ ∈ d.simultaneousLargeSet u v w,
            ‖d.x u χ.1‖ * ‖d.x v χ.1‖ * ‖d.x w χ.1‖)

theorem uniformTUpper_of_thirdMoment {α : ℝ} (hα : 0 < α)
    (H : UniformTruncatedThirdMomentStatement) : UniformTUpperStatement α := by
  intro δ hδ
  obtain ⟨N, hN⟩ := uniformSmallUnionVanishing_of_thirdMoment hα H δ hδ
  refine ⟨N, ?_⟩
  intro d hd hNlen u v w
  have hbase := trilinear_norm_div_Q0_le_smallUnion_add_largeSet d u v w
  have hsmall := hN d hd hNlen u v w
  have hsqrt : 0 ≤ Real.sqrt ((d.p : ℝ) / d.N) := Real.sqrt_nonneg _
  exact hbase.trans (by gcongr)

/-- Direct CGL entry point for the discarded small-union estimate. -/
theorem uniformSmallUnionVanishing_of_cgl {α : ℝ} (hα : 0 < α)
    (H : CGLAllCasesStatement) : UniformSmallUnionVanishingStatement α :=
  uniformSmallUnionVanishing_of_thirdMoment hα (uniformTruncatedThirdMoment_of_cgl H)

/-- Direct CGL entry point for the uniform (3.9) upper estimate. -/
theorem uniformTUpper_of_cgl {α : ℝ} (hα : 0 < α)
    (H : CGLAllCasesStatement) : UniformTUpperStatement α :=
  uniformTUpper_of_thirdMoment hα (uniformTruncatedThirdMoment_of_cgl H)

end Data
end
end SATG
