import SATG.L1Character

open scoped BigOperators ComplexConjugate
open Complex

namespace SATG
noncomputable section
set_option autoImplicit false

namespace Finset

lemma sum_union_le_of_nonneg {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ s ∪ t, f i) ≤ (∑ i ∈ s, f i) + ∑ i ∈ t, f i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      by_cases hmem : a ∈ s
      · have hunion : s ∪ insert a t = s ∪ t := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert]
          aesop
        rw [hunion, Finset.sum_insert ha]
        exact ih.trans (by linarith [hf a])
      · have hnot : a ∉ s ∪ t := by simp [hmem, ha]
        rw [Finset.union_insert, Finset.sum_insert hnot, Finset.sum_insert ha]
        linarith

lemma sum_biUnion_le_of_nonneg {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset κ) (t : κ → Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ s.biUnion t, f i) ≤ ∑ j ∈ s, ∑ i ∈ t j, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (sum_union_le_of_nonneg _ _ f hf).trans (by gcongr)

end Finset

lemma sum_sq_three_half_le {ι : Type*} (s : Finset ι) (g h : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hh : ∀ i ∈ s, 0 ≤ h i) :
    (∑ i ∈ s, (g i * h i) ^ (3 / 2 : ℝ)) ≤
      (∑ i ∈ s, g i ^ 3) ^ (1 / 2 : ℝ) * (∑ i ∈ s, h i ^ 3) ^ (1 / 2 : ℝ) := by
  have h₂ := Real.inner_le_Lp_mul_Lq_of_nonneg s (f := fun i => g i ^ (3 / 2 : ℝ))
    (g := fun i => h i ^ (3 / 2 : ℝ)) Real.HolderConjugate.two_two
    (fun i hi => Real.rpow_nonneg (hg i hi) _) (fun i hi => Real.rpow_nonneg (hh i hi) _)
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x ^ (3 / 2 : ℝ)) ^ (2 : ℝ) = x ^ 3 := by
    rw [← Real.rpow_mul hx]
    norm_num [Real.rpow_natCast]
  calc
    (∑ i ∈ s, (g i * h i) ^ (3 / 2 : ℝ)) =
        ∑ i ∈ s, g i ^ (3 / 2 : ℝ) * h i ^ (3 / 2 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Real.mul_rpow (hg i hi) (hh i hi)]
    _ ≤ (∑ i ∈ s, (g i ^ (3 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∑ i ∈ s, (h i ^ (3 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := h₂
    _ = (∑ i ∈ s, g i ^ 3) ^ (1 / 2 : ℝ) *
        (∑ i ∈ s, h i ^ 3) ^ (1 / 2 : ℝ) := by
      congr 2 <;> apply Finset.sum_congr rfl <;> intro i hi
      · exact hpow (g i) (hg i hi)
      · exact hpow (h i) (hh i hi)

lemma sum_f_gh_le {ι : Type*} (s : Finset ι) (f g h : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) (hh : ∀ i ∈ s, 0 ≤ h i) :
    (∑ i ∈ s, f i * g i * h i) ≤
      (∑ i ∈ s, f i ^ 3) ^ (1 / 3 : ℝ) *
        (∑ i ∈ s, (g i * h i) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  have hpq : (3 : ℝ).HolderConjugate (3 / 2 : ℝ) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h₁ := Real.inner_le_Lp_mul_Lq_of_nonneg s hpq hf
    (fun i hi => mul_nonneg (hg i hi) (hh i hi))
  calc
    (∑ i ∈ s, f i * g i * h i) = ∑ i ∈ s, f i * (g i * h i) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ _ := by
      convert h₁ using 1 <;> norm_num

lemma sum_three_mul_le {ι : Type*} (s : Finset ι) (f g h : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) (hh : ∀ i ∈ s, 0 ≤ h i) :
    (∑ i ∈ s, f i * g i * h i) ≤
      (∑ i ∈ s, f i ^ 3) ^ (1 / 3 : ℝ) *
        (∑ i ∈ s, g i ^ 3) ^ (1 / 3 : ℝ) *
          (∑ i ∈ s, h i ^ 3) ^ (1 / 3 : ℝ) := by
  have h₁ := sum_f_gh_le s f g h hf hg hh
  have h₂' := sum_sq_three_half_le s g h hg hh
  have hA : 0 ≤ ∑ i ∈ s, f i ^ 3 := Finset.sum_nonneg fun i hi => pow_nonneg (hf i hi) _
  have hB : 0 ≤ ∑ i ∈ s, g i ^ 3 := Finset.sum_nonneg fun i hi => pow_nonneg (hg i hi) _
  have hC : 0 ≤ ∑ i ∈ s, h i ^ 3 := Finset.sum_nonneg fun i hi => pow_nonneg (hh i hi) _
  have hX : 0 ≤ ∑ i ∈ s, (g i * h i) ^ (3 / 2 : ℝ) :=
    Finset.sum_nonneg fun i hi => Real.rpow_nonneg (mul_nonneg (hg i hi) (hh i hi)) _
  have h₂pow := Real.rpow_le_rpow hX h₂' (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hpowB : (((∑ i ∈ s, g i ^ 3) ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ)) =
      (∑ i ∈ s, g i ^ 3) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_mul hB]
    norm_num
  have hpowC : (((∑ i ∈ s, h i ^ 3) ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ)) =
      (∑ i ∈ s, h i ^ 3) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_mul hC]
    norm_num
  calc
    _ ≤ (∑ i ∈ s, f i ^ 3) ^ (1 / 3 : ℝ) *
        (∑ i ∈ s, (g i * h i) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := h₁
    _ ≤ (∑ i ∈ s, f i ^ 3) ^ (1 / 3 : ℝ) *
        ((∑ i ∈ s, g i ^ 3) ^ (1 / 2 : ℝ) *
          (∑ i ∈ s, h i ^ 3) ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left h₂pow (Real.rpow_nonneg hA _)
    _ = _ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hB _) (Real.rpow_nonneg hC _), hpowB, hpowC]
      ring

/-- The Dirichlet polynomial in CGL Theorem 1.1, on `ℓ < n ≤ 2ℓ`. -/
def cglPolynomial (ℓ q : ℕ) (a : ℕ → ℂ) (t : ℝ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Ioc ℓ (2 * ℓ),
    a n * χ (n : ZMod q) * (n : ℂ) ^ ((t : ℂ) * Complex.I)

/-- The all-cases estimate of arXiv:2507.08296v2, Theorem 1.1.
The `o(1)` loss is encoded by the displayed uniform `∀ ε, ∃ C` quantifiers.
This is a proposition used as an explicit theorem parameter, not an axiom. -/
def CGLAllCasesStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q ℓ : ℕ) (T V : ℝ) (a : ℕ → ℂ)
      (W : Finset (ℝ × DirichletCharacter ℂ q)),
      0 < q → 0 < ℓ → 1 ≤ T → 0 < V →
      (∀ n ∈ Finset.Ioc ℓ (2 * ℓ), ‖a n‖ ≤ 1) →
      (∀ z ∈ W, z.2.IsPrimitive) →
      (∀ z ∈ W, |z.1| ≤ T) →
      (∀ z₁ ∈ W, ∀ z₂ ∈ W, z₁ ≠ z₂ →
        z₁.2 ≠ z₂.2 ∨ 1 ≤ |z₁.1 - z₂.1|) →
      (∀ z ∈ W, V ≤ ‖cglPolynomial ℓ q a z.1 z.2‖) →
      ((q : ℝ) * T) ^ (2 / 3 : ℝ) ≤ (ℓ : ℝ) →
      (W.card : ℝ) ≤ C * ((q : ℝ) * T) ^ ε *
        ((ℓ : ℝ) ^ 2 * V ^ (-2 : ℝ) +
          ((q : ℝ) * T) ^ (1 / 2 : ℝ) * (ℓ : ℝ) ^ 3 * V ^ (-4 : ℝ) +
          (q : ℝ) ^ (4 / 3 : ℝ) * T * (ℓ : ℝ) ^ 2 * V ^ (-4 : ℝ) +
          (q : ℝ) * T * (ℓ : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ))

namespace Data

/-- The auxiliary polynomial `A` in (2.1), with real exponents. -/
def A (d : Data) : ℝ :=
  (d.p : ℝ) ^ (1 / 2 : ℝ) * (d.L : ℝ) ^ 3 +
    (d.p : ℝ) ^ (4 / 3 : ℝ) * (d.L : ℝ) ^ 2 +
    (d.p : ℝ) * (d.L : ℝ) ^ (12 / 5 : ℝ)

/-- The additional frozen-range hypothesis used for the CGL application. -/
def FrozenRange (d : Data) : Prop :=
  (d.p : ℝ) ≤ (d.L : ℝ) ^ (3 / 2 : ℝ)

/-- Nonprincipal characters with `|D_a(χ)| ≥ V`. -/
def largeValueSet (d : Data) (a : Weight d.L) (V : ℝ) :
    Finset {χ : DirichletCharacter ℂ d.p // χ ≠ 1} :=
  Finset.univ.filter fun χ => V ≤ ‖d.D a χ.1‖

/-- The uniform specialised large-values estimate (2.2). -/
def UniformLargeValuesStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ d : Data, FrozenRange d → ∀ a : Weight d.L, ∀ V : ℝ, 0 < V →
      ((d.largeValueSet a V).card : ℝ) ≤ C * (d.L : ℝ) ^ ε *
        ((d.L : ℝ) ^ 2 * V ^ (-2 : ℝ) + d.A * V ^ (-4 : ℝ))

/-- Extend an interval weight by zero to all natural numbers. -/
def extendWeight (d : Data) (a : Weight d.L) (n : ℕ) : ℂ :=
  if h : d.L < n ∧ n ≤ 2 * d.L then
    (a ⟨n - (d.L + 1), by omega⟩ : ℂ)
  else 0

lemma extendWeight_norm_le_one (d : Data) (a : Weight d.L) (n : ℕ) :
    ‖d.extendWeight a n‖ ≤ 1 := by
  rw [extendWeight]
  split_ifs with h
  · exact mem_closedBall_zero_iff.mp (a _).property
  · simp

lemma extendWeight_intervalIndex (d : Data) (a : Weight d.L) (i : Fin d.L) :
    d.extendWeight a (d.intervalIndex i) = (a i : ℂ) := by
  have hi := intervalIndex_bounds d i
  rw [extendWeight, dif_pos (show d.L < d.intervalIndex i ∧ d.intervalIndex i ≤ 2 * d.L by omega)]
  have hind : (⟨d.intervalIndex i - (d.L + 1), by omega⟩ : Fin d.L) = i := by
    apply Fin.ext
    dsimp [intervalIndex]
    omega
  rw [hind]

/-- At time zero, CGL's interval polynomial is exactly the shared transform `D`. -/
lemma cglPolynomial_zero_extendWeight (d : Data) (a : Weight d.L)
    (χ : DirichletCharacter ℂ d.p) :
    cglPolynomial d.L d.p (d.extendWeight a) 0 χ = d.D a χ := by
  classical
  simp only [cglPolynomial, Complex.ofReal_zero, zero_mul, Complex.cpow_zero, mul_one, D]
  apply Finset.sum_bij (fun n hn => ⟨n - (d.L + 1), by
    rw [Finset.mem_Ioc] at hn
    omega⟩)
  · intro n hn
    exact Finset.mem_univ _
  · intro n₁ hn₁ n₂ hn₂ heq
    rw [Finset.mem_Ioc] at hn₁ hn₂
    have := congrArg Fin.val heq
    dsimp at this
    omega
  · intro i hi
    refine ⟨d.intervalIndex i, ?_, ?_⟩
    · rw [Finset.mem_Ioc]
      exact intervalIndex_bounds d i
    · apply Fin.ext
      dsimp [intervalIndex]
      omega
  · intro n hn
    rw [Finset.mem_Ioc] at hn
    have heq : d.intervalIndex ⟨n - (d.L + 1), by omega⟩ = n := by
      dsimp [intervalIndex]
      omega
    rw [extendWeight, dif_pos hn]
    have heqres : (n : ZMod d.p) =
        d.intervalResidue ⟨n - (d.L + 1), by omega⟩ := by
      change (n : ZMod d.p) =
        (d.intervalIndex ⟨n - (d.L + 1), by omega⟩ : ZMod d.p)
      rw [heq]
    rw [heqres]

/-- Nonprincipal characters whose transform is truncated at `Y`. -/
def truncatedSet (d : Data) (a : Weight d.L) (Y : ℝ) :
    Finset {χ : DirichletCharacter ℂ d.p // χ ≠ 1} :=
  Finset.univ.filter fun χ => ‖d.D a χ.1‖ ≤ Y

/-- The part below the dyadic cutoff. -/
def lowSet (d : Data) (a : Weight d.L) (V₀ : ℝ) :
    Finset {χ : DirichletCharacter ℂ d.p // χ ≠ 1} :=
  Finset.univ.filter fun χ => ‖d.D a χ.1‖ < V₀

/-- One half-open dyadic band, also truncated at `Y`. -/
def dyadicBand (d : Data) (a : Weight d.L) (V₀ Y : ℝ) (j : ℕ) :
    Finset {χ : DirichletCharacter ℂ d.p // χ ≠ 1} :=
  Finset.univ.filter fun χ =>
    V₀ * (2 : ℝ) ^ j ≤ ‖d.D a χ.1‖ ∧
      ‖d.D a χ.1‖ < V₀ * (2 : ℝ) ^ (j + 1) ∧ ‖d.D a χ.1‖ ≤ Y

/-- The number of bands is controlled by the ceiling base-two logarithm. -/
def dyadicLevels (V₀ Y : ℝ) : ℕ := Nat.clog 2 ⌈Y / V₀⌉₊

/-- Uniform subpower-majorant form of the truncated third moment (2.7). -/
def UniformTruncatedThirdMomentStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ d : Data, FrozenRange d → ∀ a : Weight d.L, ∀ Y : ℝ,
      1 ≤ Y → Y ≤ (d.L : ℝ) →
      (∑ χ ∈ d.truncatedSet a Y, ‖d.D a χ.1‖ ^ 3) ≤
        C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 2 * Y +
          Real.sqrt (d.A * ((d.p : ℝ) * d.L)))

lemma truncated_subset_low_union_bands (d : Data) (a : Weight d.L)
    {V₀ Y : ℝ} (hV₀ : 0 < V₀) :
    d.truncatedSet a Y ⊆ d.lowSet a V₀ ∪
      (Finset.range (dyadicLevels V₀ Y + 1)).biUnion (d.dyadicBand a V₀ Y) := by
  classical
  intro χ hχ
  rw [truncatedSet, Finset.mem_filter] at hχ
  have hY := hχ.2
  by_cases hlow : ‖d.D a χ.1‖ < V₀
  · apply Finset.mem_union_left
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hlow⟩
  · apply Finset.mem_union_right
    have hratio : 1 ≤ ‖d.D a χ.1‖ / V₀ := by
      rw [le_div_iff₀ hV₀]
      simpa using le_of_not_gt hlow
    obtain ⟨j, hjlow, hjhigh⟩ := exists_nat_pow_near hratio (by norm_num : (1 : ℝ) < 2)
    have hchain : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ dyadicLevels V₀ Y := by
      calc
        (2 : ℝ) ^ j ≤ ‖d.D a χ.1‖ / V₀ := hjlow
        _ ≤ Y / V₀ := (div_le_div_iff_of_pos_right hV₀).2 hY
        _ ≤ (⌈Y / V₀⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (2 : ℝ) ^ dyadicLevels V₀ Y := by
          exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) ⌈Y / V₀⌉₊
    have hj : j ≤ dyadicLevels V₀ Y :=
      (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hchain
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.2 (by omega), ?_⟩
    apply Finset.mem_filter.2
    refine ⟨Finset.mem_univ _, ?_, ?_, hY⟩
    · have hjlow' := (le_div_iff₀ hV₀).1 hjlow
      nlinarith
    · have hjhigh' := (div_lt_iff₀ hV₀).1 hjhigh
      nlinarith

lemma truncated_sum_cube_le_decomposition (d : Data) (a : Weight d.L)
    {V₀ Y : ℝ} (hV₀ : 0 < V₀) :
    (∑ χ ∈ d.truncatedSet a Y, ‖d.D a χ.1‖ ^ 3) ≤
      (∑ χ ∈ d.lowSet a V₀, ‖d.D a χ.1‖ ^ 3) +
        ∑ j ∈ Finset.range (dyadicLevels V₀ Y + 1),
          ∑ χ ∈ d.dyadicBand a V₀ Y j, ‖d.D a χ.1‖ ^ 3 := by
  classical
  calc
    _ ≤ ∑ χ ∈ d.lowSet a V₀ ∪
          (Finset.range (dyadicLevels V₀ Y + 1)).biUnion (d.dyadicBand a V₀ Y),
        ‖d.D a χ.1‖ ^ 3 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (truncated_subset_low_union_bands d a hV₀) (by intros; positivity)
    _ ≤ (∑ χ ∈ d.lowSet a V₀, ‖d.D a χ.1‖ ^ 3) +
        ∑ χ ∈ (Finset.range (dyadicLevels V₀ Y + 1)).biUnion
          (d.dyadicBand a V₀ Y), ‖d.D a χ.1‖ ^ 3 :=
      Finset.sum_union_le_of_nonneg _ _ _ (by intros; positivity)
    _ ≤ _ := by
      gcongr
      exact Finset.sum_biUnion_le_of_nonneg _ _ _ (by intros; positivity)

/-- Every nonprincipal character modulo a prime is primitive. -/
lemma isPrimitive_of_prime_ne_one {p : ℕ} [NeZero p] (hp : p.Prime)
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) : χ.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  rcases (Nat.dvd_prime hp).1 χ.conductor_dvd_level with h | h
  · exfalso
    apply hχ
    exact DirichletCharacter.eq_one_iff_conductor_eq_one.2 h
  · exact h

/-- The frozen range is precisely the CGL length hypothesis at `T = 1`. -/
lemma cgl_length_condition (d : Data) (hd : FrozenRange d) :
    (d.p : ℝ) ^ (2 / 3 : ℝ) ≤ (d.L : ℝ) := by
  have hL : (0 : ℝ) ≤ d.L := Nat.cast_nonneg _
  have h := Real.rpow_le_rpow (Nat.cast_nonneg d.p) hd (by norm_num : (0 : ℝ) ≤ 2 / 3)
  calc
    (d.p : ℝ) ^ (2 / 3 : ℝ) ≤ ((d.L : ℝ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := h
    _ = (d.L : ℝ) ^ ((3 / 2 : ℝ) * (2 / 3 : ℝ)) := (Real.rpow_mul hL _ _).symm
    _ = (d.L : ℝ) := by norm_num

/-- Conversion of a power loss in `p` to the requested power loss in `L`. -/
lemma cgl_loss_le (d : Data) (hd : FrozenRange d) {ε : ℝ} (hε : 0 < ε) :
    (d.p : ℝ) ^ ((2 / 3 : ℝ) * ε) ≤ (d.L : ℝ) ^ ε := by
  have hL : (0 : ℝ) ≤ d.L := Nat.cast_nonneg _
  calc
    (d.p : ℝ) ^ ((2 / 3 : ℝ) * ε) ≤
        ((d.L : ℝ) ^ (3 / 2 : ℝ)) ^ ((2 / 3 : ℝ) * ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hd (by positivity)
    _ = (d.L : ℝ) ^ ((3 / 2 : ℝ) * ((2 / 3 : ℝ) * ε)) :=
      (Real.rpow_mul hL _ _).symm
    _ = (d.L : ℝ) ^ ε := by ring_nf

/-- CGL Theorem 1.1 implies the uniform time-zero large-values estimate (2.2).
The CGL proposition remains an explicit hypothesis of this deduction. -/
theorem uniformLargeValues_of_cgl (H : CGLAllCasesStatement) :
    UniformLargeValuesStatement := by
  classical
  intro ε hε
  obtain ⟨C, hC, HC⟩ := H ((2 / 3 : ℝ) * ε) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro d hd a V hV
  let S := d.largeValueSet a V
  let W : Finset (ℝ × DirichletCharacter ℂ d.p) :=
    S.image fun χ => (0, χ.1)
  have hWcard : W.card = S.card := by
    apply Finset.card_image_of_injective
    intro χ ψ hχψ
    apply Subtype.ext
    exact congrArg Prod.snd hχψ
  have hcoeff : ∀ n ∈ Finset.Ioc d.L (2 * d.L), ‖d.extendWeight a n‖ ≤ 1 := by
    intro n hn
    exact extendWeight_norm_le_one d a n
  have hprim : ∀ z ∈ W, z.2.IsPrimitive := by
    intro z hz
    simp only [W, Finset.mem_image] at hz
    obtain ⟨χ, hχ, rfl⟩ := hz
    exact isPrimitive_of_prime_ne_one d.hp χ.2
  have htime : ∀ z ∈ W, |z.1| ≤ (1 : ℝ) := by
    intro z hz
    simp only [W, Finset.mem_image] at hz
    obtain ⟨χ, hχ, rfl⟩ := hz
    simp
  have hsep : ∀ z₁ ∈ W, ∀ z₂ ∈ W, z₁ ≠ z₂ →
      z₁.2 ≠ z₂.2 ∨ 1 ≤ |z₁.1 - z₂.1| := by
    intro z₁ hz₁ z₂ hz₂ hne
    simp only [W, Finset.mem_image] at hz₁ hz₂
    obtain ⟨χ, hχ, rfl⟩ := hz₁
    obtain ⟨ψ, hψ, rfl⟩ := hz₂
    left
    intro heq
    apply hne
    have hsub : χ = ψ := Subtype.ext heq
    rw [hsub]
  have hlarge : ∀ z ∈ W, V ≤ ‖cglPolynomial d.L d.p (d.extendWeight a) z.1 z.2‖ := by
    intro z hz
    simp only [W, Finset.mem_image] at hz
    obtain ⟨χ, hχ, rfl⟩ := hz
    rw [cglPolynomial_zero_extendWeight]
    exact (Finset.mem_filter.1 hχ).2
  have hlength : ((d.p : ℝ) * 1) ^ (2 / 3 : ℝ) ≤ (d.L : ℝ) := by
    simpa using cgl_length_condition d hd
  have hbound := HC d.p d.L 1 V (d.extendWeight a) W d.hp.pos d.hL
    (le_refl 1) hV hcoeff hprim htime hsep hlarge hlength
  rw [hWcard] at hbound
  simp only [mul_one] at hbound
  have hbracket :
      (d.L : ℝ) ^ 2 * V ^ (-2 : ℝ) +
          (d.p : ℝ) ^ (1 / 2 : ℝ) * (d.L : ℝ) ^ 3 * V ^ (-4 : ℝ) +
        (d.p : ℝ) ^ (4 / 3 : ℝ) * (d.L : ℝ) ^ 2 * V ^ (-4 : ℝ) +
          (d.p : ℝ) * (d.L : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ) =
        (d.L : ℝ) ^ 2 * V ^ (-2 : ℝ) + d.A * V ^ (-4 : ℝ) := by
    rw [A]
    ring
  rw [hbracket] at hbound
  calc
    (S.card : ℝ) ≤ C * (d.p : ℝ) ^ ((2 / 3 : ℝ) * ε) *
        ((d.L : ℝ) ^ 2 * V ^ (-2 : ℝ) + d.A * V ^ (-4 : ℝ)) := hbound
    _ ≤ C * (d.L : ℝ) ^ ε *
        ((d.L : ℝ) ^ 2 * V ^ (-2 : ℝ) + d.A * V ^ (-4 : ℝ)) := by
      have hB : 0 ≤ (d.L : ℝ) ^ 2 * V ^ (-2 : ℝ) + d.A * V ^ (-4 : ℝ) := by
        dsimp [A]
        positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (cgl_loss_le d hd hε) hC) hB

/-- The dyadic cutoff in Lemma 2.3. -/
def V0 (d : Data) : ℝ := Real.sqrt (d.A / ((d.p : ℝ) * d.L))

lemma A_pos (d : Data) : 0 < d.A := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  dsimp [A]
  positivity

lemma V0_pos (d : Data) : 0 < d.V0 := by
  apply Real.sqrt_pos.2
  exact div_pos (A_pos d) (mul_pos (by exact_mod_cast d.hp.pos) (by exact_mod_cast d.hL))

lemma one_le_V0 (d : Data) (hL : 1 ≤ (d.L : ℝ)) : 1 ≤ d.V0 := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
  have hL0 : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  have hpow : (d.L : ℝ) ≤ (d.L : ℝ) ^ (12 / 5 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hL
      (by norm_num : (1 : ℝ) ≤ 12 / 5)
    simpa using h
  have hmul : (d.p : ℝ) * d.L ≤ (d.p : ℝ) * (d.L : ℝ) ^ (12 / 5 : ℝ) :=
    mul_le_mul_of_nonneg_left hpow hp.le
  have hA : (d.p : ℝ) * d.L ≤ d.A := by
    have h₁ : 0 ≤ (d.p : ℝ) ^ (1 / 2 : ℝ) * (d.L : ℝ) ^ 3 := by positivity
    have h₂ : 0 ≤ (d.p : ℝ) ^ (4 / 3 : ℝ) * (d.L : ℝ) ^ 2 := by positivity
    dsimp [A]
    linarith
  rw [V0, Real.one_le_sqrt]
  exact (le_div_iff₀ (mul_pos hp hL0)).2 (by simpa using hA)

lemma dyadicLevels_le_clog (d : Data) {Y : ℝ} (hY : 1 ≤ Y)
    (hYL : Y ≤ (d.L : ℝ)) : dyadicLevels d.V0 Y ≤ Nat.clog 2 d.L := by
  have hL : (1 : ℝ) ≤ d.L := hY.trans hYL
  have hratio : Y / d.V0 ≤ (d.L : ℝ) := by
    calc
      Y / d.V0 ≤ Y / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one
        (one_le_V0 d hL)
      _ = Y := div_one Y
      _ ≤ (d.L : ℝ) := hYL
  apply Nat.clog_mono_right 2
  exact Nat.ceil_le.2 hratio

lemma V0_mul_pL (d : Data) :
    d.V0 * ((d.p : ℝ) * d.L) = Real.sqrt (d.A * ((d.p : ℝ) * d.L)) := by
  have hA := A_pos d
  have hB : (0 : ℝ) < (d.p : ℝ) * d.L :=
    mul_pos (by exact_mod_cast d.hp.pos) (by exact_mod_cast d.hL)
  rw [V0, Real.sqrt_div hA.le, Real.sqrt_mul hA.le]
  have hs := Real.sqrt_pos.2 hB
  field_simp
  rw [Real.sq_sqrt hB.le]

lemma A_div_V0 (d : Data) :
    d.A * (d.V0)⁻¹ = Real.sqrt (d.A * ((d.p : ℝ) * d.L)) := by
  rw [← V0_mul_pL d, ← div_eq_mul_inv, div_eq_iff (V0_pos d).ne']
  have hB : (0 : ℝ) < (d.p : ℝ) * d.L :=
    mul_pos (by exact_mod_cast d.hp.pos) (by exact_mod_cast d.hL)
  have hs : d.V0 ^ 2 = d.A / ((d.p : ℝ) * d.L) := by
    rw [V0, Real.sq_sqrt (div_nonneg (A_pos d).le hB.le)]
  calc
    d.A = (d.A / ((d.p : ℝ) * d.L)) * ((d.p : ℝ) * d.L) :=
      (div_mul_cancel₀ d.A hB.ne').symm
    _ = d.V0 ^ 2 * ((d.p : ℝ) * d.L) := by rw [hs]
    _ = d.V0 * ((d.p : ℝ) * d.L) * d.V0 := by ring

lemma N_real_le_p (d : Data) : (d.N : ℝ) ≤ (d.p : ℝ) := by
  dsimp [N]
  exact_mod_cast Nat.sub_le d.p 1

lemma nonprincipal_sum_le (d : Data) (f : DirichletCharacter ℂ d.p → ℝ)
    (hf : ∀ χ, 0 ≤ f χ) :
    (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, f χ.1) ≤
      ∑ χ : DirichletCharacter ℂ d.p, f χ := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun χ : DirichletCharacter ℂ d.p => χ ≠ 1)
    (by intro χ; simp) f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (by intros; exact hf _)

lemma nonprincipal_parseval_le (d : Data) (a : Weight d.L) :
    (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.D a χ.1‖ ^ 2) ≤
      (d.N : ℝ) * d.L := by
  exact (nonprincipal_sum_le d (fun χ => ‖d.D a χ‖ ^ 2) (by intros; positivity)).trans
    (Character.parseval_le d a)

lemma lowSet_sum_cube_le (d : Data) (a : Weight d.L) :
    (∑ χ ∈ d.lowSet a d.V0, ‖d.D a χ.1‖ ^ 3) ≤
      Real.sqrt (d.A * ((d.p : ℝ) * d.L)) := by
  classical
  have hV₀ := V0_pos d
  calc
    (∑ χ ∈ d.lowSet a d.V0, ‖d.D a χ.1‖ ^ 3) ≤
        d.V0 * ∑ χ ∈ d.lowSet a d.V0, ‖d.D a χ.1‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro χ hχ
      have hlt := (Finset.mem_filter.1 hχ).2
      have hsq : 0 ≤ ‖d.D a χ.1‖ ^ 2 := sq_nonneg _
      have hprod := mul_nonneg hsq (sub_nonneg.2 hlt.le)
      nlinarith
    _ ≤ d.V0 * ((d.N : ℝ) * d.L) := by
      gcongr
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (by intros; positivity)).trans (nonprincipal_parseval_le d a)
    _ ≤ d.V0 * ((d.p : ℝ) * d.L) := by
      have hL : (0 : ℝ) ≤ d.L := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (N_real_le_p d) hL) hV₀.le
    _ = Real.sqrt (d.A * ((d.p : ℝ) * d.L)) := V0_mul_pL d

lemma cube_mul_rpow_neg_two {V : ℝ} (hV : 0 < V) :
    V ^ 3 * V ^ (-2 : ℝ) = V := by
  rw [← Real.rpow_natCast V 3, ← Real.rpow_add hV]
  norm_num

lemma cube_mul_rpow_neg_four {V : ℝ} (hV : 0 < V) :
    V ^ 3 * V ^ (-4 : ℝ) = V⁻¹ := by
  rw [← Real.rpow_natCast V 3, ← Real.rpow_add hV]
  norm_num [Real.rpow_neg_one]

lemma dyadicBand_sum_cube_le (d : Data) (a : Weight d.L)
    {V₀ Y C ε : ℝ} {j : ℕ} (hV₀ : 0 < V₀) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (HLV : ∀ V : ℝ, 0 < V → ((d.largeValueSet a V).card : ℝ) ≤
      C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 2 * V ^ (-2 : ℝ) + d.A * V ^ (-4 : ℝ))) :
    (∑ χ ∈ d.dyadicBand a V₀ Y j, ‖d.D a χ.1‖ ^ 3) ≤
      8 * C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 2 * Y + d.A * (V₀)⁻¹) := by
  classical
  let V := V₀ * (2 : ℝ) ^ j
  have hV : 0 < V := mul_pos hV₀ (by positivity)
  have hV₀V : V₀ ≤ V := by
    dsimp [V]
    have hp : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  by_cases hb : d.dyadicBand a V₀ Y j = ∅
  · rw [hb]
    simp only [Finset.sum_empty]
    have hL : (0 : ℝ) ≤ d.L := Nat.cast_nonneg _
    have hA := (A_pos d).le
    have hVi : 0 ≤ (V₀)⁻¹ := inv_nonneg.mpr hV₀.le
    positivity
  · have hVY : V ≤ Y := by
      have hb' : (d.dyadicBand a V₀ Y j).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hb
      obtain ⟨χ, hχ⟩ := hb'
      have hmem := (Finset.mem_filter.1 hχ).2
      exact hmem.1.trans hmem.2.2
    have hsub : d.dyadicBand a V₀ Y j ⊆ d.largeValueSet a V := by
      intro χ hχ
      apply Finset.mem_filter.2
      refine ⟨Finset.mem_univ _, ?_⟩
      exact (Finset.mem_filter.1 hχ).2.1
    have hcard : ((d.dyadicBand a V₀ Y j).card : ℝ) ≤
        ((d.largeValueSet a V).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    calc
      (∑ χ ∈ d.dyadicBand a V₀ Y j, ‖d.D a χ.1‖ ^ 3) ≤
          ∑ _χ ∈ d.dyadicBand a V₀ Y j, 8 * V ^ 3 := by
        apply Finset.sum_le_sum
        intro χ hχ
        have hmem := (Finset.mem_filter.1 hχ).2
        have hupper : ‖d.D a χ.1‖ ≤ V₀ * (2 : ℝ) ^ (j + 1) := hmem.2.1.le
        calc
          ‖d.D a χ.1‖ ^ 3 ≤ (V₀ * (2 : ℝ) ^ (j + 1)) ^ 3 :=
            pow_le_pow_left₀ (norm_nonneg _) hupper 3
          _ = 8 * V ^ 3 := by
            dsimp [V]
            rw [pow_succ]
            ring
      _ = ((d.dyadicBand a V₀ Y j).card : ℝ) * (8 * V ^ 3) := by simp
      _ ≤ ((d.largeValueSet a V).card : ℝ) * (8 * V ^ 3) := by
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (C * (d.L : ℝ) ^ ε *
          ((d.L : ℝ) ^ 2 * V ^ (-2 : ℝ) + d.A * V ^ (-4 : ℝ))) * (8 * V ^ 3) := by
        exact mul_le_mul_of_nonneg_right (HLV V hV) (by positivity)
      _ = 8 * C * (d.L : ℝ) ^ ε *
          ((d.L : ℝ) ^ 2 * (V ^ 3 * V ^ (-2 : ℝ)) +
            d.A * (V ^ 3 * V ^ (-4 : ℝ))) := by ring
      _ = 8 * C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 2 * V + d.A * V⁻¹) := by
        rw [show V ^ 3 * V ^ (-2 : ℝ) = V from cube_mul_rpow_neg_two hV,
          show V ^ 3 * V ^ (-4 : ℝ) = V⁻¹ from cube_mul_rpow_neg_four hV]
      _ ≤ 8 * C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 2 * Y + d.A * V₀⁻¹) := by
        have hinv : V⁻¹ ≤ V₀⁻¹ := (inv_le_inv₀ hV hV₀).2 hV₀V
        have hA := (A_pos d).le
        have hterm : (d.L : ℝ) ^ 2 * V + d.A * V⁻¹ ≤
            (d.L : ℝ) ^ 2 * Y + d.A * V₀⁻¹ := by
          gcongr
        have hL : (0 : ℝ) ≤ d.L := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_left hterm (by positivity)

/-- Explicit finite form of Lemma 2.3, before absorbing the number of levels. -/
lemma truncated_third_moment_fixed (d : Data) (a : Weight d.L)
    {Y C ε : ℝ} (hY : 1 ≤ Y) (hC : 0 ≤ C)
    (HLV : ∀ V : ℝ, 0 < V → ((d.largeValueSet a V).card : ℝ) ≤
      C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 2 * V ^ (-2 : ℝ) + d.A * V ^ (-4 : ℝ))) :
    (∑ χ ∈ d.truncatedSet a Y, ‖d.D a χ.1‖ ^ 3) ≤
      Real.sqrt (d.A * ((d.p : ℝ) * d.L)) +
        ((dyadicLevels d.V0 Y + 1 : ℕ) : ℝ) *
          (8 * C * (d.L : ℝ) ^ ε *
            ((d.L : ℝ) ^ 2 * Y + Real.sqrt (d.A * ((d.p : ℝ) * d.L)))) := by
  classical
  let S := Real.sqrt (d.A * ((d.p : ℝ) * d.L))
  let K := 8 * C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 2 * Y + S)
  have hb (j : ℕ) :
      (∑ χ ∈ d.dyadicBand a d.V0 Y j, ‖d.D a χ.1‖ ^ 3) ≤ K := by
    have h := dyadicBand_sum_cube_le d a (V0_pos d) (by linarith) hC HLV
      (V₀ := d.V0) (Y := Y) (C := C) (ε := ε) (j := j)
    rw [A_div_V0 d] at h
    exact h
  have hs :
      (∑ j ∈ Finset.range (dyadicLevels d.V0 Y + 1),
        ∑ χ ∈ d.dyadicBand a d.V0 Y j, ‖d.D a χ.1‖ ^ 3) ≤
        ((dyadicLevels d.V0 Y + 1 : ℕ) : ℝ) * K := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (dyadicLevels d.V0 Y + 1), K := by
        exact Finset.sum_le_sum fun j hj => hb j
      _ = ((dyadicLevels d.V0 Y + 1 : ℕ) : ℝ) * K := by simp
  exact (truncated_sum_cube_le_decomposition d a (V0_pos d)).trans
    (add_le_add (lowSet_sum_cube_le d a) hs)

lemma clog_two_add_one_le_rpow (L : ℕ) (hL : 1 ≤ (L : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ((Nat.clog 2 L + 1 : ℕ) : ℝ) ≤ (2 + 2 / δ) * (L : ℝ) ^ δ := by
  have hlogb0 : 0 ≤ Real.logb 2 (L : ℝ) :=
    Real.logb_nonneg (by norm_num) hL
  have hJ : ((Nat.clog 2 L : ℕ) : ℝ) ≤ Real.logb 2 (L : ℝ) + 1 := by
    rw [← Real.natCeil_logb_natCast 2 L]
    exact (Nat.ceil_lt_add_one hlogb0).le
  have hlog2half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlogL0 : 0 ≤ Real.log (L : ℝ) := Real.log_natCast_nonneg L
  have hlogb : Real.logb 2 (L : ℝ) ≤ 2 * Real.log (L : ℝ) := by
    rw [← Real.log_div_log]
    apply (div_le_iff₀ (Real.log_pos (by norm_num))).2
    have hm := mul_le_mul_of_nonneg_left hlog2half hlogL0
    nlinarith
  have hlogpow : Real.log (L : ℝ) ≤ (L : ℝ) ^ δ / δ :=
    Real.log_le_rpow_div (by positivity) hδ
  have hLpow : (1 : ℝ) ≤ (L : ℝ) ^ δ := Real.one_le_rpow hL hδ.le
  calc
    ((Nat.clog 2 L + 1 : ℕ) : ℝ) = ((Nat.clog 2 L : ℕ) : ℝ) + 1 := by simp
    _ ≤ (Real.logb 2 (L : ℝ) + 1) + 1 := by linarith
    _ ≤ 2 + 2 * ((L : ℝ) ^ δ / δ) := by linarith
    _ = 2 + (2 / δ) * (L : ℝ) ^ δ := by ring
    _ ≤ (2 + 2 / δ) * (L : ℝ) ^ δ := by
      have hδ0 : 0 ≤ 2 / δ := by positivity
      nlinarith

/-- Lemma 2.3, as a verified deduction from the explicit large-values input. -/
theorem uniformTruncatedThirdMoment_of_largeValues (H : UniformLargeValuesStatement) :
    UniformTruncatedThirdMomentStatement := by
  classical
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C₀, hC₀, HC₀⟩ := H δ hδ
  let K := 2 + 2 / δ
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨1 + 8 * C₀ * K, by positivity, ?_⟩
  intro d hd a Y hY hYL
  have hL : (1 : ℝ) ≤ d.L := hY.trans hYL
  have hL0 : (0 : ℝ) < d.L := by linarith
  let S := Real.sqrt (d.A * ((d.p : ℝ) * d.L))
  let B := (d.L : ℝ) ^ 2 * Y + S
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hSB : S ≤ B := by
    dsimp [B]
    have : 0 ≤ (d.L : ℝ) ^ 2 * Y := by positivity
    linarith
  have hJ0 : ((dyadicLevels d.V0 Y + 1 : ℕ) : ℝ) ≤
      ((Nat.clog 2 d.L + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (dyadicLevels_le_clog d hY hYL) 1
  have hJ : ((dyadicLevels d.V0 Y + 1 : ℕ) : ℝ) ≤ K * (d.L : ℝ) ^ δ := by
    exact hJ0.trans (clog_two_add_one_le_rpow d.L hL hδ)
  have hfixed := truncated_third_moment_fixed d a hY hC₀ (HC₀ d hd a) (Y := Y) (ε := δ)
  change (∑ χ ∈ d.truncatedSet a Y, ‖d.D a χ.1‖ ^ 3) ≤
    S + ((dyadicLevels d.V0 Y + 1 : ℕ) : ℝ) * (8 * C₀ * (d.L : ℝ) ^ δ * B) at hfixed
  have hband : ((dyadicLevels d.V0 Y + 1 : ℕ) : ℝ) *
      (8 * C₀ * (d.L : ℝ) ^ δ * B) ≤ 8 * C₀ * K * (d.L : ℝ) ^ ε * B := by
    calc
      _ ≤ (K * (d.L : ℝ) ^ δ) * (8 * C₀ * (d.L : ℝ) ^ δ * B) := by
        exact mul_le_mul_of_nonneg_right hJ (by positivity)
      _ = 8 * C₀ * K * (d.L : ℝ) ^ ε * B := by
        have hpow : (d.L : ℝ) ^ δ * (d.L : ℝ) ^ δ = (d.L : ℝ) ^ ε := by
          rw [← Real.rpow_add hL0]
          congr 1
          dsimp [δ]
          ring
        rw [← hpow]
        ring
  have hlow : S ≤ (d.L : ℝ) ^ ε * B := by
    calc
      S ≤ B := hSB
      _ = 1 * B := by ring
      _ ≤ (d.L : ℝ) ^ ε * B :=
        mul_le_mul_of_nonneg_right (Real.one_le_rpow hL hε.le) hB
  calc
    (∑ χ ∈ d.truncatedSet a Y, ‖d.D a χ.1‖ ^ 3) ≤
        S + ((dyadicLevels d.V0 Y + 1 : ℕ) : ℝ) *
          (8 * C₀ * (d.L : ℝ) ^ δ * B) := hfixed
    _ ≤ (d.L : ℝ) ^ ε * B + 8 * C₀ * K * (d.L : ℝ) ^ ε * B :=
      add_le_add hlow hband
    _ = (1 + 8 * C₀ * K) * (d.L : ℝ) ^ ε * B := by ring

/-- Lemma 2.3 directly from CGL; the premise remains visible in the theorem type. -/
theorem uniformTruncatedThirdMoment_of_cgl (H : CGLAllCasesStatement) :
    UniformTruncatedThirdMomentStatement :=
  uniformTruncatedThirdMoment_of_largeValues (uniformLargeValues_of_cgl H)


/-! Integrated checked component: UpperDraft.lean -/

lemma character_sum_split (d : Data) (f : DirichletCharacter ℂ d.p → ℂ) :
    (∑ χ : DirichletCharacter ℂ d.p, f χ) = f 1 +
      ∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, f χ.1 := by
  classical
  have hcomp : ({1} : Finset (DirichletCharacter ℂ d.p))ᶜ =
      Finset.univ.filter fun χ : DirichletCharacter ℂ d.p => χ ≠ 1 := by
    ext χ
    simp
  have hsum := Finset.sum_add_sum_compl ({1} : Finset (DirichletCharacter ℂ d.p)) f
  rw [hcomp] at hsum
  simp only [Finset.sum_singleton] at hsum
  calc
    (∑ χ : DirichletCharacter ℂ d.p, f χ) = f 1 +
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d.p => χ ≠ 1), f χ := hsum.symm
    _ = f 1 + ∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, f χ.1 := by
      rw [Finset.sum_subtype (p := fun χ : DirichletCharacter ℂ d.p => χ ≠ 1)
        (Finset.univ.filter fun χ => χ ≠ 1) (by intro χ; simp) f]

lemma truncatedSet_eq_univ_at_L (d : Data) (a : Weight d.L) :
    d.truncatedSet a (d.L : ℝ) = Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro χ
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Character.D_norm_le d a χ.1⟩

lemma cubeRoot_three_mul {K : ℝ} (hK : 0 ≤ K) :
    K ^ (1 / 3 : ℝ) * K ^ (1 / 3 : ℝ) * K ^ (1 / 3 : ℝ) = K := by
  rw [← Real.rpow_add_of_nonneg hK (by norm_num) (by norm_num),
    ← Real.rpow_add_of_nonneg hK (by norm_num) (by norm_num)]
  norm_num

lemma nonprincipal_character_term_norm_le (d : Data) (u v w : Weight d.L)
    {C ε : ℝ} (hC : 0 ≤ C)
    (HT : ∀ a : Weight d.L,
      (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.D a χ.1‖ ^ 3) ≤
        C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 3 + Real.sqrt (d.A * ((d.p : ℝ) * d.L)))) :
    (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
      ‖d.charCoefficient χ.1 * d.D u χ.1 * d.D v χ.1 * d.D w χ.1‖) ≤
      Real.sqrt d.p / d.N * (C * (d.L : ℝ) ^ ε *
        ((d.L : ℝ) ^ 3 + Real.sqrt (d.A * ((d.p : ℝ) * d.L)))) := by
  classical
  let K := C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 3 + Real.sqrt (d.A * ((d.p : ℝ) * d.L)))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hroot (a : Weight d.L) :
      (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.D a χ.1‖ ^ 3) ≤ K := HT a
  have hthird := sum_three_mul_le (Finset.univ : Finset {χ : DirichletCharacter ℂ d.p // χ ≠ 1})
    (fun χ => ‖d.D u χ.1‖) (fun χ => ‖d.D v χ.1‖) (fun χ => ‖d.D w χ.1‖)
    (by intros; positivity) (by intros; positivity) (by intros; positivity)
  have hprod :
      (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
        ‖d.D u χ.1‖ * ‖d.D v χ.1‖ * ‖d.D w χ.1‖) ≤ K := by
    calc
      _ ≤ (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.D u χ.1‖ ^ 3) ^ (1 / 3 : ℝ) *
          (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.D v χ.1‖ ^ 3) ^ (1 / 3 : ℝ) *
            (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.D w χ.1‖ ^ 3) ^ (1 / 3 : ℝ) := hthird
      _ ≤ K ^ (1 / 3 : ℝ) * K ^ (1 / 3 : ℝ) * K ^ (1 / 3 : ℝ) := by
        have hu := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) (hroot u)
          (by norm_num : (0 : ℝ) ≤ 1 / 3)
        have hv := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) (hroot v)
          (by norm_num : (0 : ℝ) ≤ 1 / 3)
        have hw := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) (hroot w)
          (by norm_num : (0 : ℝ) ≤ 1 / 3)
        gcongr
      _ = K := cubeRoot_three_mul hK
  calc
    (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
      ‖d.charCoefficient χ.1 * d.D u χ.1 * d.D v χ.1 * d.D w χ.1‖) =
        ∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
          (Real.sqrt d.p / d.N) * (‖d.D u χ.1‖ * ‖d.D v χ.1‖ * ‖d.D w χ.1‖) := by
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [norm_mul, norm_mul, norm_mul, Character.norm_charCoefficient_of_ne_one d χ.1 χ.2]
      ring
    _ = (Real.sqrt d.p / d.N) *
        ∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
          ‖d.D u χ.1‖ * ‖d.D v χ.1‖ * ‖d.D w χ.1‖ := by rw [Finset.mul_sum]
    _ ≤ (Real.sqrt d.p / d.N) * K := by
      exact mul_le_mul_of_nonneg_left hprod (by positivity)

lemma principal_character_term_norm_le (d : Data) (u v w : Weight d.L) :
    ‖d.charCoefficient 1 * d.D u 1 * d.D v 1 * d.D w 1‖ ≤
      (d.L : ℝ) ^ 3 / d.N := by
  rw [norm_mul, norm_mul, norm_mul, Character.charCoefficient_principal, norm_neg, norm_inv,
    Complex.norm_natCast]
  have hu := Character.D_norm_le d u 1
  have hv := Character.D_norm_le d v 1
  have hw := Character.D_norm_le d w 1
  have hN : (0 : ℝ) < d.N := by exact_mod_cast Character.N_pos d
  calc
    (d.N : ℝ)⁻¹ * ‖d.D u 1‖ * ‖d.D v 1‖ * ‖d.D w 1‖ ≤
        (d.N : ℝ)⁻¹ * (d.L : ℝ) * (d.L : ℝ) * (d.L : ℝ) := by gcongr
    _ = (d.L : ℝ) ^ 3 / d.N := by field_simp

/-- Exact finite precursor to Proposition 1.4. -/
theorem trilinear_norm_le_of_thirdMoment (H : UniformTruncatedThirdMomentStatement) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ d : Data, FrozenRange d → ∀ u v w : Weight d.L,
        ‖d.trilinearSum u v w‖ ≤ (d.L : ℝ) ^ 3 / d.N +
          Real.sqrt d.p / d.N * (C * (d.L : ℝ) ^ ε *
            ((d.L : ℝ) ^ 3 + Real.sqrt (d.A * ((d.p : ℝ) * d.L)))) := by
  classical
  intro ε hε
  obtain ⟨C, hC, HC⟩ := H ε hε
  refine ⟨C, hC, ?_⟩
  intro d hd u v w
  have HT (a : Weight d.L) :
      (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.D a χ.1‖ ^ 3) ≤
        C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 3 + Real.sqrt (d.A * ((d.p : ℝ) * d.L))) := by
    have h := HC d hd a (d.L : ℝ) (by exact_mod_cast d.hL) (by rfl)
    rw [truncatedSet_eq_univ_at_L] at h
    exact h
  rw [Character.trilinear_character_expansion, character_sum_split]
  calc
    ‖d.charCoefficient 1 * d.D u 1 * d.D v 1 * d.D w 1 +
        ∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
          d.charCoefficient χ.1 * d.D u χ.1 * d.D v χ.1 * d.D w χ.1‖ ≤
      ‖d.charCoefficient 1 * d.D u 1 * d.D v 1 * d.D w 1‖ +
        ‖∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
          d.charCoefficient χ.1 * d.D u χ.1 * d.D v χ.1 * d.D w χ.1‖ := norm_add_le _ _
    _ ≤ ‖d.charCoefficient 1 * d.D u 1 * d.D v 1 * d.D w 1‖ +
        ∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
          ‖d.charCoefficient χ.1 * d.D u χ.1 * d.D v χ.1 * d.D w χ.1‖ := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ (d.L : ℝ) ^ 3 / d.N + Real.sqrt d.p / d.N *
        (C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 3 +
          Real.sqrt (d.A * ((d.p : ℝ) * d.L)))) :=
      add_le_add (principal_character_term_norm_le d u v w)
        (nonprincipal_character_term_norm_le d u v w hC HT)



/-! Integrated checked component: ErrorDraft.lean -/

/-- The relative error scale in (3.1). -/
def E (d : Data) : ℝ := Real.sqrt (d.A * ((d.p : ℝ) * d.L)) / (d.L : ℝ) ^ 3

/-- The three displayed summands bounding `E`. -/
def errorTerms (d : Data) : ℝ :=
  (d.p : ℝ) ^ (3 / 4 : ℝ) / d.L +
    (d.p : ℝ) ^ (7 / 6 : ℝ) / (d.L : ℝ) ^ (3 / 2 : ℝ) +
      (d.p : ℝ) / (d.L : ℝ) ^ (13 / 10 : ℝ)

lemma A_mul_pL_eq (d : Data) :
    d.A * ((d.p : ℝ) * d.L) =
      (d.p : ℝ) ^ (3 / 2 : ℝ) * (d.L : ℝ) ^ 4 +
        (d.p : ℝ) ^ (7 / 3 : ℝ) * (d.L : ℝ) ^ 3 +
          (d.p : ℝ) ^ 2 * (d.L : ℝ) ^ (17 / 5 : ℝ) := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  have hp₁ : (d.p : ℝ) ^ (1 / 2 : ℝ) * d.p = (d.p : ℝ) ^ (3 / 2 : ℝ) := by
    calc
      _ = (d.p : ℝ) ^ (1 / 2 : ℝ) * (d.p : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (d.p : ℝ) ^ ((1 / 2 : ℝ) + 1) := (Real.rpow_add hp _ _).symm
      _ = _ := by norm_num
  have hp₂ : (d.p : ℝ) ^ (4 / 3 : ℝ) * d.p = (d.p : ℝ) ^ (7 / 3 : ℝ) := by
    calc
      _ = (d.p : ℝ) ^ (4 / 3 : ℝ) * (d.p : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (d.p : ℝ) ^ ((4 / 3 : ℝ) + 1) := (Real.rpow_add hp _ _).symm
      _ = _ := by norm_num
  have hL₁ : (d.L : ℝ) ^ (12 / 5 : ℝ) * d.L = (d.L : ℝ) ^ (17 / 5 : ℝ) := by
    calc
      _ = (d.L : ℝ) ^ (12 / 5 : ℝ) * (d.L : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (d.L : ℝ) ^ ((12 / 5 : ℝ) + 1) := (Real.rpow_add hL _ _).symm
      _ = _ := by norm_num
  dsimp [A]
  calc
    _ = ((d.p : ℝ) ^ (1 / 2 : ℝ) * d.p) * ((d.L : ℝ) ^ 3 * d.L) +
        ((d.p : ℝ) ^ (4 / 3 : ℝ) * d.p) * ((d.L : ℝ) ^ 2 * d.L) +
          (d.p * d.p) * ((d.L : ℝ) ^ (12 / 5 : ℝ) * d.L) := by ring
    _ = _ := by rw [hp₁, hp₂, hL₁]; ring

lemma error_first_term (d : Data) :
    ((d.p : ℝ) ^ (3 / 2 : ℝ) * (d.L : ℝ) ^ 4) ^ (1 / 2 : ℝ) / (d.L : ℝ) ^ 3 =
      (d.p : ℝ) ^ (3 / 4 : ℝ) / d.L := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  rw [Real.mul_rpow (Real.rpow_nonneg hp.le _) (by positivity),
    ← Real.rpow_natCast (d.L : ℝ) 4, ← Real.rpow_mul hp.le, ← Real.rpow_mul hL.le]
  norm_num [Real.rpow_natCast]
  field_simp

lemma error_second_term (d : Data) :
    ((d.p : ℝ) ^ (7 / 3 : ℝ) * (d.L : ℝ) ^ 3) ^ (1 / 2 : ℝ) / (d.L : ℝ) ^ 3 =
      (d.p : ℝ) ^ (7 / 6 : ℝ) / (d.L : ℝ) ^ (3 / 2 : ℝ) := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  rw [Real.mul_rpow (Real.rpow_nonneg hp.le _) (by positivity),
    ← Real.rpow_natCast (d.L : ℝ) 3, ← Real.rpow_mul hp.le, ← Real.rpow_mul hL.le]
  norm_num [Real.rpow_natCast]
  rw [← Real.rpow_natCast (d.L : ℝ) 3, mul_div_assoc, ← Real.rpow_sub hL]
  norm_num [Real.rpow_neg]
  simp only [div_eq_mul_inv]

lemma error_third_term (d : Data) :
    ((d.p : ℝ) ^ 2 * (d.L : ℝ) ^ (17 / 5 : ℝ)) ^ (1 / 2 : ℝ) / (d.L : ℝ) ^ 3 =
      (d.p : ℝ) / (d.L : ℝ) ^ (13 / 10 : ℝ) := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hL.le _),
    ← Real.rpow_natCast (d.p : ℝ) 2, ← Real.rpow_mul hp.le, ← Real.rpow_mul hL.le]
  norm_num [Real.rpow_natCast]
  rw [← Real.rpow_natCast (d.L : ℝ) 3, mul_div_assoc, ← Real.rpow_sub hL]
  norm_num [Real.rpow_neg]
  simp only [div_eq_mul_inv]

/-- Equation (3.1): the square-root error has the three displayed summands. -/
theorem E_le_errorTerms (d : Data) : d.E ≤ d.errorTerms := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  have hX₁ : 0 ≤ (d.p : ℝ) ^ (3 / 2 : ℝ) * (d.L : ℝ) ^ 4 := by positivity
  have hX₂ : 0 ≤ (d.p : ℝ) ^ (7 / 3 : ℝ) * (d.L : ℝ) ^ 3 := by positivity
  have hX₃ : 0 ≤ (d.p : ℝ) ^ 2 * (d.L : ℝ) ^ (17 / 5 : ℝ) := by positivity
  have hsum := Real.rpow_add_le_add_rpow (add_nonneg hX₁ hX₂) hX₃
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hsum12 := Real.rpow_add_le_add_rpow hX₁ hX₂
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rw [E, errorTerms, A_mul_pL_eq, Real.sqrt_eq_rpow]
  calc
    _ ≤ (((d.p : ℝ) ^ (3 / 2 : ℝ) * (d.L : ℝ) ^ 4) ^ (1 / 2 : ℝ) +
        ((d.p : ℝ) ^ (7 / 3 : ℝ) * (d.L : ℝ) ^ 3) ^ (1 / 2 : ℝ) +
          ((d.p : ℝ) ^ 2 * (d.L : ℝ) ^ (17 / 5 : ℝ)) ^ (1 / 2 : ℝ)) /
        (d.L : ℝ) ^ 3 := by
      apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (d.L : ℝ) ^ 3)).2
      exact hsum.trans (add_le_add hsum12 (le_refl _))
    _ = _ := by rw [add_div, add_div, error_first_term, error_second_term, error_third_term]



/-! Integrated checked component: GeneralDraft.lean -/

/-- The four displayed terms in Proposition 1.4. -/
def generalTerms (d : Data) : ℝ :=
  (d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.p +
    (d.L : ℝ) ^ (1 / 2 : ℝ) * (d.p : ℝ) ^ (1 / 4 : ℝ) +
      (d.p : ℝ) ^ (2 / 3 : ℝ) +
        (d.L : ℝ) ^ (1 / 5 : ℝ) * (d.p : ℝ) ^ (1 / 2 : ℝ)

lemma p_le_two_N (d : Data) : (d.p : ℝ) ≤ 2 * d.N := by
  have hNp : d.N + 1 = d.p := Nat.sub_add_cancel (by exact d.hp.one_le)
  have hnat : d.p ≤ 2 * d.N := by
    have hp := d.hp.two_le
    omega
  exact_mod_cast hnat

lemma sqrt_p_le_two_N (d : Data) : Real.sqrt d.p ≤ 2 * d.N :=
  (Real.sqrt_le_left (by positivity : (0 : ℝ) ≤ 2 * d.N)).2 (by
    have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
    have hle := p_le_two_N d
    have hp1 : (1 : ℝ) ≤ d.p := by exact_mod_cast d.hp.one_le
    have hsq : (d.p : ℝ) ≤ (d.p : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hp1) hp.le]
    have hsqN : (d.p : ℝ) ^ 2 ≤ (2 * d.N) ^ 2 := by
      have hN0 : (0 : ℝ) ≤ d.N := Nat.cast_nonneg _
      nlinarith
    exact hsq.trans hsqN)

lemma inv_N_le_two_inv_sqrt_p (d : Data) : (d.N : ℝ)⁻¹ ≤ 2 / Real.sqrt d.p := by
  have hN : (0 : ℝ) < d.N := by exact_mod_cast Character.N_pos d
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
  rw [← one_div]
  apply (div_le_div_iff₀ hN (Real.sqrt_pos.2 hp)).2
  simpa using sqrt_p_le_two_N d

lemma sqrt_p_div_N_le_two_div_sqrt_p (d : Data) :
    Real.sqrt d.p / d.N ≤ 2 / Real.sqrt d.p := by
  have hN : (0 : ℝ) < d.N := by exact_mod_cast Character.N_pos d
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
  apply (div_le_div_iff₀ hN (Real.sqrt_pos.2 hp)).2
  rw [Real.mul_self_sqrt hp.le]
  exact p_le_two_N d

lemma L15_mul_L15 (d : Data) :
    (d.L : ℝ) ^ (3 / 2 : ℝ) * (d.L : ℝ) ^ (3 / 2 : ℝ) = (d.L : ℝ) ^ 3 := by
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  calc
    _ = (d.L : ℝ) ^ ((3 / 2 : ℝ) + 3 / 2) := (Real.rpow_add hL _ _).symm
    _ = (d.L : ℝ) ^ (3 : ℝ) := by norm_num
    _ = _ := Real.rpow_natCast _ _

lemma L3_div_L15 (d : Data) : (d.L : ℝ) ^ 3 / (d.L : ℝ) ^ (3 / 2 : ℝ) =
    (d.L : ℝ) ^ (3 / 2 : ℝ) := by
  have hpos : 0 < (d.L : ℝ) ^ (3 / 2 : ℝ) := by
    apply Real.rpow_pos_of_pos
    exact_mod_cast d.hL
  exact (div_eq_iff hpos.ne').2 (L15_mul_L15 d).symm

lemma L15_mul_E (d : Data) :
    (d.L : ℝ) ^ (3 / 2 : ℝ) * d.E =
      Real.sqrt (d.A * ((d.p : ℝ) * d.L)) / (d.L : ℝ) ^ (3 / 2 : ℝ) := by
  have h15 : 0 < (d.L : ℝ) ^ (3 / 2 : ℝ) := by
    apply Real.rpow_pos_of_pos
    exact_mod_cast d.hL
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  have h3 : 0 < (d.L : ℝ) ^ 3 := by positivity
  rw [E]
  apply (eq_div_iff h15.ne').2
  calc
    (d.L : ℝ) ^ (3 / 2 : ℝ) *
        (Real.sqrt (d.A * ((d.p : ℝ) * d.L)) / (d.L : ℝ) ^ 3) *
        (d.L : ℝ) ^ (3 / 2 : ℝ) =
      ((d.L : ℝ) ^ (3 / 2 : ℝ) * (d.L : ℝ) ^ (3 / 2 : ℝ)) *
        Real.sqrt (d.A * ((d.p : ℝ) * d.L)) / (d.L : ℝ) ^ 3 := by ring
    _ = Real.sqrt (d.A * ((d.p : ℝ) * d.L)) := by
      rw [L15_mul_L15]
      field_simp [hL.ne']

lemma scaled_error_first (d : Data) :
    ((d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.p) *
      ((d.p : ℝ) ^ (3 / 4 : ℝ) / d.L) =
        (d.L : ℝ) ^ (1 / 2 : ℝ) * (d.p : ℝ) ^ (1 / 4 : ℝ) := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  have hdivL : (d.L : ℝ) ^ (3 / 2 : ℝ) / d.L = (d.L : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      _ = (d.L : ℝ) ^ (3 / 2 : ℝ) / (d.L : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hL]; norm_num
  have hdivP : (d.p : ℝ) ^ (3 / 4 : ℝ) / Real.sqrt d.p =
      (d.p : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hp]
    norm_num
  calc
    _ = ((d.L : ℝ) ^ (3 / 2 : ℝ) / d.L) *
        ((d.p : ℝ) ^ (3 / 4 : ℝ) / Real.sqrt d.p) := by ring
    _ = _ := by rw [hdivL, hdivP]

lemma scaled_error_second (d : Data) :
    ((d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.p) *
      ((d.p : ℝ) ^ (7 / 6 : ℝ) / (d.L : ℝ) ^ (3 / 2 : ℝ)) =
        (d.p : ℝ) ^ (2 / 3 : ℝ) := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  have h15 : (d.L : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
  have hdivP : (d.p : ℝ) ^ (7 / 6 : ℝ) / Real.sqrt d.p =
      (d.p : ℝ) ^ (2 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hp]
    norm_num
  calc
    _ = ((d.L : ℝ) ^ (3 / 2 : ℝ) / (d.L : ℝ) ^ (3 / 2 : ℝ)) *
        ((d.p : ℝ) ^ (7 / 6 : ℝ) / Real.sqrt d.p) := by ring
    _ = _ := by rw [hdivP, div_self h15, one_mul]

lemma scaled_error_third (d : Data) :
    ((d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.p) *
      ((d.p : ℝ) / (d.L : ℝ) ^ (13 / 10 : ℝ)) =
        (d.L : ℝ) ^ (1 / 5 : ℝ) * (d.p : ℝ) ^ (1 / 2 : ℝ) := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  have hdivL : (d.L : ℝ) ^ (3 / 2 : ℝ) / (d.L : ℝ) ^ (13 / 10 : ℝ) =
      (d.L : ℝ) ^ (1 / 5 : ℝ) := by
    rw [← Real.rpow_sub hL]
    norm_num
  have hdivP : (d.p : ℝ) / Real.sqrt d.p = (d.p : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      _ = (d.p : ℝ) ^ (1 : ℝ) / Real.sqrt d.p := by rw [Real.rpow_one]
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hp]; norm_num
  calc
    _ = ((d.L : ℝ) ^ (3 / 2 : ℝ) / (d.L : ℝ) ^ (13 / 10 : ℝ)) *
        ((d.p : ℝ) / Real.sqrt d.p) := by ring
    _ = _ := by rw [hdivL, hdivP]

lemma scaled_one_add_errorTerms (d : Data) :
    ((d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.p) * (1 + d.errorTerms) =
      d.generalTerms := by
  rw [errorTerms, generalTerms]
  calc
    _ = (d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.p +
        ((d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.p) *
          ((d.p : ℝ) ^ (3 / 4 : ℝ) / d.L) +
        ((d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.p) *
          ((d.p : ℝ) ^ (7 / 6 : ℝ) / (d.L : ℝ) ^ (3 / 2 : ℝ)) +
        ((d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.p) *
          ((d.p : ℝ) / (d.L : ℝ) ^ (13 / 10 : ℝ)) := by ring
    _ = _ := by rw [scaled_error_first, scaled_error_second, scaled_error_third]

/-- Uniform four-term upper bound from Proposition 1.4. -/
def UniformGeneralUpperBoundStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ d : Data, FrozenRange d → d.M ≤ C * (d.L : ℝ) ^ ε * d.generalTerms

/-- Pointwise normalised upper bound, before choosing a maximiser. -/
theorem normalized_trilinear_le_of_thirdMoment (H : UniformTruncatedThirdMomentStatement) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ d : Data, FrozenRange d → ∀ u v w : Weight d.L,
        ‖d.trilinearSum u v w‖ / (d.L : ℝ) ^ (3 / 2 : ℝ) ≤
          C * (d.L : ℝ) ^ ε * d.generalTerms := by
  classical
  intro ε hε
  obtain ⟨C, hC, HC⟩ := trilinear_norm_le_of_thirdMoment H ε hε
  refine ⟨2 + 2 * C, by positivity, ?_⟩
  intro d hd u v w
  have hL : (1 : ℝ) ≤ d.L := by exact_mod_cast d.hL
  have h15 : 0 < (d.L : ℝ) ^ (3 / 2 : ℝ) := by
    apply Real.rpow_pos_of_pos
    exact_mod_cast d.hL
  let S := Real.sqrt (d.A * ((d.p : ℝ) * d.L))
  let G := d.generalTerms
  have hbase := HC d hd u v w
  change ‖d.trilinearSum u v w‖ ≤ (d.L : ℝ) ^ 3 / d.N +
    Real.sqrt d.p / d.N * (C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 3 + S)) at hbase
  have hnonprin :
      (Real.sqrt d.p / d.N * (C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 3 + S))) /
          (d.L : ℝ) ^ (3 / 2 : ℝ) =
        C * (d.L : ℝ) ^ ε *
          (Real.sqrt d.p / d.N * (d.L : ℝ) ^ (3 / 2 : ℝ)) * (1 + d.E) := by
    calc
      _ = C * (d.L : ℝ) ^ ε * (Real.sqrt d.p / d.N) *
          ((d.L : ℝ) ^ 3 / (d.L : ℝ) ^ (3 / 2 : ℝ) + S / (d.L : ℝ) ^ (3 / 2 : ℝ)) := by ring
      _ = C * (d.L : ℝ) ^ ε * (Real.sqrt d.p / d.N) *
          ((d.L : ℝ) ^ (3 / 2 : ℝ) + (d.L : ℝ) ^ (3 / 2 : ℝ) * d.E) := by
        rw [L3_div_L15, L15_mul_E]
      _ = _ := by ring
  have hnonprinBound :
      (Real.sqrt d.p / d.N * (C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 3 + S))) /
          (d.L : ℝ) ^ (3 / 2 : ℝ) ≤ 2 * C * (d.L : ℝ) ^ ε * G := by
    have hfactor : Real.sqrt d.p / d.N * (d.L : ℝ) ^ (3 / 2 : ℝ) ≤
        2 / Real.sqrt d.p * (d.L : ℝ) ^ (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (sqrt_p_div_N_le_two_div_sqrt_p d) h15.le
    have hE0 : 0 ≤ d.E := by dsimp [E]; positivity
    have hE := E_le_errorTerms d
    have hE1 : 1 + d.E ≤ 1 + d.errorTerms := by linarith
    calc
      _ = C * (d.L : ℝ) ^ ε *
          (Real.sqrt d.p / d.N * (d.L : ℝ) ^ (3 / 2 : ℝ)) * (1 + d.E) := hnonprin
      _ ≤ C * (d.L : ℝ) ^ ε *
          (2 / Real.sqrt d.p * (d.L : ℝ) ^ (3 / 2 : ℝ)) * (1 + d.errorTerms) := by
        have hmid := mul_le_mul hfactor hE1 (by positivity) (by positivity)
        have hmid2 := mul_le_mul_of_nonneg_left hmid
          (show 0 ≤ C * (d.L : ℝ) ^ ε from by positivity)
        convert hmid2 using 1 <;> ring
      _ = 2 * C * (d.L : ℝ) ^ ε *
          (((d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.p) * (1 + d.errorTerms)) := by ring
      _ = 2 * C * (d.L : ℝ) ^ ε * G := by rw [scaled_one_add_errorTerms]
  have hfirst : (d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.p ≤ G := by
    have h₁ : 0 ≤ (d.L : ℝ) ^ (1 / 2 : ℝ) * (d.p : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have h₂ : 0 ≤ (d.p : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have h₃ : 0 ≤ (d.L : ℝ) ^ (1 / 5 : ℝ) * (d.p : ℝ) ^ (1 / 2 : ℝ) := by positivity
    dsimp [G, generalTerms]
    linarith
  have hfirst0 : 0 ≤ (d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.p := by positivity
  have hprincipal : (d.L : ℝ) ^ 3 / d.N / (d.L : ℝ) ^ (3 / 2 : ℝ) ≤
      2 * (d.L : ℝ) ^ ε * G := by
    have hprin : (d.L : ℝ) ^ 3 / d.N / (d.L : ℝ) ^ (3 / 2 : ℝ) ≤
        2 * ((d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.p) := by
      calc
        _ = ((d.L : ℝ) ^ 3 / (d.L : ℝ) ^ (3 / 2 : ℝ)) / d.N := by ring
        _ = (d.L : ℝ) ^ (3 / 2 : ℝ) / d.N := by rw [L3_div_L15]
        _ = (d.L : ℝ) ^ (3 / 2 : ℝ) * (d.N : ℝ)⁻¹ := by ring
        _ ≤ (d.L : ℝ) ^ (3 / 2 : ℝ) * (2 / Real.sqrt d.p) :=
          mul_le_mul_of_nonneg_left (inv_N_le_two_inv_sqrt_p d) h15.le
        _ = _ := by ring
    calc
      _ ≤ 2 * ((d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.p) := hprin
      _ ≤ 2 * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.p) := by
        have hpow := Real.one_le_rpow hL hε.le
        nlinarith
      _ ≤ 2 * (d.L : ℝ) ^ ε * G := by gcongr
  calc
    ‖d.trilinearSum u v w‖ / (d.L : ℝ) ^ (3 / 2 : ℝ) ≤
        ((d.L : ℝ) ^ 3 / d.N +
          Real.sqrt d.p / d.N * (C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 3 + S))) /
          (d.L : ℝ) ^ (3 / 2 : ℝ) :=
      (div_le_div_iff_of_pos_right h15).2 hbase
    _ = (d.L : ℝ) ^ 3 / d.N / (d.L : ℝ) ^ (3 / 2 : ℝ) +
        (Real.sqrt d.p / d.N * (C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 3 + S))) /
          (d.L : ℝ) ^ (3 / 2 : ℝ) := by rw [add_div]
    _ ≤ 2 * (d.L : ℝ) ^ ε * G + 2 * C * (d.L : ℝ) ^ ε * G :=
      add_le_add hprincipal hnonprinBound
    _ = (2 + 2 * C) * (d.L : ℝ) ^ ε * G := by ring

/-- Proposition 1.4, as a deduction from the truncated third moment. -/
theorem generalUpperBound_of_thirdMoment (H : UniformTruncatedThirdMomentStatement) :
    UniformGeneralUpperBoundStatement := by
  intro ε hε
  obtain ⟨C, hC, HC⟩ := normalized_trilinear_le_of_thirdMoment H ε hε
  refine ⟨C, hC, ?_⟩
  intro d hd
  obtain ⟨u, v, w, hQ⟩ := Q_attained d
  rw [M, hQ]
  exact HC d hd u v w

/-- Proposition 1.4 directly from the named CGL premise. -/
theorem generalUpperBound_of_cgl (H : CGLAllCasesStatement) :
    UniformGeneralUpperBoundStatement :=
  generalUpperBound_of_thirdMoment (uniformTruncatedThirdMoment_of_cgl H)



/-! Integrated small/large sets. -/

/-- The fixed small-coefficient exponent `η = 1/20`. -/
def eta : ℝ := 1 / 20

/-- One small-coefficient set `S_a`. -/
def smallSet (d : Data) (a : Weight d.L) :
    Finset {χ : DirichletCharacter ℂ d.p // χ ≠ 1} :=
  Finset.univ.filter fun χ => ‖d.x a χ.1‖ ≤ (d.L : ℝ) ^ (-eta)

/-- The discarded union of small-coefficient sets. -/
def smallUnion (d : Data) (u v w : Weight d.L) :
    Finset {χ : DirichletCharacter ℂ d.p // χ ≠ 1} :=
  d.smallSet u ∪ d.smallSet v ∪ d.smallSet w

/-- The simultaneously large set `F` in (3.4). -/
def simultaneousLargeSet (d : Data) (u v w : Weight d.L) :
    Finset {χ : DirichletCharacter ℂ d.p // χ ≠ 1} :=
  Finset.univ.filter fun χ =>
    (d.L : ℝ) ^ (-eta) < min ‖d.x u χ.1‖ (min ‖d.x v χ.1‖ ‖d.x w χ.1‖)

lemma mem_simultaneousLargeSet_iff (d : Data) (u v w : Weight d.L)
    (χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}) :
    χ ∈ d.simultaneousLargeSet u v w ↔
      χ ∉ d.smallSet u ∧ χ ∉ d.smallSet v ∧ χ ∉ d.smallSet w := by
  simp only [simultaneousLargeSet, smallSet, Finset.mem_filter, Finset.mem_univ,
    true_and, not_le, lt_min_iff]

lemma simultaneousLargeSet_eq_compl (d : Data) (u v w : Weight d.L) :
    d.simultaneousLargeSet u v w = (d.smallUnion u v w)ᶜ := by
  classical
  ext χ
  rw [Finset.mem_compl]
  have hlarge (h : χ ∈ d.simultaneousLargeSet u v w) :
      (d.L : ℝ) ^ (-eta) < min ‖d.x u χ.1‖ (min ‖d.x v χ.1‖ ‖d.x w χ.1‖) :=
    (Finset.mem_filter.1 h).2
  constructor
  · intro hF hU
    have hmin := hlarge hF
    have hu : (d.L : ℝ) ^ (-eta) < ‖d.x u χ.1‖ := hmin.trans_le (min_le_left _ _)
    have hv : (d.L : ℝ) ^ (-eta) < ‖d.x v χ.1‖ :=
      hmin.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hw : (d.L : ℝ) ^ (-eta) < ‖d.x w χ.1‖ :=
      hmin.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rcases Finset.mem_union.1 hU with huv | hw'
    · rcases Finset.mem_union.1 huv with hu' | hv'
      · exact (not_le_of_gt hu) (Finset.mem_filter.1 hu').2
      · exact (not_le_of_gt hv) (Finset.mem_filter.1 hv').2
    · exact (not_le_of_gt hw) (Finset.mem_filter.1 hw').2
  · intro hNot
    apply Finset.mem_filter.2
    refine ⟨Finset.mem_univ _, ?_⟩
    have hu : (d.L : ℝ) ^ (-eta) < ‖d.x u χ.1‖ := by
      by_contra! h
      apply hNot
      apply Finset.mem_union.2
      left
      apply Finset.mem_union.2
      left
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    have hv : (d.L : ℝ) ^ (-eta) < ‖d.x v χ.1‖ := by
      by_contra! h
      apply hNot
      apply Finset.mem_union.2
      left
      apply Finset.mem_union.2
      right
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    have hw : (d.L : ℝ) ^ (-eta) < ‖d.x w χ.1‖ := by
      by_contra! h
      apply hNot
      apply Finset.mem_union.2
      right
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    exact (lt_min_iff).2 ⟨hu, (lt_min_iff).2 ⟨hv, hw⟩⟩

lemma D_eq_x_mul_L (d : Data) (a : Weight d.L) (χ : DirichletCharacter ℂ d.p) :
    d.D a χ = d.x a χ * (d.L : ℂ) := by
  rw [x]
  have hL : (d.L : ℂ) ≠ 0 := by exact_mod_cast d.hL.ne'
  field_simp

lemma norm_D_eq_L_norm_x (d : Data) (a : Weight d.L) (χ : DirichletCharacter ℂ d.p) :
    ‖d.D a χ‖ = (d.L : ℝ) * ‖d.x a χ‖ := by
  rw [D_eq_x_mul_L, norm_mul, Complex.norm_natCast]
  ring

lemma L_mul_neg_eta (d : Data) :
    (d.L : ℝ) * (d.L : ℝ) ^ (-eta) = (d.L : ℝ) ^ (1 - eta) := by
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  calc
    _ = (d.L : ℝ) ^ (1 : ℝ) * (d.L : ℝ) ^ (-eta) := by rw [Real.rpow_one]
    _ = (d.L : ℝ) ^ ((1 : ℝ) + -eta) := (Real.rpow_add hL _ _).symm
    _ = _ := by rw [sub_eq_add_neg]

lemma smallSet_subset_truncated (d : Data) (a : Weight d.L) :
    d.smallSet a ⊆ d.truncatedSet a ((d.L : ℝ) ^ (1 - eta)) := by
  intro χ hχ
  apply Finset.mem_filter.2
  refine ⟨Finset.mem_univ _, ?_⟩
  have h := (Finset.mem_filter.1 hχ).2
  rw [norm_D_eq_L_norm_x, ← L_mul_neg_eta]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

lemma one_le_cutoff (d : Data) (hL : 1 ≤ (d.L : ℝ)) :
    1 ≤ (d.L : ℝ) ^ (1 - eta) := by
  apply Real.one_le_rpow hL
  dsimp [eta]
  norm_num

lemma cutoff_le_L (d : Data) (hL : 1 ≤ (d.L : ℝ)) :
    (d.L : ℝ) ^ (1 - eta) ≤ (d.L : ℝ) := by
  have h := Real.rpow_le_rpow_of_exponent_le hL
    (show (1 - eta) ≤ (1 : ℝ) by dsimp [eta]; norm_num)
  simpa using h

/-- Fixed-loss third-moment estimate on `S_a`, normalised by `L^3`. -/
lemma smallSet_thirdMoment_fixed (d : Data) (a : Weight d.L) {C ε : ℝ}
    (HT : ∀ Y : ℝ, 1 ≤ Y → Y ≤ (d.L : ℝ) →
      (∑ χ ∈ d.truncatedSet a Y, ‖d.D a χ.1‖ ^ 3) ≤
        C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 2 * Y +
          Real.sqrt (d.A * ((d.p : ℝ) * d.L)))) :
    (∑ χ ∈ d.smallSet a, ‖d.x a χ.1‖ ^ 3) ≤
      C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ (-eta) + d.E) := by
  classical
  have hL : (1 : ℝ) ≤ d.L := by exact_mod_cast d.hL
  have h := HT ((d.L : ℝ) ^ (1 - eta)) (one_le_cutoff d hL) (cutoff_le_L d hL)
  have hsubset := Finset.sum_le_sum_of_subset_of_nonneg (smallSet_subset_truncated d a)
    (f := fun χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1} => ‖d.D a χ.1‖ ^ 3)
    (by intros; positivity)
  have hD : (∑ χ ∈ d.smallSet a, ‖d.D a χ.1‖ ^ 3) ≤
      C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 2 * (d.L : ℝ) ^ (1 - eta) +
        Real.sqrt (d.A * ((d.p : ℝ) * d.L))) := hsubset.trans h
  have hnorm (χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}) :
      ‖d.D a χ.1‖ ^ 3 = (d.L : ℝ) ^ 3 * ‖d.x a χ.1‖ ^ 3 := by
    rw [norm_D_eq_L_norm_x]
    ring
  simp_rw [hnorm] at hD
  rw [← Finset.mul_sum] at hD
  have hL3 : 0 < (d.L : ℝ) ^ 3 := by positivity
  have hdiv : (∑ χ ∈ d.smallSet a, ‖d.x a χ.1‖ ^ 3) ≤
      (C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 2 * (d.L : ℝ) ^ (1 - eta) +
        Real.sqrt (d.A * ((d.p : ℝ) * d.L)))) / (d.L : ℝ) ^ 3 :=
    (le_div_iff₀ hL3).2 (by simpa only [mul_comm] using hD)
  have hid : (C * (d.L : ℝ) ^ ε *
      ((d.L : ℝ) ^ 2 * (d.L : ℝ) ^ (1 - eta) +
        Real.sqrt (d.A * ((d.p : ℝ) * d.L)))) / (d.L : ℝ) ^ 3 =
      C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ (-eta) + d.E) := by
    rw [E]
    have hcut : (d.L : ℝ) ^ 2 * (d.L : ℝ) ^ (1 - eta) / (d.L : ℝ) ^ 3 =
        (d.L : ℝ) ^ (-eta) := by
      calc
        _ = ((d.L : ℝ) ^ (1 - eta)) / d.L := by field_simp
        _ = ((d.L : ℝ) ^ (1 - eta)) / (d.L : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub (by exact_mod_cast d.hL : (0 : ℝ) < d.L)]; norm_num
    calc
      _ = C * (d.L : ℝ) ^ ε *
        (((d.L : ℝ) ^ 2 * (d.L : ℝ) ^ (1 - eta)) / (d.L : ℝ) ^ 3 +
          Real.sqrt (d.A * ((d.p : ℝ) * d.L)) / (d.L : ℝ) ^ 3) := by ring
      _ = _ := by rw [hcut]
  exact hdiv.trans_eq hid

/-- Full nonprincipal normalised third moment at `Y = L`. -/
lemma full_thirdMoment_fixed (d : Data) (a : Weight d.L) {C ε : ℝ}
    (HT : ∀ Y : ℝ, 1 ≤ Y → Y ≤ (d.L : ℝ) →
      (∑ χ ∈ d.truncatedSet a Y, ‖d.D a χ.1‖ ^ 3) ≤
        C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 2 * Y +
          Real.sqrt (d.A * ((d.p : ℝ) * d.L)))) :
    (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.x a χ.1‖ ^ 3) ≤
      C * (d.L : ℝ) ^ ε * (1 + d.E) := by
  classical
  have hL : (1 : ℝ) ≤ d.L := by exact_mod_cast d.hL
  have h := HT (d.L : ℝ) hL (by rfl)
  rw [truncatedSet_eq_univ_at_L] at h
  have hnorm (χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}) :
      ‖d.D a χ.1‖ ^ 3 = (d.L : ℝ) ^ 3 * ‖d.x a χ.1‖ ^ 3 := by
    rw [norm_D_eq_L_norm_x]
    ring
  simp_rw [hnorm] at h
  rw [← Finset.mul_sum] at h
  have hL3 : 0 < (d.L : ℝ) ^ 3 := by positivity
  have hdiv : (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.x a χ.1‖ ^ 3) ≤
      (C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 2 * d.L +
        Real.sqrt (d.A * ((d.p : ℝ) * d.L)))) / (d.L : ℝ) ^ 3 :=
    (le_div_iff₀ hL3).2 (by simpa only [mul_comm] using h)
  have hid : (C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 2 * d.L +
      Real.sqrt (d.A * ((d.p : ℝ) * d.L)))) / (d.L : ℝ) ^ 3 =
      C * (d.L : ℝ) ^ ε * (1 + d.E) := by
    rw [E]
    calc
      _ = C * (d.L : ℝ) ^ ε *
        (((d.L : ℝ) ^ 2 * d.L) / (d.L : ℝ) ^ 3 +
          Real.sqrt (d.A * ((d.p : ℝ) * d.L)) / (d.L : ℝ) ^ 3) := by ring
      _ = _ := by field_simp [hL3.ne']
  exact hdiv.trans_eq hid

/-- Every simultaneously large character is large on the first leg alone. -/
lemma simultaneousLargeSet_subset_largeValueSet (d : Data) (u v w : Weight d.L) :
    d.simultaneousLargeSet u v w ⊆ d.largeValueSet u ((d.L : ℝ) ^ (1 - eta)) := by
  intro χ hχ
  apply Finset.mem_filter.2
  refine ⟨Finset.mem_univ _, ?_⟩
  have h := (Finset.mem_filter.1 hχ).2
  have hu : (d.L : ℝ) ^ (-eta) < ‖d.x u χ.1‖ := lt_of_lt_of_le h (min_le_left _ _)
  rw [norm_D_eq_L_norm_x, ← L_mul_neg_eta]
  exact (mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _))

lemma largeValueBracket_cutoff (d : Data) :
    (d.L : ℝ) ^ 2 * ((d.L : ℝ) ^ (1 - eta)) ^ (-2 : ℝ) +
        d.A * ((d.L : ℝ) ^ (1 - eta)) ^ (-4 : ℝ) =
      (d.L : ℝ) ^ (2 * eta) + d.A * (d.L : ℝ) ^ (-4 + 4 * eta) := by
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  have hV2 : ((d.L : ℝ) ^ (1 - eta)) ^ (-2 : ℝ) =
      (d.L : ℝ) ^ ((1 - eta) * (-2)) := (Real.rpow_mul hL.le _ _).symm
  have hV4 : ((d.L : ℝ) ^ (1 - eta)) ^ (-4 : ℝ) =
      (d.L : ℝ) ^ ((1 - eta) * (-4)) := (Real.rpow_mul hL.le _ _).symm
  rw [hV2, hV4]
  have hfirst : (d.L : ℝ) ^ 2 * (d.L : ℝ) ^ ((1 - eta) * (-2)) =
      (d.L : ℝ) ^ (2 * eta) := by
    rw [← Real.rpow_natCast (d.L : ℝ) 2, ← Real.rpow_add hL]
    congr 1
    dsimp [eta]
    ring
  rw [hfirst]
  congr 2
  ring

/-- Fixed-loss cardinality bound (3.5), before the subcritical slack estimate. -/
lemma simultaneousLargeSet_card_fixed (d : Data) (u v w : Weight d.L) {C ε : ℝ}
    (HLV : ∀ V : ℝ, 0 < V → ((d.largeValueSet u V).card : ℝ) ≤
      C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 2 * V ^ (-2 : ℝ) + d.A * V ^ (-4 : ℝ))) :
    ((d.simultaneousLargeSet u v w).card : ℝ) ≤
      C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ (2 * eta) +
        d.A * (d.L : ℝ) ^ (-4 + 4 * eta)) := by
  have hcard : ((d.simultaneousLargeSet u v w).card : ℝ) ≤
      ((d.largeValueSet u ((d.L : ℝ) ^ (1 - eta))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (simultaneousLargeSet_subset_largeValueSet d u v w)
  have hV : 0 < (d.L : ℝ) ^ (1 - eta) := by
    apply Real.rpow_pos_of_pos
    exact_mod_cast d.hL
  exact hcard.trans ((HLV _ hV).trans_eq (by rw [largeValueBracket_cutoff]))

/-- Exact split into the discarded union and retained simultaneous large set. -/
lemma product_sum_smallUnion_add_largeSet (d : Data) (u v w : Weight d.L) :
    (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
      ‖d.x u χ.1‖ * ‖d.x v χ.1‖ * ‖d.x w χ.1‖) =
      (∑ χ ∈ d.smallUnion u v w, ‖d.x u χ.1‖ * ‖d.x v χ.1‖ * ‖d.x w χ.1‖) +
        ∑ χ ∈ d.simultaneousLargeSet u v w,
          ‖d.x u χ.1‖ * ‖d.x v χ.1‖ * ‖d.x w χ.1‖ := by
  classical
  rw [simultaneousLargeSet_eq_compl]
  simpa only [add_comm] using (Finset.sum_add_sum_compl (d.smallUnion u v w)
    (fun χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1} =>
      ‖d.x u χ.1‖ * ‖d.x v χ.1‖ * ‖d.x w χ.1‖)).symm

/-- Hölder with only the first moment restricted to `s`; the other two are full. -/
lemma sum_small_first_three_mul_le {ι : Type*} [Fintype ι] (s : Finset ι)
    (f g h : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hh : ∀ i, 0 ≤ h i) :
    (∑ i ∈ s, f i * g i * h i) ≤
      (∑ i ∈ s, f i ^ 3) ^ (1 / 3 : ℝ) *
        (∑ i : ι, g i ^ 3) ^ (1 / 3 : ℝ) *
          (∑ i : ι, h i ^ 3) ^ (1 / 3 : ℝ) := by
  have h₁ := sum_three_mul_le s f g h hf (fun i hi => hg i) (fun i hi => hh i)
  have hg' : (∑ i ∈ s, g i ^ 3) ≤ ∑ i : ι, g i ^ 3 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i hi hnot => pow_nonneg (hg i) _)
  have hh' : (∑ i ∈ s, h i ^ 3) ≤ ∑ i : ι, h i ^ 3 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i hi hnot => pow_nonneg (hh i) _)
  have hgpow := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i hi => pow_nonneg (hg i) _) hg'
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hhpow := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i hi => pow_nonneg (hh i) _) hh'
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hf0 : 0 ≤ ∑ i ∈ s, f i ^ 3 := Finset.sum_nonneg fun i hi => pow_nonneg (hf i hi) _
  have hh0 : 0 ≤ ∑ i ∈ s, h i ^ 3 := Finset.sum_nonneg fun i hi => pow_nonneg (hh i) _
  have hgfull : 0 ≤ ∑ i : ι, g i ^ 3 := Finset.sum_nonneg fun i _ => pow_nonneg (hg i) _
  have hAB : (∑ i ∈ s, f i ^ 3) ^ (1 / 3 : ℝ) *
      (∑ i ∈ s, g i ^ 3) ^ (1 / 3 : ℝ) ≤
        (∑ i ∈ s, f i ^ 3) ^ (1 / 3 : ℝ) *
          (∑ i : ι, g i ^ 3) ^ (1 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left hgpow (Real.rpow_nonneg hf0 (1 / 3 : ℝ))
  exact h₁.trans (mul_le_mul hAB hhpow (Real.rpow_nonneg hh0 (1 / 3 : ℝ))
    (mul_nonneg (Real.rpow_nonneg hf0 (1 / 3 : ℝ))
      (Real.rpow_nonneg hgfull (1 / 3 : ℝ))))

lemma smallUnion_product_le (d : Data) (u v w : Weight d.L) :
    (∑ χ ∈ d.smallUnion u v w, ‖d.x u χ.1‖ * ‖d.x v χ.1‖ * ‖d.x w χ.1‖) ≤
      ((∑ χ ∈ d.smallSet u, ‖d.x u χ.1‖ ^ 3) ^ (1 / 3 : ℝ) *
          (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.x v χ.1‖ ^ 3) ^ (1 / 3 : ℝ) *
            (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.x w χ.1‖ ^ 3) ^ (1 / 3 : ℝ) +
        (∑ χ ∈ d.smallSet v, ‖d.x v χ.1‖ ^ 3) ^ (1 / 3 : ℝ) *
          (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.x u χ.1‖ ^ 3) ^ (1 / 3 : ℝ) *
            (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.x w χ.1‖ ^ 3) ^ (1 / 3 : ℝ) +
        (∑ χ ∈ d.smallSet w, ‖d.x w χ.1‖ ^ 3) ^ (1 / 3 : ℝ) *
          (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.x u χ.1‖ ^ 3) ^ (1 / 3 : ℝ) *
            (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.x v χ.1‖ ^ 3) ^ (1 / 3 : ℝ)) := by
  classical
  have hu := sum_small_first_three_mul_le (d.smallSet u)
    (fun χ => ‖d.x u χ.1‖) (fun χ => ‖d.x v χ.1‖) (fun χ => ‖d.x w χ.1‖)
    (by intros; positivity) (by intros; positivity) (by intros; positivity)
  have hv := sum_small_first_three_mul_le (d.smallSet v)
    (fun χ => ‖d.x v χ.1‖) (fun χ => ‖d.x u χ.1‖) (fun χ => ‖d.x w χ.1‖)
    (by intros; positivity) (by intros; positivity) (by intros; positivity)
  have hw := sum_small_first_three_mul_le (d.smallSet w)
    (fun χ => ‖d.x w χ.1‖) (fun χ => ‖d.x u χ.1‖) (fun χ => ‖d.x v χ.1‖)
    (by intros; positivity) (by intros; positivity) (by intros; positivity)
  calc
    _ ≤ (∑ χ ∈ d.smallSet u ∪ d.smallSet v,
        ‖d.x u χ.1‖ * ‖d.x v χ.1‖ * ‖d.x w χ.1‖) +
        ∑ χ ∈ d.smallSet w, ‖d.x u χ.1‖ * ‖d.x v χ.1‖ * ‖d.x w χ.1‖ :=
      Finset.sum_union_le_of_nonneg _ _ _ (by intros; positivity)
    _ ≤ ((∑ χ ∈ d.smallSet u, ‖d.x u χ.1‖ * ‖d.x v χ.1‖ * ‖d.x w χ.1‖) +
        ∑ χ ∈ d.smallSet v, ‖d.x u χ.1‖ * ‖d.x v χ.1‖ * ‖d.x w χ.1‖) +
        ∑ χ ∈ d.smallSet w, ‖d.x u χ.1‖ * ‖d.x v χ.1‖ * ‖d.x w χ.1‖ := by
      gcongr
      exact Finset.sum_union_le_of_nonneg _ _ _ (by intros; positivity)
    _ ≤ _ := by
      have hv' : (∑ χ ∈ d.smallSet v, ‖d.x u χ.1‖ * ‖d.x v χ.1‖ * ‖d.x w χ.1‖) ≤
          (∑ χ ∈ d.smallSet v, ‖d.x v χ.1‖ ^ 3) ^ (1 / 3 : ℝ) *
            (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.x u χ.1‖ ^ 3) ^ (1 / 3 : ℝ) *
              (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.x w χ.1‖ ^ 3) ^ (1 / 3 : ℝ) := by
        convert hv using 1 <;> apply Finset.sum_congr rfl <;> intro χ hχ <;> ring
      have hw' : (∑ χ ∈ d.smallSet w, ‖d.x u χ.1‖ * ‖d.x v χ.1‖ * ‖d.x w χ.1‖) ≤
          (∑ χ ∈ d.smallSet w, ‖d.x w χ.1‖ ^ 3) ^ (1 / 3 : ℝ) *
            (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.x u χ.1‖ ^ 3) ^ (1 / 3 : ℝ) *
              (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.x v χ.1‖ ^ 3) ^ (1 / 3 : ℝ) := by
        convert hw using 1 <;> apply Finset.sum_congr rfl <;> intro χ hχ <;> ring
      exact add_le_add (add_le_add hu hv') hw'

/-- Uniform small-set third-moment estimate used in (3.2). -/
def UniformSmallThirdMomentStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ d : Data, FrozenRange d → ∀ a : Weight d.L,
      (∑ χ ∈ d.smallSet a, ‖d.x a χ.1‖ ^ 3) ≤
        C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ (-eta) + d.E)

/-- Uniform full nonprincipal third-moment estimate. -/
def UniformFullThirdMomentStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ d : Data, FrozenRange d → ∀ a : Weight d.L,
      (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.x a χ.1‖ ^ 3) ≤
        C * (d.L : ℝ) ^ ε * (1 + d.E)

theorem uniformSmallThirdMoment_of_thirdMoment (H : UniformTruncatedThirdMomentStatement) :
    UniformSmallThirdMomentStatement := by
  intro ε hε
  obtain ⟨C, hC, HC⟩ := H ε hε
  exact ⟨C, hC, fun d hd a => smallSet_thirdMoment_fixed d a (HC d hd a)⟩

theorem uniformFullThirdMoment_of_thirdMoment (H : UniformTruncatedThirdMomentStatement) :
    UniformFullThirdMomentStatement := by
  intro ε hε
  obtain ⟨C, hC, HC⟩ := H ε hε
  exact ⟨C, hC, fun d hd a => full_thirdMoment_fixed d a (HC d hd a)⟩



/-! Generic real-power comparison. -/
lemma rpow_div_le_rpow_of_le {x L a b c : ℝ}
    (hx : 0 ≤ x) (hL : 0 < L) (hxc : x ≤ L ^ c) (ha : 0 ≤ a) :
    x ^ a / L ^ b ≤ L ^ (c * a - b) := by
  calc
    x ^ a / L ^ b ≤ (L ^ c) ^ a / L ^ b := by
      apply (div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos hL b)).2
      exact Real.rpow_le_rpow hx hxc ha
    _ = L ^ (c * a) / L ^ b := by rw [Real.rpow_mul hL.le]
    _ = L ^ (c * a - b) := (Real.rpow_sub hL _ _).symm



/-! Integrated subcritical slack. -/

/-- `p ≤ L^(9/7-ε)`, with the endpoint excluded when `ε > 0`. -/
def SubcriticalRange (d : Data) (ε : ℝ) : Prop :=
  (d.p : ℝ) ≤ (d.L : ℝ) ^ (9 / 7 - ε)

lemma error_first_le_slack (d : Data) {ε : ℝ} (hε : 0 ≤ ε)
    (hd : SubcriticalRange d ε) :
    (d.p : ℝ) ^ (3 / 4 : ℝ) / d.L ≤ (d.L : ℝ) ^ (-1 / 28 - 3 * ε / 4) := by
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  calc
    _ = (d.p : ℝ) ^ (3 / 4 : ℝ) / (d.L : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ ≤ (d.L : ℝ) ^ ((9 / 7 - ε) * (3 / 4) - 1) :=
      rpow_div_le_rpow_of_le (Nat.cast_nonneg _) hL hd (by norm_num)
    _ = _ := by congr 1; ring

lemma error_second_le_slack (d : Data) {ε : ℝ} (hε : 0 ≤ ε)
    (hd : SubcriticalRange d ε) :
    (d.p : ℝ) ^ (7 / 6 : ℝ) / (d.L : ℝ) ^ (3 / 2 : ℝ) ≤
      (d.L : ℝ) ^ (-7 * ε / 6) := by
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  calc
    _ ≤ (d.L : ℝ) ^ ((9 / 7 - ε) * (7 / 6) - 3 / 2) :=
      rpow_div_le_rpow_of_le (Nat.cast_nonneg _) hL hd (by norm_num)
    _ = _ := by congr 1; ring

lemma error_third_le_slack (d : Data) {ε : ℝ} (hε : 0 ≤ ε)
    (hd : SubcriticalRange d ε) :
    (d.p : ℝ) / (d.L : ℝ) ^ (13 / 10 : ℝ) ≤ (d.L : ℝ) ^ (-1 / 70 - ε) := by
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  calc
    _ = (d.p : ℝ) ^ (1 : ℝ) / (d.L : ℝ) ^ (13 / 10 : ℝ) := by rw [Real.rpow_one]
    _ ≤ (d.L : ℝ) ^ ((9 / 7 - ε) * 1 - 13 / 10) :=
      rpow_div_le_rpow_of_le (Nat.cast_nonneg _) hL hd (by norm_num)
    _ = _ := by congr 1; ring

/-- The explicit slack in (3.1). -/
theorem errorTerms_le_slack (d : Data) {ε : ℝ} (hε : 0 ≤ ε)
    (hd : SubcriticalRange d ε) :
    d.errorTerms ≤ (d.L : ℝ) ^ (-1 / 28 - 3 * ε / 4) +
      (d.L : ℝ) ^ (-7 * ε / 6) + (d.L : ℝ) ^ (-1 / 70 - ε) := by
  exact add_le_add (add_le_add (error_first_le_slack d hε hd)
    (error_second_le_slack d hε hd)) (error_third_le_slack d hε hd)

theorem E_le_slack (d : Data) {ε : ℝ} (hε : 0 ≤ ε)
    (hd : SubcriticalRange d ε) :
    d.E ≤ (d.L : ℝ) ^ (-1 / 28 - 3 * ε / 4) +
      (d.L : ℝ) ^ (-7 * ε / 6) + (d.L : ℝ) ^ (-1 / 70 - ε) :=
  (E_le_errorTerms d).trans (errorTerms_le_slack d hε hd)

lemma A_div_L4_eq (d : Data) :
    d.A / (d.L : ℝ) ^ 4 =
      (d.p : ℝ) ^ (1 / 2 : ℝ) / d.L +
        (d.p : ℝ) ^ (4 / 3 : ℝ) / (d.L : ℝ) ^ 2 +
          (d.p : ℝ) / (d.L : ℝ) ^ (8 / 5 : ℝ) := by
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  rw [A]
  have h₁ : (d.p : ℝ) ^ (1 / 2 : ℝ) * (d.L : ℝ) ^ 3 / (d.L : ℝ) ^ 4 =
      (d.p : ℝ) ^ (1 / 2 : ℝ) / d.L := by field_simp
  have h₂ : (d.p : ℝ) ^ (4 / 3 : ℝ) * (d.L : ℝ) ^ 2 / (d.L : ℝ) ^ 4 =
      (d.p : ℝ) ^ (4 / 3 : ℝ) / (d.L : ℝ) ^ 2 := by field_simp
  have h₃ : (d.p : ℝ) * (d.L : ℝ) ^ (12 / 5 : ℝ) / (d.L : ℝ) ^ 4 =
      (d.p : ℝ) / (d.L : ℝ) ^ (8 / 5 : ℝ) := by
    rw [← Real.rpow_natCast (d.L : ℝ) 4, mul_div_assoc, ← Real.rpow_sub hL]
    norm_num [Real.rpow_neg]
    simp only [div_eq_mul_inv]
  rw [add_div, add_div, h₁, h₂, h₃]

lemma A_div_L4_le_three (d : Data) {ε : ℝ} (hε : 0 ≤ ε)
    (hL1 : 1 ≤ (d.L : ℝ)) (hd : SubcriticalRange d ε) :
    d.A / (d.L : ℝ) ^ 4 ≤ 3 * (d.L : ℝ) ^ (-2 / 7 : ℝ) := by
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  rw [A_div_L4_eq]
  have h₁ : (d.p : ℝ) ^ (1 / 2 : ℝ) / d.L ≤ (d.L : ℝ) ^ (-2 / 7 : ℝ) := by
    calc
      _ = (d.p : ℝ) ^ (1 / 2 : ℝ) / (d.L : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ (d.L : ℝ) ^ ((9 / 7 - ε) * (1 / 2) - 1) :=
        rpow_div_le_rpow_of_le (Nat.cast_nonneg _) hL hd (by norm_num)
      _ ≤ (d.L : ℝ) ^ (-2 / 7 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le hL1
        linarith
  have h₂ : (d.p : ℝ) ^ (4 / 3 : ℝ) / (d.L : ℝ) ^ 2 ≤ (d.L : ℝ) ^ (-2 / 7 : ℝ) := by
    calc
      _ = (d.p : ℝ) ^ (4 / 3 : ℝ) / (d.L : ℝ) ^ (2 : ℝ) := by
        norm_num [Real.rpow_natCast]
      _ ≤ (d.L : ℝ) ^ ((9 / 7 - ε) * (4 / 3) - 2) :=
        rpow_div_le_rpow_of_le (Nat.cast_nonneg _) hL hd (by norm_num)
      _ ≤ (d.L : ℝ) ^ (-2 / 7 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le hL1
        linarith
  have h₃ : (d.p : ℝ) / (d.L : ℝ) ^ (8 / 5 : ℝ) ≤ (d.L : ℝ) ^ (-2 / 7 : ℝ) := by
    calc
      _ = (d.p : ℝ) ^ (1 : ℝ) / (d.L : ℝ) ^ (8 / 5 : ℝ) := by rw [Real.rpow_one]
      _ ≤ (d.L : ℝ) ^ ((9 / 7 - ε) * 1 - 8 / 5) :=
        rpow_div_le_rpow_of_le (Nat.cast_nonneg _) hL hd (by norm_num)
      _ ≤ (d.L : ℝ) ^ (-2 / 7 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le hL1
        linarith
  nlinarith

/-- The simplified subcritical cardinality bound (3.5). -/
theorem simultaneousLargeSet_card_subcritical (d : Data) (u v w : Weight d.L)
    {C ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hL1 : 1 ≤ (d.L : ℝ))
    (hC : 0 ≤ C) (hd : SubcriticalRange d δ)
    (HLV : ∀ V : ℝ, 0 < V → ((d.largeValueSet u V).card : ℝ) ≤
      C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ 2 * V ^ (-2 : ℝ) + d.A * V ^ (-4 : ℝ))) :
    ((d.simultaneousLargeSet u v w).card : ℝ) ≤
      4 * C * (d.L : ℝ) ^ (1 / 10 + ε) := by
  have hcard := simultaneousLargeSet_card_fixed d u v w HLV
  have hA := A_div_L4_le_three d hδ hL1 hd
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  have hsecond : d.A * (d.L : ℝ) ^ (-4 + 4 * eta) ≤
      3 * (d.L : ℝ) ^ (-3 / 35 : ℝ) := by
    have hid : d.A * (d.L : ℝ) ^ (-4 + 4 * eta) =
        (d.A / (d.L : ℝ) ^ 4) * (d.L : ℝ) ^ (4 * eta) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast (d.L : ℝ) 4,
        ← Real.rpow_neg hL.le, mul_assoc, ← Real.rpow_add hL]
      congr 1
    rw [hid]
    calc
      _ ≤ (3 * (d.L : ℝ) ^ (-2 / 7 : ℝ)) * (d.L : ℝ) ^ (4 * eta) := by
        exact mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hL.le _)
      _ = 3 * ((d.L : ℝ) ^ (-2 / 7 : ℝ) * (d.L : ℝ) ^ (4 * eta)) := by ring
      _ = 3 * (d.L : ℝ) ^ ((-2 / 7 : ℝ) + 4 * eta) := by
        rw [← Real.rpow_add hL]
      _ = 3 * (d.L : ℝ) ^ (-3 / 35 : ℝ) := by
        congr 1
        dsimp [eta]
        ring
  have hsmall : (d.L : ℝ) ^ (-3 / 35 : ℝ) ≤ (d.L : ℝ) ^ (2 * eta) := by
    apply Real.rpow_le_rpow_of_exponent_le hL1
    dsimp [eta]
    norm_num
  have hsum : (d.L : ℝ) ^ (2 * eta) + d.A * (d.L : ℝ) ^ (-4 + 4 * eta) ≤
      4 * (d.L : ℝ) ^ (2 * eta) := by linarith
  calc
    _ ≤ C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ (2 * eta) +
        d.A * (d.L : ℝ) ^ (-4 + 4 * eta)) := hcard
    _ ≤ C * (d.L : ℝ) ^ ε * (4 * (d.L : ℝ) ^ (2 * eta)) := by
      exact mul_le_mul_of_nonneg_left hsum
        (mul_nonneg hC (Real.rpow_nonneg hL.le _))
    _ = 4 * C * ((d.L : ℝ) ^ ε * (d.L : ℝ) ^ (2 * eta)) := by ring
    _ = 4 * C * (d.L : ℝ) ^ (ε + 2 * eta) := by rw [← Real.rpow_add hL]
    _ = 4 * C * (d.L : ℝ) ^ (1 / 10 + ε) := by
      congr 1
      dsimp [eta]
      ring



/-! Integrated finite T-upper decomposition. -/



lemma nonprincipal_character_term_norm_x_eq (d : Data) (u v w : Weight d.L) :
    (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
      ‖d.charCoefficient χ.1 * d.D u χ.1 * d.D v χ.1 * d.D w χ.1‖) =
      Real.sqrt d.p / d.N * (d.L : ℝ) ^ 3 *
        ∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
          ‖d.x u χ.1‖ * ‖d.x v χ.1‖ * ‖d.x w χ.1‖ := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ hχ
  rw [norm_mul, norm_mul, norm_mul, Character.norm_charCoefficient_of_ne_one d χ.1 χ.2,
    norm_D_eq_L_norm_x, norm_D_eq_L_norm_x, norm_D_eq_L_norm_x]
  ring

lemma normalized_upper_algebra (d : Data) (S : ℝ) :
    ((d.L : ℝ) ^ 3 / d.N + Real.sqrt d.p / d.N * (d.L : ℝ) ^ 3 * S) / d.Q0 =
      1 / Real.sqrt d.N + Real.sqrt ((d.p : ℝ) / d.N) * S := by
  have hN : (0 : ℝ) < d.N := by exact_mod_cast Character.N_pos d
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  have hsN : 0 < Real.sqrt d.N := Real.sqrt_pos.2 hN
  have hL3 : (d.L : ℝ) ^ 3 ≠ 0 := by positivity
  rw [Q0, Real.sqrt_div hp.le]
  field_simp [hL3, hN.ne', hsN.ne']
  rw [Real.sq_sqrt hN.le]
  ring

/-- Exact finite precursor to (3.9), with no asymptotic error term. -/
theorem trilinear_norm_div_Q0_le_smallUnion_add_largeSet (d : Data) (u v w : Weight d.L) :
    ‖d.trilinearSum u v w‖ / d.Q0 ≤
      1 / Real.sqrt d.N + Real.sqrt ((d.p : ℝ) / d.N) *
        ((∑ χ ∈ d.smallUnion u v w, ‖d.x u χ.1‖ * ‖d.x v χ.1‖ * ‖d.x w χ.1‖) +
          ∑ χ ∈ d.simultaneousLargeSet u v w,
            ‖d.x u χ.1‖ * ‖d.x v χ.1‖ * ‖d.x w χ.1‖) := by
  classical
  rw [Character.trilinear_character_expansion, character_sum_split]
  have htriangle :
      ‖d.charCoefficient 1 * d.D u 1 * d.D v 1 * d.D w 1 +
        ∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
          d.charCoefficient χ.1 * d.D u χ.1 * d.D v χ.1 * d.D w χ.1‖ ≤
      ‖d.charCoefficient 1 * d.D u 1 * d.D v 1 * d.D w 1‖ +
        ∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
          ‖d.charCoefficient χ.1 * d.D u χ.1 * d.D v χ.1 * d.D w χ.1‖ := by
    calc
      _ ≤ ‖d.charCoefficient 1 * d.D u 1 * d.D v 1 * d.D w 1‖ +
          ‖∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
            d.charCoefficient χ.1 * d.D u χ.1 * d.D v χ.1 * d.D w χ.1‖ := norm_add_le _ _
      _ ≤ _ := by
        gcongr
        exact norm_sum_le _ _
  rw [nonprincipal_character_term_norm_x_eq, product_sum_smallUnion_add_largeSet] at htriangle
  have hQ := Q0_pos d
  calc
    _ ≤ (‖d.charCoefficient 1 * d.D u 1 * d.D v 1 * d.D w 1‖ +
        Real.sqrt d.p / d.N * (d.L : ℝ) ^ 3 *
          ((∑ χ ∈ d.smallUnion u v w, ‖d.x u χ.1‖ * ‖d.x v χ.1‖ * ‖d.x w χ.1‖) +
            ∑ χ ∈ d.simultaneousLargeSet u v w,
              ‖d.x u χ.1‖ * ‖d.x v χ.1‖ * ‖d.x w χ.1‖)) / d.Q0 :=
      (div_le_div_iff_of_pos_right hQ).2 htriangle
    _ ≤ ((d.L : ℝ) ^ 3 / d.N + Real.sqrt d.p / d.N * (d.L : ℝ) ^ 3 *
          ((∑ χ ∈ d.smallUnion u v w, ‖d.x u χ.1‖ * ‖d.x v χ.1‖ * ‖d.x w χ.1‖) +
            ∑ χ ∈ d.simultaneousLargeSet u v w,
              ‖d.x u χ.1‖ * ‖d.x v χ.1‖ * ‖d.x w χ.1‖)) / d.Q0 := by
      apply (div_le_div_iff_of_pos_right hQ).2
      gcongr
      exact principal_character_term_norm_le d u v w
    _ = _ := normalized_upper_algebra d _



/-! Integrated critical-range bounds. -/

/-- `p` is in a fixed constant-factor `L^(4/3)` range. -/
def CriticalRange (d : Data) (c₁ c₂ : ℝ) : Prop :=
  c₁ * (d.L : ℝ) ^ (4 / 3 : ℝ) ≤ (d.p : ℝ) ∧
    (d.p : ℝ) ≤ c₂ * (d.L : ℝ) ^ (4 / 3 : ℝ)

lemma Q0_div_L15 (d : Data) : d.Q0 / (d.L : ℝ) ^ (3 / 2 : ℝ) =
    (d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.N := by
  have hN : (0 : ℝ) < d.N := by exact_mod_cast Character.N_pos d
  have h15 : 0 < (d.L : ℝ) ^ (3 / 2 : ℝ) := by
    apply Real.rpow_pos_of_pos
    exact_mod_cast d.hL
  rw [Q0]
  field_simp [h15.ne', (Real.sqrt_pos.2 hN).ne']
  rw [pow_two, L15_mul_L15]

/-- Unconditional lower exponent at the critical range. -/
theorem critical_lower_bound (d : Data) {c₁ c₂ : ℝ} (hc₂ : 0 < c₂)
    (hd : CriticalRange d c₁ c₂) :
    (Real.sqrt c₂)⁻¹ * (d.L : ℝ) ^ (5 / 6 : ℝ) ≤ d.M := by
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  have h15 : 0 < (d.L : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hL _
  have hN : (0 : ℝ) < d.N := by exact_mod_cast Character.N_pos d
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
  have hQ : d.Q0 / (d.L : ℝ) ^ (3 / 2 : ℝ) ≤ d.M := by
    exact (div_le_div_iff_of_pos_right h15).2 (Character.Q_lower_bound d)
  rw [Q0_div_L15] at hQ
  have hNp : (d.N : ℝ) ≤ (d.p : ℝ) := N_real_le_p d
  have hNp15 : (d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.p ≤
      (d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.N := by
    apply div_le_div_of_nonneg_left h15.le (Real.sqrt_pos.2 hN)
    exact Real.sqrt_le_sqrt hNp
  have hsp : Real.sqrt d.p ≤ Real.sqrt c₂ * (d.L : ℝ) ^ (2 / 3 : ℝ) := by
    have h := Real.sqrt_le_sqrt hd.2
    have hpow : Real.sqrt ((d.L : ℝ) ^ (4 / 3 : ℝ)) = (d.L : ℝ) ^ (2 / 3 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]
      congr 1
      ring
    rw [Real.sqrt_mul hc₂.le, hpow] at h
    exact h
  have hden : 0 < Real.sqrt c₂ * (d.L : ℝ) ^ (2 / 3 : ℝ) :=
    mul_pos (Real.sqrt_pos.2 hc₂) (Real.rpow_pos_of_pos hL _)
  have hcomp : (Real.sqrt c₂)⁻¹ * (d.L : ℝ) ^ (5 / 6 : ℝ) ≤
      (d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.p := by
    have hdiv : (d.L : ℝ) ^ (3 / 2 : ℝ) / (Real.sqrt c₂ * (d.L : ℝ) ^ (2 / 3 : ℝ)) ≤
        (d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.p :=
      div_le_div_of_nonneg_left h15.le (Real.sqrt_pos.2 hp) hsp
    have hid : (d.L : ℝ) ^ (3 / 2 : ℝ) / (Real.sqrt c₂ * (d.L : ℝ) ^ (2 / 3 : ℝ)) =
        (Real.sqrt c₂)⁻¹ * (d.L : ℝ) ^ (5 / 6 : ℝ) := by
      calc
        _ = (Real.sqrt c₂)⁻¹ * ((d.L : ℝ) ^ (3 / 2 : ℝ) / (d.L : ℝ) ^ (2 / 3 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_sub hL]; norm_num
    exact hid ▸ hdiv
  exact hcomp.trans (hNp15.trans hQ)

lemma critical_p_rpow_le (d : Data) {c₂ a : ℝ} (hc₂ : 0 < c₂) (ha : 0 ≤ a)
    (hd : (d.p : ℝ) ≤ c₂ * (d.L : ℝ) ^ (4 / 3 : ℝ)) :
    (d.p : ℝ) ^ a ≤ c₂ ^ a * (d.L : ℝ) ^ (4 * a / 3) := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  calc
    _ ≤ (c₂ * (d.L : ℝ) ^ (4 / 3 : ℝ)) ^ a :=
      Real.rpow_le_rpow hp.le hd ha
    _ = c₂ ^ a * ((d.L : ℝ) ^ (4 / 3 : ℝ)) ^ a :=
      Real.mul_rpow hc₂.le (Real.rpow_nonneg hL.le _)
    _ = c₂ ^ a * (d.L : ℝ) ^ ((4 / 3 : ℝ) * a) := by
      rw [← Real.rpow_mul hL.le]
    _ = _ := by congr 2; ring

lemma critical_first_term_le (d : Data) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hd : CriticalRange d c₁ c₂) :
    (d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.p ≤
      (Real.sqrt c₁)⁻¹ * (d.L : ℝ) ^ (5 / 6 : ℝ) := by
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  have h15 : 0 < (d.L : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hL _
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
  have hsp : Real.sqrt c₁ * (d.L : ℝ) ^ (2 / 3 : ℝ) ≤ Real.sqrt d.p := by
    have h := Real.sqrt_le_sqrt hd.1
    have hpow : Real.sqrt ((d.L : ℝ) ^ (4 / 3 : ℝ)) = (d.L : ℝ) ^ (2 / 3 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]
      congr 1
      ring
    rw [Real.sqrt_mul hc₁.le, hpow] at h
    exact h
  have hden : 0 < Real.sqrt c₁ * (d.L : ℝ) ^ (2 / 3 : ℝ) :=
    mul_pos (Real.sqrt_pos.2 hc₁) (Real.rpow_pos_of_pos hL _)
  have hdiv := div_le_div_of_nonneg_left h15.le hden hsp
  have hid : (d.L : ℝ) ^ (3 / 2 : ℝ) / (Real.sqrt c₁ * (d.L : ℝ) ^ (2 / 3 : ℝ)) =
      (Real.sqrt c₁)⁻¹ * (d.L : ℝ) ^ (5 / 6 : ℝ) := by
    calc
      _ = (Real.sqrt c₁)⁻¹ * ((d.L : ℝ) ^ (3 / 2 : ℝ) / (d.L : ℝ) ^ (2 / 3 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_sub hL]; norm_num
  exact hid ▸ hdiv

lemma critical_second_term_le (d : Data) {c₁ c₂ : ℝ} (hc₂ : 0 < c₂)
    (hd : CriticalRange d c₁ c₂) :
    (d.L : ℝ) ^ (1 / 2 : ℝ) * (d.p : ℝ) ^ (1 / 4 : ℝ) ≤
      c₂ ^ (1 / 4 : ℝ) * (d.L : ℝ) ^ (5 / 6 : ℝ) := by
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  have h := critical_p_rpow_le d hc₂ (by norm_num : (0 : ℝ) ≤ 1 / 4) hd.2
  have hpow : (4 : ℝ) * (1 / 4) / 3 = 1 / 3 := by norm_num
  rw [hpow] at h
  calc
    _ ≤ (d.L : ℝ) ^ (1 / 2 : ℝ) * (c₂ ^ (1 / 4 : ℝ) * (d.L : ℝ) ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hL.le _)
    _ = c₂ ^ (1 / 4 : ℝ) * ((d.L : ℝ) ^ (1 / 2 : ℝ) * (d.L : ℝ) ^ (1 / 3 : ℝ)) := by ring
    _ = c₂ ^ (1 / 4 : ℝ) * (d.L : ℝ) ^ ((1 / 2 : ℝ) + 1 / 3) := by
      rw [← Real.rpow_add hL]
    _ = _ := by congr 2; ring

lemma critical_fourth_term_le (d : Data) {c₁ c₂ : ℝ} (hc₂ : 0 < c₂)
    (hd : CriticalRange d c₁ c₂) :
    (d.L : ℝ) ^ (1 / 5 : ℝ) * (d.p : ℝ) ^ (1 / 2 : ℝ) ≤
      c₂ ^ (1 / 2 : ℝ) * (d.L : ℝ) ^ (13 / 15 : ℝ) := by
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  have h := critical_p_rpow_le d hc₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) hd.2
  have hpow : (4 : ℝ) * (1 / 2) / 3 = 2 / 3 := by norm_num
  rw [hpow] at h
  calc
    _ ≤ (d.L : ℝ) ^ (1 / 5 : ℝ) * (c₂ ^ (1 / 2 : ℝ) * (d.L : ℝ) ^ (2 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hL.le _)
    _ = c₂ ^ (1 / 2 : ℝ) * ((d.L : ℝ) ^ (1 / 5 : ℝ) * (d.L : ℝ) ^ (2 / 3 : ℝ)) := by ring
    _ = c₂ ^ (1 / 2 : ℝ) * (d.L : ℝ) ^ ((1 / 5 : ℝ) + 2 / 3) := by
      rw [← Real.rpow_add hL]
    _ = _ := by congr 2; ring

lemma generalTerms_le_critical (d : Data) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hd : CriticalRange d c₁ c₂) :
    d.generalTerms ≤
      ((Real.sqrt c₁)⁻¹ + c₂ ^ (1 / 4 : ℝ) + c₂ ^ (2 / 3 : ℝ) + c₂ ^ (1 / 2 : ℝ)) *
        (d.L : ℝ) ^ (8 / 9 : ℝ) := by
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  have hL1 : (1 : ℝ) ≤ d.L := by exact_mod_cast d.hL
  have h₁ := (critical_first_term_le d hc₁ hd).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (5 / 6 : ℝ) ≤ 8 / 9))
      (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  have h₂ := (critical_second_term_le d hc₂ hd).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (5 / 6 : ℝ) ≤ 8 / 9))
      (Real.rpow_nonneg hc₂.le _))
  have h₃ := critical_p_rpow_le d hc₂ (by norm_num : (0 : ℝ) ≤ 2 / 3) hd.2
  have hexp : (4 : ℝ) * (2 / 3) / 3 = 8 / 9 := by norm_num
  rw [hexp] at h₃
  have h₄ := (critical_fourth_term_le d hc₂ hd).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (13 / 15 : ℝ) ≤ 8 / 9))
      (Real.rpow_nonneg hc₂.le _))
  dsimp [generalTerms]
  nlinarith

/-- The CGL-dependent upper half of the critical gap, with fixed `c₁,c₂`. -/
def CriticalUpperBoundStatement (c₁ c₂ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ d : Data, FrozenRange d → CriticalRange d c₁ c₂ →
      d.M ≤ C * (d.L : ℝ) ^ (8 / 9 + ε)

theorem criticalUpperBound_of_generalUpper (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (H : UniformGeneralUpperBoundStatement) : CriticalUpperBoundStatement c₁ c₂ := by
  intro ε hε
  obtain ⟨C₀, hC₀, HC₀⟩ := H ε hε
  let K := (Real.sqrt c₁)⁻¹ + c₂ ^ (1 / 4 : ℝ) + c₂ ^ (2 / 3 : ℝ) + c₂ ^ (1 / 2 : ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨C₀ * K, mul_nonneg hC₀ hK, ?_⟩
  intro d hdF hd
  have hbase := HC₀ d hdF
  have hG := generalTerms_le_critical d hc₁ hc₂ hd
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  calc
    d.M ≤ C₀ * (d.L : ℝ) ^ ε * d.generalTerms := hbase
    _ ≤ C₀ * (d.L : ℝ) ^ ε * (K * (d.L : ℝ) ^ (8 / 9 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hG (mul_nonneg hC₀ (Real.rpow_nonneg hL.le _))
    _ = C₀ * K * (d.L : ℝ) ^ (8 / 9 + ε) := by
      rw [Real.rpow_add hL]
      ring

theorem criticalUpperBound_of_cgl (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (H : CGLAllCasesStatement) : CriticalUpperBoundStatement c₁ c₂ :=
  criticalUpperBound_of_generalUpper c₁ c₂ hc₁ hc₂ (generalUpperBound_of_cgl H)

/-- Uniform simultaneous-large-set cardinality bound from (3.5). -/
def UniformLargeSetCardStatement (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ d : Data, SubcriticalRange d α → ∀ u v w : Weight d.L,
      ((d.simultaneousLargeSet u v w).card : ℝ) ≤ C * (d.L : ℝ) ^ (1 / 10 + ε)

theorem uniformLargeSetCard_of_largeValues {α : ℝ} (hα : 0 ≤ α)
    (H : UniformLargeValuesStatement) : UniformLargeSetCardStatement α := by
  intro ε hε
  obtain ⟨C, hC, HC⟩ := H ε hε
  refine ⟨4 * C, by positivity, ?_⟩
  intro d hd u v w
  have hL1 : (1 : ℝ) ≤ d.L := by exact_mod_cast d.hL
  have hdF : FrozenRange d :=
    hd.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  exact simultaneousLargeSet_card_subcritical d u v w hε.le hα hL1 hC hd (HC d hdF u)

theorem uniformLargeSetCard_of_cgl {α : ℝ} (hα : 0 ≤ α)
    (H : CGLAllCasesStatement) : UniformLargeSetCardStatement α :=
  uniformLargeSetCard_of_largeValues hα (uniformLargeValues_of_cgl H)

theorem uniformSmallThirdMoment_of_cgl (H : CGLAllCasesStatement) :
    UniformSmallThirdMomentStatement :=
  uniformSmallThirdMoment_of_thirdMoment (uniformTruncatedThirdMoment_of_cgl H)

theorem uniformFullThirdMoment_of_cgl (H : CGLAllCasesStatement) :
    UniformFullThirdMomentStatement :=
  uniformFullThirdMoment_of_thirdMoment (uniformTruncatedThirdMoment_of_cgl H)

end Data
end
end SATG
