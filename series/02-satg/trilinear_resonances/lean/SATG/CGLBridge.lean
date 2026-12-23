import SATG.L2CGL

/-!
KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz · 23 December 2026

The loss convention of Chen–Gupta–Li v2 §1.1 is eventual in qT.
Only the extension to small qT is proved in this file.
-/

namespace SATG
noncomputable section
set_option autoImplicit false

/-- The sole external analytic input. Both constants can depend on ε. -/
def CGLAsymptoticStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C X : ℝ, 0 ≤ C ∧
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
      X ≤ (q : ℝ) * T →
      (W.card : ℝ) ≤ C * ((q : ℝ) * T) ^ ε *
        ((ℓ : ℝ) ^ 2 * V ^ (-2 : ℝ) +
          ((q : ℝ) * T) ^ (1 / 2 : ℝ) * (ℓ : ℝ) ^ 3 * V ^ (-4 : ℝ) +
          (q : ℝ) ^ (4 / 3 : ℝ) * T * (ℓ : ℝ) ^ 2 * V ^ (-4 : ℝ) +
          (q : ℝ) * T * (ℓ : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ))

theorem cglPolynomial_norm_le {q ℓ : ℕ} [NeZero q] {a : ℕ → ℂ}
    (ha : ∀ n ∈ Finset.Ioc ℓ (2 * ℓ), ‖a n‖ ≤ 1)
    (t : ℝ) (χ : DirichletCharacter ℂ q) : ‖cglPolynomial ℓ q a t χ‖ ≤ ℓ := by
  unfold cglPolynomial
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Finset.Ioc ℓ (2 * ℓ), (1 : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn' : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1
      rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hn']
      simp only [Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero,
        zero_mul, sub_zero, Real.rpow_zero, mul_one]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha n hn)).trans (χ.norm_le_one _)
    _ = ℓ := by simp [Nat.card_Ioc, show 2 * ℓ - ℓ = ℓ by omega]

/-- Record a time by its unit bin and its character. Even q = 1 is allowed. -/
theorem cgl_packing {q : ℕ} [NeZero q] {T : ℝ} (hT : 1 ≤ T)
    (W : Finset (ℝ × DirichletCharacter ℂ q))
    (ht : ∀ z ∈ W, |z.1| ≤ T)
    (hs : ∀ z₁ ∈ W, ∀ z₂ ∈ W, z₁ ≠ z₂ →
        z₁.2 ≠ z₂.2 ∨ 1 ≤ |z₁.1 - z₂.1|) :
    (W.card : ℝ) ≤ 3 * (q * T) := by
  classical
  let f (z : ℝ × DirichletCharacter ℂ q) := (⌊z.1 + T⌋₊, z.2)
  have hW : W.card ≤ ((Finset.range (⌊2*T⌋₊ + 1)) ×ˢ
      (Finset.univ : Finset (DirichletCharacter ℂ q))).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro z hz
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_univ _⟩
      exact Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(abs_le.mp (ht z hz)).2] :
        z.1 + T ≤ 2 * T))
    · intro z hz w hw he
      by_contra hne
      have he₁ : ⌊z.1 + T⌋₊ = ⌊w.1 + T⌋₊ := congrArg Prod.fst he
      have he₂ : z.2 = w.2 := congrArg (fun x : ℕ × DirichletCharacter ℂ q => x.2) he
      have hsep := (hs z hz w hw hne).resolve_left (not_not.mpr he₂)
      have hz' := Nat.floor_le (by linarith [(abs_le.mp (ht z hz)).1] : 0 ≤ z.1 + T)
      have hw' := Nat.floor_le (by linarith [(abs_le.mp (ht w hw)).1] : 0 ≤ w.1 + T)
      have hz'' := Nat.lt_floor_add_one (z.1 + T)
      have hw'' := Nat.lt_floor_add_one (w.1 + T)
      rw [he₁] at hz' hz''
      exact (not_lt_of_ge hsep) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  rw [Finset.card_product, Finset.card_range, Finset.card_univ,
    ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at hW
  have hcard := hW.trans (Nat.mul_le_mul_left _ (Nat.totient_le q))
  calc
    (W.card : ℝ) ≤ ((⌊2*T⌋₊ : ℝ) + 1) * q := by exact_mod_cast hcard
    _ ≤ (3 * T) * q := mul_le_mul_of_nonneg_right
      (by linarith [Nat.floor_le (by linarith : 0 ≤ 2*T)]) (by positivity)
    _ = _ := by ring

/-- Extend an eventual estimate with a single enlarged constant. -/
theorem CGLAsymptoticStatement.toAll (H : CGLAsymptoticStatement) :
    CGLAllCasesStatement := by
  intro ε hε
  obtain ⟨C, X, hC, h⟩ := H ε hε
  let K := max C (3 * X)
  have hCK : C ≤ K := le_max_left _ _
  have hK := hC.trans hCK
  refine ⟨K, hK, ?_⟩
  intro q ℓ T V a W hq hℓ hT hV ha hp ht hs hv hlen
  have : NeZero q := ⟨hq.ne'⟩
  have hT0 : 0 < T := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqt : (1 : ℝ) ≤ q * T := one_le_mul_of_one_le_of_one_le hq1 hT
  by_cases hx : X ≤ q * T
  · exact (h q ℓ T V a W hq hℓ hT hV ha hp ht hs hv hlen hx).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK (by positivity))
        (by positivity))
  rcases W.eq_empty_or_nonempty with he | ⟨z, hz⟩
  · rw [he, Finset.card_empty, Nat.cast_zero]
    positivity
  have hvl := (hv z hz).trans (cglPolynomial_norm_le ha z.1 z.2)
  have h1 : 1 ≤ (ℓ : ℝ) ^ 2 * V ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hV.le, Real.rpow_two, ← div_eq_mul_inv]
    exact (one_le_div (by positivity : 0 < V ^ 2)).mpr
      (pow_le_pow_left₀ hV.le hvl 2)
  refine (cgl_packing hT W ht hs).trans ?_
  have hk' : 3 * ((q : ℝ) * T) ≤ K :=
    le_trans (mul_le_mul_of_nonneg_left (le_of_not_ge hx) (by norm_num)) (le_max_right _ _)
  refine hk'.trans ((le_mul_of_one_le_right hK (Real.one_le_rpow hqt hε.le)).trans ?_)
  refine le_mul_of_one_le_right (by positivity) ?_
  exact (((h1.trans (le_add_of_nonneg_right (by positivity))).trans
    (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity)))

end
end SATG
