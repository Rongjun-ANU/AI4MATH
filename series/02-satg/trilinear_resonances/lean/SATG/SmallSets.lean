import SATG.L2CGL
import SATG.L3Stability
import SATG.TrilinearBounds

open scoped BigOperators

namespace SATG
namespace Data

noncomputable section
set_option autoImplicit false

/- The fixed exponent `eta = 1/20` is supplied by `SATG.L2CGL`. -/

/-- Characters on which one leg is small. -/
def smallCoefficients (d : Data) (a : Weight d.L) : LargeSet d :=
  (nonprincipalCharacters d).filter fun χ => ‖x d a χ‖ ≤ (d.L : ℝ) ^ (-eta)

/-- Characters on which all three legs are simultaneously large. -/
def simultaneousLarge (d : Data) (u v w : Weight d.L) : LargeSet d :=
  (nonprincipalCharacters d).filter fun χ =>
    (d.L : ℝ) ^ (-eta) < min ‖x d u χ‖ (min ‖x d v χ‖ ‖x d w χ‖)

lemma mem_smallCoefficients (d : Data) (a : Weight d.L) (χ : DirichletCharacter ℂ d.p) :
    χ ∈ smallCoefficients d a ↔ χ ≠ 1 ∧ ‖x d a χ‖ ≤ (d.L : ℝ) ^ (-eta) := by
  simp [smallCoefficients, nonprincipalCharacters]

lemma mem_simultaneousLarge (d : Data) (u v w : Weight d.L) (χ : DirichletCharacter ℂ d.p) :
    χ ∈ simultaneousLarge d u v w ↔ χ ≠ 1 ∧
      (d.L : ℝ) ^ (-eta) < min ‖x d u χ‖ (min ‖x d v χ‖ ‖x d w χ‖) := by
  simp [simultaneousLarge, nonprincipalCharacters]

lemma smallCoefficients_subset_nonprincipal (d : Data) (a : Weight d.L) :
    smallCoefficients d a ⊆ nonprincipalCharacters d := by
  exact Finset.filter_subset _ _

lemma simultaneousLarge_subset_nonprincipal (d : Data) (u v w : Weight d.L) :
    simultaneousLarge d u v w ⊆ nonprincipalCharacters d := by
  exact Finset.filter_subset _ _

/-- The discarded set is exactly the union of the three small-coefficient sets. -/
theorem discardedCharacters_eq_small_union (d : Data) (u v w : Weight d.L) :
    discardedCharacters d (simultaneousLarge d u v w) =
      (smallCoefficients d u ∪ smallCoefficients d v) ∪ smallCoefficients d w := by
  classical
  ext χ
  simp only [discardedCharacters, simultaneousLarge, smallCoefficients,
    nonprincipalCharacters, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union,
    Finset.mem_univ, true_and, lt_min_iff, not_lt]
  constructor
  · rintro ⟨hχ, hnot⟩
    have hmin : min ‖x d u χ‖ (min ‖x d v χ‖ ‖x d w χ‖) ≤ (d.L : ℝ) ^ (-eta) := by
      by_contra hm
      exact hnot ⟨hχ, by simpa using lt_of_not_ge hm⟩
    rcases min_le_iff.mp hmin with hu | hvw
    · exact Or.inl (Or.inl ⟨hχ, hu⟩)
    · rcases min_le_iff.mp hvw with hv | hw
      · exact Or.inl (Or.inr ⟨hχ, hv⟩)
      · exact Or.inr ⟨hχ, hw⟩
  · intro h
    rcases h with (hu | hv) | hw
    · obtain ⟨hχ, hu⟩ := hu
      refine ⟨hχ, ?_⟩
      rintro ⟨_, hc⟩
      exact (not_lt_of_ge hu) hc.1
    · obtain ⟨hχ, hv⟩ := hv
      refine ⟨hχ, ?_⟩
      rintro ⟨_, hc⟩
      exact (not_lt_of_ge hv) hc.2.1
    · obtain ⟨hχ, hw⟩ := hw
      refine ⟨hχ, ?_⟩
      rintro ⟨_, hc⟩
      exact (not_lt_of_ge hw) hc.2.2

/-- The discarded triple product is controlled by the three small-set sums. -/
theorem tripleProductSum_discarded_le (d : Data) (u v w : Weight d.L) :
    tripleProductSum d u v w (discardedCharacters d (simultaneousLarge d u v w)) ≤
      tripleProductSum d u v w (smallCoefficients d u) +
        tripleProductSum d u v w (smallCoefficients d v) +
          tripleProductSum d u v w (smallCoefficients d w) := by
  rw [discardedCharacters_eq_small_union, Finset.union_assoc]
  calc
    _ ≤ tripleProductSum d u v w (smallCoefficients d u) +
        tripleProductSum d u v w (smallCoefficients d v ∪ smallCoefficients d w) := by
      unfold tripleProductSum
      exact Finset.sum_union_le_of_nonneg (smallCoefficients d u)
        (smallCoefficients d v ∪ smallCoefficients d w)
        (fun χ => ‖x d u χ * x d v χ * x d w χ‖) (fun χ => norm_nonneg _)
    _ ≤ _ := by
      have h := Finset.sum_union_le_of_nonneg (smallCoefficients d v)
        (smallCoefficients d w)
        (fun χ => ‖x d u χ * x d v χ * x d w χ‖) (fun χ => norm_nonneg _)
      dsimp [tripleProductSum]
      linarith

/-- Plain-character form of C's truncated set. -/
def truncatedCharacters (d : Data) (a : Weight d.L) (Y : ℝ) : LargeSet d :=
  (nonprincipalCharacters d).filter fun χ => ‖D d a χ‖ ≤ Y

/-- Cubic moment of normalised transforms on a finite character set. -/
def thirdMoment (d : Data) (S : LargeSet d) (a : Weight d.L) : ℝ :=
  ∑ χ ∈ S, ‖x d a χ‖ ^ 3

/-- Cubic moment of unnormalised transforms on a finite character set. -/
def thirdMomentD (d : Data) (S : LargeSet d) (a : Weight d.L) : ℝ :=
  ∑ χ ∈ S, ‖D d a χ‖ ^ 3

lemma thirdMomentD_truncatedCharacters (d : Data) (a : Weight d.L) (Y : ℝ) :
    thirdMomentD d (truncatedCharacters d a Y) a =
      ∑ χ ∈ d.truncatedSet a Y, ‖D d a χ.1‖ ^ 3 := by
  classical
  unfold thirdMomentD truncatedCharacters truncatedSet
  apply Finset.sum_bij (fun χ hχ => ⟨χ, (mem_nonprincipalCharacters d χ).1
    (Finset.mem_filter.1 hχ).1⟩)
  · intro χ hχ
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hχ).2⟩
  · intro χ₁ hχ₁ χ₂ hχ₂ heq
    exact congrArg Subtype.val heq
  · intro χ hχ
    refine ⟨χ.1, ?_, ?_⟩
    · apply Finset.mem_filter.2
      exact ⟨(mem_nonprincipalCharacters d χ.1).2 χ.2, (Finset.mem_filter.1 hχ).2⟩
    · apply Subtype.ext
      rfl
  · intro χ hχ
    rfl

lemma L_cube_mul_neg_eta (d : Data) :
    (d.L : ℝ) ^ 3 * (d.L : ℝ) ^ (-eta) = (d.L : ℝ) ^ 2 * (d.L : ℝ) ^ (1 - eta) := by
  have hL : 0 < (d.L : ℝ) := by exact_mod_cast d.hL
  rw [← Real.rpow_natCast (d.L : ℝ) 3, ← Real.rpow_natCast (d.L : ℝ) 2,
    ← Real.rpow_add hL, ← Real.rpow_add hL]
  congr 1
  dsimp [eta]
  ring

lemma smallCoefficients_eq_truncatedCharacters (d : Data) (a : Weight d.L) :
    smallCoefficients d a = truncatedCharacters d a ((d.L : ℝ) ^ (1 - eta)) := by
  classical
  ext χ
  simp only [smallCoefficients, truncatedCharacters, nonprincipalCharacters,
    Finset.mem_filter, Finset.mem_univ, true_and, x, norm_div, Complex.norm_natCast]
  have hL : 0 < (d.L : ℝ) := by exact_mod_cast d.hL
  have hpow : (d.L : ℝ) ^ (-eta) * d.L = (d.L : ℝ) ^ (1 - eta) := by
    calc
      _ = (d.L : ℝ) ^ (-eta) * (d.L : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (d.L : ℝ) ^ ((-eta) + 1) := (Real.rpow_add hL _ _).symm
      _ = _ := by congr 1; ring
  rw [div_le_iff₀ hL, hpow]

lemma thirdMoment_eq_div_cube (d : Data) (S : LargeSet d) (a : Weight d.L) :
    thirdMoment d S a = ((d.L : ℝ) ^ 3)⁻¹ * thirdMomentD d S a := by
  unfold thirdMoment thirdMomentD
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ hχ
  simp only [x, norm_div, Complex.norm_natCast, norm_pow]
  have hL : (d.L : ℝ) ≠ 0 := by exact_mod_cast d.hL.ne'
  field_simp

/-- The small-coefficient third moment (3.2), from the uniform truncated moment. -/
theorem small_thirdMoment_le_of_thirdMoment (H : UniformTruncatedThirdMomentStatement) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ d : Data, FrozenRange d → ∀ a : Weight d.L,
      thirdMoment d (smallCoefficients d a) a ≤
        C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ (-eta) + d.E) := by
  classical
  intro ε hε
  obtain ⟨C, hC, HC⟩ := H ε hε
  refine ⟨C, hC, ?_⟩
  intro d hd a
  have hL1 : (1 : ℝ) ≤ d.L := by exact_mod_cast d.hL
  have hY1 : 1 ≤ (d.L : ℝ) ^ (1 - eta) := by
    apply Real.one_le_rpow hL1
    dsimp [eta]
    norm_num
  have hYL : (d.L : ℝ) ^ (1 - eta) ≤ (d.L : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hL1 (show 1 - eta ≤ 1 by dsimp [eta]; norm_num)
    simpa using h
  have h := HC d hd a ((d.L : ℝ) ^ (1 - eta)) hY1 hYL
  rw [← thirdMomentD_truncatedCharacters, ← smallCoefficients_eq_truncatedCharacters] at h
  rw [thirdMoment_eq_div_cube]
  have hnonneg : 0 ≤ ((d.L : ℝ) ^ 3)⁻¹ := by positivity
  calc
    ((d.L : ℝ) ^ 3)⁻¹ * thirdMomentD d (smallCoefficients d a) a ≤
        ((d.L : ℝ) ^ 3)⁻¹ * (C * (d.L : ℝ) ^ ε *
          ((d.L : ℝ) ^ 2 * (d.L : ℝ) ^ (1 - eta) + Real.sqrt (d.A * ((d.p : ℝ) * d.L)))) :=
      mul_le_mul_of_nonneg_left h hnonneg
    _ = C * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ (-eta) + d.E) := by
      have hL : (d.L : ℝ) ≠ 0 := by exact_mod_cast d.hL.ne'
      rw [E]
      field_simp [hL]
      rw [← L_cube_mul_neg_eta d]

lemma truncatedCharacters_at_L (d : Data) (a : Weight d.L) :
    truncatedCharacters d a (d.L : ℝ) = nonprincipalCharacters d := by
  classical
  ext χ
  simp only [truncatedCharacters, nonprincipalCharacters, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, Character.D_norm_le d a χ⟩

/-- The full nonprincipal third moment, normalised by `L³`. -/
theorem full_thirdMoment_le_of_thirdMoment (H : UniformTruncatedThirdMomentStatement) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ d : Data, FrozenRange d → ∀ a : Weight d.L,
      thirdMoment d (nonprincipalCharacters d) a ≤ C * (d.L : ℝ) ^ ε * (1 + d.E) := by
  classical
  intro ε hε
  obtain ⟨C, hC, HC⟩ := H ε hε
  refine ⟨C, hC, ?_⟩
  intro d hd a
  have hL1 : (1 : ℝ) ≤ d.L := by exact_mod_cast d.hL
  have h := HC d hd a (d.L : ℝ) hL1 (le_refl _)
  rw [← thirdMomentD_truncatedCharacters, truncatedCharacters_at_L] at h
  rw [thirdMoment_eq_div_cube]
  calc
    ((d.L : ℝ) ^ 3)⁻¹ * thirdMomentD d (nonprincipalCharacters d) a ≤
        ((d.L : ℝ) ^ 3)⁻¹ * (C * (d.L : ℝ) ^ ε *
          ((d.L : ℝ) ^ 2 * d.L + Real.sqrt (d.A * ((d.p : ℝ) * d.L)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact h
    _ = C * (d.L : ℝ) ^ ε * (1 + d.E) := by
      have hL : (d.L : ℝ) ≠ 0 := by exact_mod_cast d.hL.ne'
      rw [E]
      field_simp [hL]

lemma thirdMoment_mono_of_subset (d : Data) (S T : LargeSet d) (a : Weight d.L)
    (hST : S ⊆ T) : thirdMoment d S a ≤ thirdMoment d T a := by
  unfold thirdMoment
  exact Finset.sum_le_sum_of_subset_of_nonneg hST (by intros; positivity)

/-- Three-way Hölder for a small first leg and two full companion legs. -/
lemma tripleProductSum_small_le (d : Data) (a b c : Weight d.L)
    {Cs Cf ε : ℝ} (hCs : 0 ≤ Cs) (hCf : 0 ≤ Cf)
    (hs : thirdMoment d (smallCoefficients d a) a ≤
      Cs * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ (-eta) + d.E))
    (hf : ∀ e : Weight d.L, thirdMoment d (nonprincipalCharacters d) e ≤
      Cf * (d.L : ℝ) ^ ε * (1 + d.E)) :
    tripleProductSum d a b c (smallCoefficients d a) ≤
      (Cs * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ (-eta) + d.E)) ^ (1 / 3 : ℝ) *
        (Cf * (d.L : ℝ) ^ ε * (1 + d.E)) ^ (1 / 3 : ℝ) *
          (Cf * (d.L : ℝ) ^ ε * (1 + d.E)) ^ (1 / 3 : ℝ) := by
  have hsmall_sub : smallCoefficients d a ⊆ nonprincipalCharacters d :=
    smallCoefficients_subset_nonprincipal d a
  have hb : thirdMoment d (smallCoefficients d a) b ≤
      Cf * (d.L : ℝ) ^ ε * (1 + d.E) :=
    (thirdMoment_mono_of_subset d _ _ b hsmall_sub).trans (hf b)
  have hc : thirdMoment d (smallCoefficients d a) c ≤
      Cf * (d.L : ℝ) ^ ε * (1 + d.E) :=
    (thirdMoment_mono_of_subset d _ _ c hsmall_sub).trans (hf c)
  have hthird := sum_three_mul_le (smallCoefficients d a)
    (fun χ => ‖x d a χ‖) (fun χ => ‖x d b χ‖) (fun χ => ‖x d c χ‖)
    (by intros; positivity) (by intros; positivity) (by intros; positivity)
  have hrootA := Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ => by positivity) hs (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hrootB := Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ => by positivity) hb (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hrootC := Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ => by positivity) hc (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hE : 0 ≤ d.E := by rw [E]; positivity
  have hA : 0 ≤ Cs * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ (-eta) + d.E) := by positivity
  have hB : 0 ≤ Cf * (d.L : ℝ) ^ ε * (1 + d.E) := by positivity
  calc
    tripleProductSum d a b c (smallCoefficients d a) ≤
        (thirdMoment d (smallCoefficients d a) a) ^ (1 / 3 : ℝ) *
          (thirdMoment d (smallCoefficients d a) b) ^ (1 / 3 : ℝ) *
            (thirdMoment d (smallCoefficients d a) c) ^ (1 / 3 : ℝ) := by
      simpa only [tripleProductSum, thirdMoment, norm_mul] using hthird
    _ ≤ _ := by
      exact mul_le_mul
        (mul_le_mul hrootA hrootB
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _)
          (Real.rpow_nonneg hA _))
        hrootC (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _)
          (mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _))

/-- Uniform discarded-sum estimate from the truncated third moment. -/
theorem discarded_tripleProductSum_le_of_thirdMoment (H : UniformTruncatedThirdMomentStatement) :
    ∀ ε : ℝ, 0 < ε → ∃ Cs Cf : ℝ, 0 ≤ Cs ∧ 0 ≤ Cf ∧
      ∀ d : Data, FrozenRange d → ∀ u v w : Weight d.L,
        tripleProductSum d u v w (discardedCharacters d (simultaneousLarge d u v w)) ≤
          3 * ((Cs * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ (-eta) + d.E)) ^ (1 / 3 : ℝ) *
            (Cf * (d.L : ℝ) ^ ε * (1 + d.E)) ^ (1 / 3 : ℝ) *
              (Cf * (d.L : ℝ) ^ ε * (1 + d.E)) ^ (1 / 3 : ℝ)) := by
  classical
  intro ε hε
  obtain ⟨Cs, hCs, Hs⟩ := small_thirdMoment_le_of_thirdMoment H ε hε
  obtain ⟨Cf, hCf, Hf⟩ := full_thirdMoment_le_of_thirdMoment H ε hε
  refine ⟨Cs, Cf, hCs, hCf, ?_⟩
  intro d hd u v w
  have hu := tripleProductSum_small_le d u v w hCs hCf (Hs d hd u) (Hf d hd)
  have hv := tripleProductSum_small_le d v u w hCs hCf (Hs d hd v) (Hf d hd)
  have hw := tripleProductSum_small_le d w u v hCs hCf (Hs d hd w) (Hf d hd)
  have hcompanion (a b c : Weight d.L) :
      tripleProductSum d b a c (smallCoefficients d a) =
        tripleProductSum d a b c (smallCoefficients d a) := by
    unfold tripleProductSum
    apply Finset.sum_congr rfl
    intro χ hχ
    rw [show x d b χ * x d a χ * x d c χ = x d a χ * x d b χ * x d c χ by ring]
  have hv' : tripleProductSum d u v w (smallCoefficients d v) ≤
      (Cs * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ (-eta) + d.E)) ^ (1 / 3 : ℝ) *
        (Cf * (d.L : ℝ) ^ ε * (1 + d.E)) ^ (1 / 3 : ℝ) *
          (Cf * (d.L : ℝ) ^ ε * (1 + d.E)) ^ (1 / 3 : ℝ) := by
    rw [hcompanion v u w]
    exact hv
  have hw' : tripleProductSum d u v w (smallCoefficients d w) ≤
      (Cs * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ (-eta) + d.E)) ^ (1 / 3 : ℝ) *
        (Cf * (d.L : ℝ) ^ ε * (1 + d.E)) ^ (1 / 3 : ℝ) *
          (Cf * (d.L : ℝ) ^ ε * (1 + d.E)) ^ (1 / 3 : ℝ) := by
    have hcomm : tripleProductSum d w u v (smallCoefficients d w) =
        tripleProductSum d u v w (smallCoefficients d w) := by
      unfold tripleProductSum
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [show x d w χ * x d u χ * x d v χ = x d u χ * x d v χ * x d w χ by ring]
    rw [← hcomm]
    exact hw
  calc
    _ ≤ tripleProductSum d u v w (smallCoefficients d u) +
        tripleProductSum d u v w (smallCoefficients d v) +
          tripleProductSum d u v w (smallCoefficients d w) :=
      tripleProductSum_discarded_le d u v w
    _ ≤ _ := by
      have hsum := add_le_add (add_le_add hu hv') hw'
      linarith

end
end Data
end SATG
