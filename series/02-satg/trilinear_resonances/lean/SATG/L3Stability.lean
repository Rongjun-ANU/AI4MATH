import SATG.L2Gram
import SATG.L1Character
import SATG.Normalisation
import SATG.L2CGL
import SATG.GramPV

open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.L2Operator
open Complex
open Filter Topology Asymptotics

namespace SATG
namespace Data

open Character

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

lemma stability_D_norm_le (d : Data) (a : Weight d.L) (χ : DirichletCharacter ℂ d.p) :
    ‖D d a χ‖ ≤ d.L := by
  calc
    ‖D d a χ‖ ≤ ∑ i, ‖(a i : ℂ) * χ (d.intervalResidue i)‖ := by
      rw [D]
      exact norm_sum_le _ _
    _ = ∑ i, ‖(a i : ℂ)‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [norm_mul, gram_norm_character_intervalResidue, mul_one]
    _ ≤ ∑ _i : Fin d.L, (1 : ℝ) := by
      exact Finset.sum_le_sum fun i hi => gram_weight_norm_le_one d a i
    _ = d.L := by simp

lemma stability_x_norm_le_one (d : Data) (a : Weight d.L)
    (χ : DirichletCharacter ℂ d.p) : ‖x d a χ‖ ≤ 1 := by
  rw [x, norm_div, Complex.norm_natCast]
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  calc
    ‖D d a χ‖ / (d.L : ℝ) ≤ (d.L : ℝ) / (d.L : ℝ) :=
      div_le_div_of_nonneg_right (stability_D_norm_le d a χ) hL.le
    _ = 1 := div_self hL.ne'

/-- Second moment of one leg on a finite character set. -/
def legEnergy (d : Data) (a : Weight d.L) (F : LargeSet d) : ℝ :=
  ∑ χ ∈ F, ‖x d a χ‖ ^ 2

/-- Absolute triple product carried by a finite character set. -/
def tripleProductSum (d : Data) (u v w : Weight d.L) (F : LargeSet d) : ℝ :=
  ∑ χ ∈ F, ‖x d u χ * x d v χ * x d w χ‖

/-- Three-way Hölder in the coordinates used by the stability proof. -/
lemma tripleProductSum_le_cubeRoots (d : Data) (u v w : Weight d.L) (S : LargeSet d) :
    tripleProductSum d u v w S ≤
      (∑ χ ∈ S, ‖x d u χ‖ ^ 3) ^ (1 / 3 : ℝ) *
        (∑ χ ∈ S, ‖x d v χ‖ ^ 3) ^ (1 / 3 : ℝ) *
          (∑ χ ∈ S, ‖x d w χ‖ ^ 3) ^ (1 / 3 : ℝ) := by
  simpa only [tripleProductSum, norm_mul] using
    sum_three_mul_le S (fun χ => ‖x d u χ‖) (fun χ => ‖x d v χ‖)
      (fun χ => ‖x d w χ‖) (fun χ hχ => norm_nonneg _)
      (fun χ hχ => norm_nonneg _) (fun χ hχ => norm_nonneg _)

/-- The largest first-leg modulus, with the manuscript's value `0` on `∅`. -/
def maximumModulus (d : Data) (a : Weight d.L) (F : LargeSet d) : ℝ :=
  if h : F.Nonempty then F.sup' h (fun χ => ‖x d a χ‖) else 0

lemma maximumModulus_empty (d : Data) (a : Weight d.L) :
    maximumModulus d a ∅ = 0 := by simp [maximumModulus]

lemma maximumModulus_nonneg (d : Data) (a : Weight d.L) (F : LargeSet d) :
    0 ≤ maximumModulus d a F := by
  rw [maximumModulus]
  split_ifs with h
  · obtain ⟨χ, hχ, hmax⟩ := Finset.exists_mem_eq_sup' h (fun χ => ‖x d a χ‖)
    rw [hmax]
    positivity
  · exact le_rfl

lemma norm_x_le_maximumModulus (d : Data) (a : Weight d.L) (F : LargeSet d)
    (χ : DirichletCharacter ℂ d.p) (hχ : χ ∈ F) :
    ‖x d a χ‖ ≤ maximumModulus d a F := by
  rw [maximumModulus]
  split_ifs with h
  · exact Finset.le_sup' (fun θ => ‖x d a θ‖) hχ
  · exact (h ⟨χ, hχ⟩).elim

lemma maximumModulus_le_one (d : Data) (a : Weight d.L) (F : LargeSet d) :
    maximumModulus d a F ≤ 1 := by
  rw [maximumModulus]
  split_ifs with h
  · exact Finset.sup'_le h _ fun χ hχ => stability_x_norm_le_one d a χ
  · exact zero_le_one

lemma exists_maximumModulus (d : Data) (a : Weight d.L) (F : LargeSet d)
    (hF : F.Nonempty) :
    ∃ χ ∈ F, maximumModulus d a F = ‖x d a χ‖ := by
  simp only [maximumModulus, hF, dite_true]
  exact Finset.exists_mem_eq_sup' hF (fun χ => ‖x d a χ‖)


/-- A first-leg maximiser on a nonempty finite set; the value on the empty
 set is irrelevant and is chosen to be the principal character. -/
noncomputable def centralMode (d : Data) (a : Weight d.L) (F : LargeSet d) :
    DirichletCharacter ℂ d.p :=
  if h : F.Nonempty then Classical.choose (exists_maximumModulus d a F h) else 1

lemma centralMode_mem (d : Data) (a : Weight d.L) (F : LargeSet d)
    (hF : F.Nonempty) : centralMode d a F ∈ F := by
  simp only [centralMode, hF, dite_true]
  exact (Classical.choose_spec (exists_maximumModulus d a F hF)).1

lemma maximumModulus_centralMode (d : Data) (a : Weight d.L) (F : LargeSet d)
    (hF : F.Nonempty) : maximumModulus d a F = ‖x d a (centralMode d a F)‖ := by
  simp only [centralMode, hF, dite_true]
  exact (Classical.choose_spec (exists_maximumModulus d a F hF)).2

lemma centralMode_ne_one (d : Data) (a : Weight d.L) (F : LargeSet d)
    (hF : F.Nonempty) (hFnonprincipal : ∀ χ ∈ F, χ ≠ 1) :
    centralMode d a F ≠ 1 :=
  hFnonprincipal _ (centralMode_mem d a F hF)

lemma legEnergy_eq_subtype (d : Data) (a : Weight d.L) (F : LargeSet d) :
    legEnergy d a F = ∑ χ : {χ // χ ∈ F}, ‖x d a χ.1‖ ^ 2 := by
  exact (Finset.sum_coe_sort F (fun χ => ‖x d a χ‖ ^ 2)).symm

lemma legEnergy_le (d : Data) (hpv : PolyaVinogradovIntervalBound)
    (F : LargeSet d) (a : Weight d.L) :
    legEnergy d a F ≤ 1 + (F.card : ℝ) *
      (2 * Real.sqrt d.p * Real.log d.p / d.L) := by
  rw [legEnergy_eq_subtype]
  exact largeSet_energy_le d hpv F a

/-- The first comparison in manuscript (3.8). -/
lemma tripleProductSum_le_maximum (d : Data) (u v w : Weight d.L) (F : LargeSet d) :
    tripleProductSum d u v w F ≤ maximumModulus d u F *
      Real.sqrt (legEnergy d v F) * Real.sqrt (legEnergy d w F) := by
  have hm := maximumModulus_nonneg d u F
  have hpoint : ∀ χ ∈ F, ‖x d u χ * x d v χ * x d w χ‖ ≤
      maximumModulus d u F * (‖x d v χ‖ * ‖x d w χ‖) := by
    intro χ hχ
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_x_le_maximumModulus d u F χ hχ) (by positivity)
  calc
    tripleProductSum d u v w F ≤
        ∑ χ ∈ F, maximumModulus d u F * (‖x d v χ‖ * ‖x d w χ‖) := by
      exact Finset.sum_le_sum hpoint
    _ = maximumModulus d u F * ∑ χ ∈ F, ‖x d v χ‖ * ‖x d w χ‖ := by
      rw [Finset.mul_sum]
    _ ≤ maximumModulus d u F *
        (Real.sqrt (∑ χ ∈ F, ‖x d v χ‖ ^ 2) *
          Real.sqrt (∑ χ ∈ F, ‖x d w χ‖ ^ 2)) := by
      exact mul_le_mul_of_nonneg_left
        (Real.sum_mul_le_sqrt_mul_sqrt F (fun χ => ‖x d v χ‖) (fun χ => ‖x d w χ‖)) hm
    _ = maximumModulus d u F * Real.sqrt (legEnergy d v F) *
        Real.sqrt (legEnergy d w F) := by
      simp only [legEnergy]
      ring

lemma legEnergy_erase_add_central (d : Data) (a : Weight d.L) (F : LargeSet d)
    (χ : DirichletCharacter ℂ d.p) (hχ : χ ∈ F) :
    legEnergy d a (F.erase χ) + ‖x d a χ‖ ^ 2 = legEnergy d a F := by
  exact Finset.sum_erase_add F (fun θ => ‖x d a θ‖ ^ 2) hχ

lemma tripleProductSum_erase_add_central (d : Data) (u v w : Weight d.L)
    (F : LargeSet d) (χ : DirichletCharacter ℂ d.p) (hχ : χ ∈ F) :
    tripleProductSum d u v w (F.erase χ) + ‖x d u χ * x d v χ * x d w χ‖ =
      tripleProductSum d u v w F := by
  exact Finset.sum_erase_add F (fun θ => ‖x d u θ * x d v θ * x d w θ‖) hχ

/-- The off-central comparison in manuscript (3.11), with `|x_w| ≤ 1`
 applied pointwise before Cauchy–Schwarz. -/
lemma tripleProductSum_erase_le (d : Data) (u v w : Weight d.L) (F : LargeSet d)
    (χ : DirichletCharacter ℂ d.p) :
    tripleProductSum d u v w (F.erase χ) ≤
      Real.sqrt (legEnergy d u (F.erase χ)) * Real.sqrt (legEnergy d v F) := by
  have hpoint : ∀ θ ∈ F.erase χ, ‖x d u θ * x d v θ * x d w θ‖ ≤
      ‖x d u θ‖ * ‖x d v θ‖ := by
    intro θ hθ
    rw [norm_mul, norm_mul]
    have hw := stability_x_norm_le_one d w θ
    have hnonneg : 0 ≤ ‖x d u θ‖ * ‖x d v θ‖ := by positivity
    calc
      ‖x d u θ‖ * ‖x d v θ‖ * ‖x d w θ‖ ≤
          ‖x d u θ‖ * ‖x d v θ‖ * 1 :=
        mul_le_mul_of_nonneg_left hw hnonneg
      _ = ‖x d u θ‖ * ‖x d v θ‖ := by ring
  have hE : legEnergy d v (F.erase χ) ≤ legEnergy d v F := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset χ F)
    intro θ hθF hθerase
    positivity
  calc
    tripleProductSum d u v w (F.erase χ) ≤
        ∑ θ ∈ F.erase χ, ‖x d u θ‖ * ‖x d v θ‖ := Finset.sum_le_sum hpoint
    _ ≤ Real.sqrt (legEnergy d u (F.erase χ)) *
        Real.sqrt (legEnergy d v (F.erase χ)) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (legEnergy d u (F.erase χ)) * Real.sqrt (legEnergy d v F) := by
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) (by positivity)

/-- Exact subtraction of the central first-leg energy. -/
lemma legEnergy_erase_eq_sub (d : Data) (u : Weight d.L) (F : LargeSet d)
    (χ : DirichletCharacter ℂ d.p) (hχ : χ ∈ F)
    (hmax : maximumModulus d u F = ‖x d u χ‖) :
    legEnergy d u (F.erase χ) = legEnergy d u F - maximumModulus d u F ^ 2 := by
  have h := legEnergy_erase_add_central d u F χ hχ
  rw [← hmax] at h
  linarith

/-- The central product is what remains after discarding all off-central modes. -/
lemma central_product_lower (d : Data) (u v w : Weight d.L) (F : LargeSet d)
    (χ : DirichletCharacter ℂ d.p) (hχ : χ ∈ F) (s : ℝ)
    (hs : s ≤ tripleProductSum d u v w F) :
    s - Real.sqrt (legEnergy d u (F.erase χ)) * Real.sqrt (legEnergy d v F) ≤
      ‖x d u χ * x d v χ * x d w χ‖ := by
  have hsplit := tripleProductSum_erase_add_central d u v w F χ hχ
  have hoff := tripleProductSum_erase_le d u v w F χ
  linarith

lemma le_left_norm_of_le_product_norm {r : ℝ} {a b c : ℂ}
    (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (h : r ≤ ‖a * b * c‖) : r ≤ ‖a‖ := by
  have hbc : ‖b‖ * ‖c‖ ≤ 1 := by
    calc
      ‖b‖ * ‖c‖ ≤ 1 * 1 := mul_le_mul hb hc (norm_nonneg c) zero_le_one
      _ = 1 := by ring
  rw [norm_mul, norm_mul, mul_assoc] at h
  exact h.trans (by
    calc
      ‖a‖ * (‖b‖ * ‖c‖) ≤ ‖a‖ * 1 :=
        mul_le_mul_of_nonneg_left hbc (norm_nonneg a)
      _ = ‖a‖ := by ring)

lemma le_middle_norm_of_le_product_norm {r : ℝ} {a b c : ℂ}
    (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) (h : r ≤ ‖a * b * c‖) : r ≤ ‖b‖ := by
  apply le_left_norm_of_le_product_norm (a := b) (b := a) (c := c) ha hc
  simpa [mul_assoc, mul_comm, mul_left_comm] using h

lemma le_right_norm_of_le_product_norm {r : ℝ} {a b c : ℂ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : r ≤ ‖a * b * c‖) : r ≤ ‖c‖ := by
  apply le_left_norm_of_le_product_norm (a := c) (b := a) (c := b) ha hb
  simpa [mul_assoc, mul_comm, mul_left_comm] using h

/-- All three central moduli inherit any lower bound for their product. -/
lemma central_moduli_lower (d : Data) (u v w : Weight d.L)
    (χ : DirichletCharacter ℂ d.p) (r : ℝ)
    (h : r ≤ ‖x d u χ * x d v χ * x d w χ‖) :
    r ≤ ‖x d u χ‖ ∧ r ≤ ‖x d v χ‖ ∧ r ≤ ‖x d w χ‖ := by
  exact ⟨le_left_norm_of_le_product_norm (stability_x_norm_le_one d v χ)
      (stability_x_norm_le_one d w χ) h,
    le_middle_norm_of_le_product_norm (stability_x_norm_le_one d u χ)
      (stability_x_norm_le_one d w χ) h,
    le_right_norm_of_le_product_norm (stability_x_norm_le_one d u χ)
      (stability_x_norm_le_one d v χ) h⟩

/-- The unit phase aligned with a complex number; use `1` at zero. -/
noncomputable def stabilityAlignedPhase (z : ℂ) : Circle :=
  if hz : z = 0 then 1 else
    ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)])⟩

lemma stabilityAlignedPhase_coe_of_ne_zero (z : ℂ) (hz : z ≠ 0) :
    (stabilityAlignedPhase z : ℂ) = z / (‖z‖ : ℂ) := by
  simp [stabilityAlignedPhase, hz]

lemma stability_conjAlignedPhase_mul_self (z : ℂ) :
    (starRingEnd ℂ) (stabilityAlignedPhase z : ℂ) * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [stabilityAlignedPhase, hz]
  · rw [stabilityAlignedPhase_coe_of_ne_zero z hz, map_div₀, Complex.conj_ofReal]
    have hn : (‖z‖ : ℂ) ≠ 0 := by
      exact_mod_cast (norm_ne_zero_iff.mpr hz)
    field_simp
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast
    ring

lemma stability_norm_weight_sub_phase_sq (d : Data) (a : Weight d.L)
    (χ : DirichletCharacter ℂ d.p) (ζ : Circle) (i : Fin d.L) :
    ‖(a i : ℂ) - (ζ : ℂ) * (starRingEnd ℂ) (χ (d.intervalResidue i))‖ ^ 2 =
      ‖(a i : ℂ)‖ ^ 2 + 1 -
        2 * ((a i : ℂ) * ((starRingEnd ℂ) (ζ : ℂ) *
          χ (d.intervalResidue i))).re := by
  have hχ : Complex.normSq ((ζ : ℂ) *
      (starRingEnd ℂ) (χ (d.intervalResidue i))) = 1 := by
    rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      Circle.norm_coe, RCLike.norm_conj, gram_norm_character_intervalResidue]
    norm_num
  rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm (a i : ℂ), hχ]
  simp only [map_mul, Complex.conj_conj]

lemma stability_phaseDistance_expansion (d : Data) (a : Weight d.L)
    (χ : DirichletCharacter ℂ d.p) (ζ : Circle) :
    phaseDistance d a χ ζ = (d.L : ℝ)⁻¹ *
      ((∑ i, ‖(a i : ℂ)‖ ^ 2) + d.L -
        2 * ((starRingEnd ℂ) (ζ : ℂ) * D d a χ).re) := by
  rw [phaseDistance]
  have hsum : (∑ i, (a i : ℂ) * ((starRingEnd ℂ) (ζ : ℂ) *
      χ (d.intervalResidue i))) = (starRingEnd ℂ) (ζ : ℂ) * D d a χ := by
    rw [D, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hre2 : (∑ i, 2 * ((a i : ℂ) * ((starRingEnd ℂ) (ζ : ℂ) *
      χ (d.intervalResidue i))).re) =
      2 * ((starRingEnd ℂ) (ζ : ℂ) * D d a χ).re := by
    calc
      _ = 2 * ∑ i, ((a i : ℂ) * ((starRingEnd ℂ) (ζ : ℂ) *
          χ (d.intervalResidue i))).re := by rw [Finset.mul_sum]
      _ = _ := by rw [← Complex.re_sum, hsum]
  simp_rw [stability_norm_weight_sub_phase_sq]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hre2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The exact central-mode distance identity in manuscript (3.13). -/
lemma phaseDistance_stabilityAlignedPhase (d : Data) (a : Weight d.L)
    (χ : DirichletCharacter ℂ d.p) :
    phaseDistance d a χ (stabilityAlignedPhase (x d a χ)) = (d.L : ℝ)⁻¹ *
      ((∑ i, ‖(a i : ℂ)‖ ^ 2) + d.L - 2 * d.L * ‖x d a χ‖) := by
  rw [stability_phaseDistance_expansion]
  have hcross : (starRingEnd ℂ) (stabilityAlignedPhase (x d a χ) : ℂ) * D d a χ =
      ((d.L : ℝ) * ‖x d a χ‖ : ℂ) := by
    rw [D_eq_L_mul_x]
    have h := stability_conjAlignedPhase_mul_self (x d a χ)
    calc
      (starRingEnd ℂ) (stabilityAlignedPhase (x d a χ) : ℂ) * ((d.L : ℂ) * x d a χ) =
          (d.L : ℂ) * ((starRingEnd ℂ) (stabilityAlignedPhase (x d a χ) : ℂ) * x d a χ) := by
        ring
      _ = (d.L : ℂ) * (‖x d a χ‖ : ℂ) := by rw [h]
      _ = ((d.L : ℝ) * ‖x d a χ‖ : ℂ) := by push_cast; ring
  rw [hcross]
  simp
  left
  ring

lemma phaseDistance_stabilityAlignedPhase_le (d : Data) (a : Weight d.L)
    (χ : DirichletCharacter ℂ d.p) :
    phaseDistance d a χ (stabilityAlignedPhase (x d a χ)) ≤ 2 - 2 * ‖x d a χ‖ := by
  rw [phaseDistance_stabilityAlignedPhase]
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  have hE := gram_weight_sum_norm_sq_le d a
  have hinside : (∑ i, ‖(a i : ℂ)‖ ^ 2) + d.L - 2 * d.L * ‖x d a χ‖ ≤
      d.L + d.L - 2 * d.L * ‖x d a χ‖ := by linarith
  calc
    (d.L : ℝ)⁻¹ * ((∑ i, ‖(a i : ℂ)‖ ^ 2) + d.L - 2 * d.L * ‖x d a χ‖) ≤
        (d.L : ℝ)⁻¹ * (d.L + d.L - 2 * d.L * ‖x d a χ‖) :=
      mul_le_mul_of_nonneg_left hinside (inv_nonneg.mpr hL.le)
    _ = 2 - 2 * ‖x d a χ‖ := by field_simp; ring

lemma stability_phaseDistance_nonneg (d : Data) (a : Weight d.L)
    (χ : DirichletCharacter ℂ d.p) (ζ : Circle) : 0 ≤ phaseDistance d a χ ζ := by
  rw [phaseDistance]
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  exact mul_nonneg (inv_nonneg.mpr hL.le) (by positivity)

lemma stability_phaseMin_le_phaseDistance (d : Data) (a : Weight d.L)
    (χ : DirichletCharacter ℂ d.p) (ζ : Circle) :
    phaseMin d a χ ≤ phaseDistance d a χ ζ := by
  apply csInf_le
  · exact ⟨0, by
      rintro y ⟨θ, rfl⟩
      exact stability_phaseDistance_nonneg d a χ θ⟩
  · exact Set.mem_range_self ζ

lemma stability_phaseMin_nonneg (d : Data) (a : Weight d.L)
    (χ : DirichletCharacter ℂ d.p) : 0 ≤ phaseMin d a χ := by
  rw [phaseMin]
  apply le_csInf (Set.range_nonempty _)
  rintro y ⟨ζ, rfl⟩
  exact stability_phaseDistance_nonneg d a χ ζ

/-- The defect is bounded by the three independently aligned phases at one
 common nonprincipal character. -/
lemma stability_defect_le_central (d : Data) (u v w : Weight d.L)
    (χ : DirichletCharacter ℂ d.p) (hχ : χ ≠ 1) :
    defect d u v w ≤ max (phaseDistance d u χ (stabilityAlignedPhase (x d u χ)))
      (max (phaseDistance d v χ (stabilityAlignedPhase (x d v χ)))
        (phaseDistance d w χ (stabilityAlignedPhase (x d w χ)))) := by
  let θ : {θ : DirichletCharacter ℂ d.p // θ ≠ 1} := ⟨χ, hχ⟩
  calc
    defect d u v w ≤ max (phaseMin d u χ) (max (phaseMin d v χ) (phaseMin d w χ)) := by
      rw [defect]
      refine csInf_le ⟨0, ?_⟩ (Set.mem_range_self θ)
      rintro y ⟨ψ, rfl⟩
      exact le_max_of_le_left (stability_phaseMin_nonneg d u ψ.1)
    _ ≤ _ := by
      have hu := stability_phaseMin_le_phaseDistance d u χ (stabilityAlignedPhase (x d u χ))
      have hv := stability_phaseMin_le_phaseDistance d v χ (stabilityAlignedPhase (x d v χ))
      have hw := stability_phaseMin_le_phaseDistance d w χ (stabilityAlignedPhase (x d w χ))
      exact max_le_max hu (max_le_max hv hw)

/-- The finite conclusion of the near-equality argument, before any
 asymptotic error parameters are inserted. -/
lemma stability_defect_le_of_central_product (d : Data) (u v w : Weight d.L)
    (χ : DirichletCharacter ℂ d.p) (hχ : χ ≠ 1) (r : ℝ)
    (hr : r ≤ ‖x d u χ * x d v χ * x d w χ‖) :
    defect d u v w ≤ 2 - 2 * r := by
  obtain ⟨hu, hv, hw⟩ := central_moduli_lower d u v w χ r hr
  have hdu := (phaseDistance_stabilityAlignedPhase_le d u χ).trans (by linarith :
    2 - 2 * ‖x d u χ‖ ≤ 2 - 2 * r)
  have hdv := (phaseDistance_stabilityAlignedPhase_le d v χ).trans (by linarith :
    2 - 2 * ‖x d v χ‖ ≤ 2 - 2 * r)
  have hdw := (phaseDistance_stabilityAlignedPhase_le d w χ).trans (by linarith :
    2 - 2 * ‖x d w χ‖ ≤ 2 - 2 * r)
  exact (stability_defect_le_central d u v w χ hχ).trans (max_le hdu (max_le hdv hdw))

lemma stability_defect_nonneg (d : Data) (u v w : Weight d.L) : 0 ≤ defect d u v w := by
  rw [defect]
  let f : {χ : DirichletCharacter ℂ d.p // χ ≠ 1} → ℝ := fun χ =>
    max (phaseMin d u χ.1) (max (phaseMin d v χ.1) (phaseMin d w χ.1))
  change 0 ≤ sInf (Set.range f)
  by_cases h : (Set.range f).Nonempty
  · apply le_csInf h
    rintro y ⟨χ, rfl⟩
    exact le_max_of_le_left (stability_phaseMin_nonneg d u χ.1)
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]

lemma tendsto_defect_of_eventually_bound {ι : Type*} {l : Filter ι}
    (Δ r : ι → ℝ) (hΔ : ∀ᶠ j in l, 0 ≤ Δ j)
    (hbound : ∀ᶠ j in l, Δ j ≤ 2 - 2 * r j)
    (hr : Filter.Tendsto r l (nhds 1)) : Filter.Tendsto Δ l (nhds 0) := by
  apply squeeze_zero' hΔ hbound
  have ht : Filter.Tendsto (fun j => 2 - 2 * r j) l (nhds (2 - 2 * (1 : ℝ))) :=
    tendsto_const_nhds.sub (hr.const_mul 2)
  simpa using ht

/-- Sequence/filter form of the common-character conclusion.  The character
 and the three aligned phases may all depend on the index. -/
lemma tendsto_defect_of_central_product {ι : Type*} {l : Filter ι}
    (d : ι → Data) (u v w : ∀ j, Weight (d j).L)
    (χ : ∀ j, DirichletCharacter ℂ (d j).p) (r : ι → ℝ)
    (hχ : ∀ᶠ j in l, χ j ≠ 1)
    (hr : ∀ᶠ j in l, r j ≤
      ‖x (d j) (u j) (χ j) * x (d j) (v j) (χ j) * x (d j) (w j) (χ j)‖)
    (hr1 : Filter.Tendsto r l (nhds 1)) :
    Filter.Tendsto (fun j => defect (d j) (u j) (v j) (w j)) l (nhds 0) := by
  apply tendsto_defect_of_eventually_bound _ r
  · exact Filter.Eventually.of_forall fun j => stability_defect_nonneg (d j) (u j) (v j) (w j)
  · filter_upwards [hχ, hr] with j hχj hrj
    exact stability_defect_le_of_central_product (d j) (u j) (v j) (w j)
      (χ j) hχj (r j) hrj
  · exact hr1

/-- A squeeze lemma for a bounded maximum controlled by a product whose two
 other factors tend to one. -/
lemma tendsto_maximum_of_le_mul {ι : Type*} {l : Filter ι} (m S C : ι → ℝ)
    (hm1 : ∀ᶠ j in l, m j ≤ 1) (hSC : ∀ᶠ j in l, S j ≤ m j * C j)
    (hS : Filter.Tendsto S l (nhds 1)) (hC : Filter.Tendsto C l (nhds 1)) :
    Filter.Tendsto m l (nhds 1) := by
  have hCpos : ∀ᶠ j in l, 0 < C j := (tendsto_order.1 hC).1 0 zero_lt_one
  have hlow : ∀ᶠ j in l, S j / C j ≤ m j := by
    filter_upwards [hCpos, hSC] with j hCj hSj
    exact (div_le_iff₀ hCj).2 hSj
  have hdiv0 : Filter.Tendsto (S / C) l (nhds 1) := by
    simpa using hS.div hC one_ne_zero
  have hdiv : Filter.Tendsto (fun j => S j / C j) l (nhds 1) :=
    hdiv0.congr (fun j => rfl)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hdiv tendsto_const_nhds hlow hm1

/-- The full analytic part of manuscript (3.8)–(3.13).  If the retained
 absolute triple sum tends to one, the three large-set energies have
 majorants tending to one, and every retained character is nonprincipal,
 then the actual common-character defect tends to zero. -/
theorem tendsto_defect_of_largeSet_estimates {ι : Type*} {l : Filter ι}
    (d : ι → Data) (u v w : ∀ j, Weight (d j).L)
    (F : ∀ j, LargeSet (d j)) (Cu Cv Cw : ι → ℝ)
    (hEu : ∀ j, legEnergy (d j) (u j) (F j) ≤ Cu j)
    (hEv : ∀ j, legEnergy (d j) (v j) (F j) ≤ Cv j)
    (hEw : ∀ j, legEnergy (d j) (w j) (F j) ≤ Cw j)
    (hCu : Filter.Tendsto Cu l (nhds 1))
    (hCv : Filter.Tendsto Cv l (nhds 1))
    (hCw : Filter.Tendsto Cw l (nhds 1))
    (hS : Filter.Tendsto (fun j => tripleProductSum (d j) (u j) (v j) (w j) (F j))
      l (nhds 1))
    (hFnonprincipal : ∀ j, ∀ χ ∈ F j, χ ≠ 1) :
    Filter.Tendsto (fun j => defect (d j) (u j) (v j) (w j)) l (nhds 0) := by
  have hF : ∀ᶠ j in l, (F j).Nonempty := by
    have hpos : ∀ᶠ j in l, 0 < tripleProductSum (d j) (u j) (v j) (w j) (F j) :=
      (tendsto_order.1 hS).1 0 zero_lt_one
    filter_upwards [hpos] with j hj
    by_contra hn
    have hempty : F j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [hempty] at hj
    simp [tripleProductSum] at hj
  let m : ι → ℝ := fun j => maximumModulus (d j) (u j) (F j)
  let χ : ∀ j, DirichletCharacter ℂ (d j).p := fun j => centralMode (d j) (u j) (F j)
  let E0 : ι → ℝ := fun j => legEnergy (d j) (u j) ((F j).erase (χ j))
  let R : ι → ℝ := fun j => tripleProductSum (d j) (u j) (v j) (w j) ((F j).erase (χ j))
  let P : ι → ℝ := fun j =>
    ‖x (d j) (u j) (χ j) * x (d j) (v j) (χ j) * x (d j) (w j) (χ j)‖
  have hm0 : ∀ j, 0 ≤ m j := fun j => maximumModulus_nonneg _ _ _
  have hSC : ∀ j, tripleProductSum (d j) (u j) (v j) (w j) (F j) ≤
      m j * (Real.sqrt (Cv j) * Real.sqrt (Cw j)) := by
    intro j
    have hm := hm0 j
    have hv := Real.sqrt_le_sqrt (hEv j)
    have hw := Real.sqrt_le_sqrt (hEw j)
    calc
      _ ≤ m j * Real.sqrt (legEnergy (d j) (v j) (F j)) *
          Real.sqrt (legEnergy (d j) (w j) (F j)) :=
        tripleProductSum_le_maximum _ _ _ _ _
      _ ≤ m j * Real.sqrt (Cv j) * Real.sqrt (legEnergy (d j) (w j) (F j)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hv hm) (Real.sqrt_nonneg _)
      _ ≤ m j * Real.sqrt (Cv j) * Real.sqrt (Cw j) := by
        exact mul_le_mul_of_nonneg_left hw (by positivity)
      _ = m j * (Real.sqrt (Cv j) * Real.sqrt (Cw j)) := by ring
  have hD : Filter.Tendsto (fun j => Real.sqrt (Cv j) * Real.sqrt (Cw j)) l (nhds 1) := by
    simpa using hCv.sqrt.mul hCw.sqrt
  have hm : Filter.Tendsto m l (nhds 1) := by
    apply tendsto_maximum_of_le_mul m _ _
    · exact Filter.Eventually.of_forall fun j => maximumModulus_le_one _ _ _
    · exact Filter.Eventually.of_forall hSC
    · exact hS
    · exact hD
  have hχmem : ∀ᶠ j in l, χ j ∈ F j := by
    filter_upwards [hF] with j hj
    exact centralMode_mem _ _ _ hj
  have hmax : ∀ᶠ j in l, m j = ‖x (d j) (u j) (χ j)‖ := by
    filter_upwards [hF] with j hj
    exact maximumModulus_centralMode _ _ _ hj
  have hE0eq : ∀ᶠ j in l, E0 j = legEnergy (d j) (u j) (F j) - m j ^ 2 := by
    filter_upwards [hχmem, hmax] with j hj hmaxj
    exact legEnergy_erase_eq_sub _ _ _ _ hj hmaxj
  have hE0nonneg : ∀ j, 0 ≤ E0 j := by
    intro j
    exact Finset.sum_nonneg fun θ hθ => by positivity
  have hE0upper : ∀ᶠ j in l, E0 j ≤ Cu j - m j ^ 2 := by
    filter_upwards [hE0eq] with j hj
    rw [hj]
    exact sub_le_sub_right (hEu j) _
  have hupper : Filter.Tendsto (fun j => Cu j - m j ^ 2) l (nhds 0) := by
    simpa using hCu.sub (hm.pow 2)
  have hE0 : Filter.Tendsto E0 l (nhds 0) := squeeze_zero'
    (Filter.Eventually.of_forall hE0nonneg) hE0upper hupper
  have hRnonneg : ∀ j, 0 ≤ R j := by
    intro j
    exact Finset.sum_nonneg fun θ hθ => by positivity
  have hRupper : ∀ᶠ j in l, R j ≤ Real.sqrt (E0 j) * Real.sqrt (Cv j) := by
    filter_upwards [hχmem] with j hj
    calc
      R j ≤ Real.sqrt (E0 j) * Real.sqrt (legEnergy (d j) (v j) (F j)) :=
        tripleProductSum_erase_le _ _ _ _ _ _
      _ ≤ Real.sqrt (E0 j) * Real.sqrt (Cv j) := by
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hEv j)) (Real.sqrt_nonneg _)
  have hRmajor : Filter.Tendsto (fun j => Real.sqrt (E0 j) * Real.sqrt (Cv j)) l (nhds 0) := by
    simpa using hE0.sqrt.mul hCv.sqrt
  have hR : Filter.Tendsto R l (nhds 0) := squeeze_zero'
    (Filter.Eventually.of_forall hRnonneg) hRupper hRmajor
  have hPeq : ∀ᶠ j in l, P j =
      tripleProductSum (d j) (u j) (v j) (w j) (F j) - R j := by
    filter_upwards [hχmem] with j hj
    have hsplit := tripleProductSum_erase_add_central (d j) (u j) (v j) (w j)
      (F j) (χ j) hj
    dsimp only [P, R]
    linarith
  have hP : Filter.Tendsto P l (nhds 1) := by
    have hlim := hS.sub hR
    apply Filter.Tendsto.congr' (hPeq.mono fun j h => h.symm)
    simpa using hlim
  apply tendsto_defect_of_eventually_bound _ P
  · exact Filter.Eventually.of_forall fun j => stability_defect_nonneg _ _ _ _
  · filter_upwards [hF] with j hj
    apply stability_defect_le_of_central_product _ _ _ _ _
      (centralMode_ne_one _ _ _ hj (hFnonprincipal j)) (P j)
    exact le_rfl
  · exact hP

/-- All nonprincipal characters, as a finite set in the Gram module's format. -/
def nonprincipalCharacters (d : Data) : LargeSet d :=
  Finset.univ.filter fun χ => χ ≠ 1

/-- The discarded characters relative to a retained set `F`. -/
def discardedCharacters (d : Data) (F : LargeSet d) : LargeSet d :=
  nonprincipalCharacters d \ F

lemma mem_nonprincipalCharacters (d : Data) (χ : DirichletCharacter ℂ d.p) :
    χ ∈ nonprincipalCharacters d ↔ χ ≠ 1 := by
  simp [nonprincipalCharacters]

lemma discarded_subset_nonprincipal (d : Data) (F : LargeSet d) :
    discardedCharacters d F ⊆ nonprincipalCharacters d := by
  exact Finset.sdiff_subset

lemma discardedCharacters_nonprincipal (d : Data) (F : LargeSet d)
    (χ : DirichletCharacter ℂ d.p) (hχ : χ ∈ discardedCharacters d F) : χ ≠ 1 := by
  exact (mem_nonprincipalCharacters d χ).1 (discarded_subset_nonprincipal d F hχ)

lemma stability_tripleProductSum_nonprincipal_split (d : Data) (u v w : Weight d.L)
    (F : LargeSet d) (hF : F ⊆ nonprincipalCharacters d) :
    tripleProductSum d u v w (discardedCharacters d F) + tripleProductSum d u v w F =
      tripleProductSum d u v w (nonprincipalCharacters d) := by
  exact Finset.sum_sdiff hF

lemma tripleProductSum_nonprincipal_eq_subtype (d : Data) (u v w : Weight d.L) :
    tripleProductSum d u v w (nonprincipalCharacters d) =
      ∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
        ‖x d u χ.1 * x d v χ.1 * x d w χ.1‖ := by
  apply Finset.sum_subtype (nonprincipalCharacters d)
  intro χ
  exact mem_nonprincipalCharacters d χ

lemma trilinear_character_expansion_split (d : Data) (u v w : Weight d.L) :
    trilinearSum d u v w =
      charCoefficient d 1 * D d u 1 * D d v 1 * D d w 1 +
      ∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
        charCoefficient d χ.1 * D d u χ.1 * D d v χ.1 * D d w χ.1 := by
  rw [trilinear_character_expansion]
  exact Fintype.sum_eq_add_sum_subtype_ne _ 1

lemma D_product_eq_L3_x_product (d : Data) (u v w : Weight d.L)
    (χ : DirichletCharacter ℂ d.p) :
    D d u χ * D d v χ * D d w χ =
      (d.L : ℂ) ^ 3 * (x d u χ * x d v χ * x d w χ) := by
  rw [D_eq_L_mul_x, D_eq_L_mul_x, D_eq_L_mul_x]
  ring

lemma norm_nonprincipal_term (d : Data) (u v w : Weight d.L)
    (χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}) :
    ‖charCoefficient d χ.1 * D d u χ.1 * D d v χ.1 * D d w χ.1‖ =
      (Real.sqrt d.p / d.N) * (d.L : ℝ) ^ 3 *
        ‖x d u χ.1 * x d v χ.1 * x d w χ.1‖ := by
  rw [show charCoefficient d χ.1 * D d u χ.1 * D d v χ.1 * D d w χ.1 =
    charCoefficient d χ.1 * (D d u χ.1 * D d v χ.1 * D d w χ.1) by ring,
    D_product_eq_L3_x_product]
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  rw [norm_charCoefficient_of_ne_one d χ.1 χ.2]
  simp only [norm_pow, Complex.norm_natCast]
  ring

lemma norm_principal_term_le (d : Data) (u v w : Weight d.L) :
    ‖charCoefficient d 1 * D d u 1 * D d v 1 * D d w 1‖ ≤
      (d.L : ℝ) ^ 3 / d.N := by
  have hN : (0 : ℝ) < d.N := by exact_mod_cast N_pos d
  rw [charCoefficient_principal]
  have hu := D_norm_le d u 1
  have hv := D_norm_le d v 1
  have hw := D_norm_le d w 1
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_inv, Complex.norm_natCast]
  have huv : ‖D d u 1‖ * ‖D d v 1‖ ≤ (d.L : ℝ) * d.L := by
    exact mul_le_mul hu hv (norm_nonneg _) hL.le
  have huvw : ‖D d u 1‖ * ‖D d v 1‖ * ‖D d w 1‖ ≤
      (d.L : ℝ) * d.L * d.L := by
    exact mul_le_mul huv hw (norm_nonneg _) (by positivity)
  calc
    (d.N : ℝ)⁻¹ * ‖D d u 1‖ * ‖D d v 1‖ * ‖D d w 1‖ =
        (d.N : ℝ)⁻¹ * ((‖D d u 1‖ * ‖D d v 1‖) * ‖D d w 1‖) := by ring
    _ ≤ (d.N : ℝ)⁻¹ * ((d.L : ℝ) * d.L * d.L) := by
      exact mul_le_mul_of_nonneg_left huvw (inv_nonneg.mpr hN.le)
    _ = (d.L : ℝ) ^ 3 / d.N := by field_simp

lemma trilinear_norm_le_expansion_bound (d : Data) (u v w : Weight d.L) :
    ‖trilinearSum d u v w‖ ≤ (d.L : ℝ) ^ 3 / d.N +
      (Real.sqrt d.p / d.N) * (d.L : ℝ) ^ 3 *
        tripleProductSum d u v w (nonprincipalCharacters d) := by
  rw [trilinear_character_expansion_split]
  calc
    _ ≤ ‖charCoefficient d 1 * D d u 1 * D d v 1 * D d w 1‖ +
        ‖∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
          charCoefficient d χ.1 * D d u χ.1 * D d v χ.1 * D d w χ.1‖ :=
      norm_add_le _ _
    _ ≤ (d.L : ℝ) ^ 3 / d.N +
        ∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
          ‖charCoefficient d χ.1 * D d u χ.1 * D d v χ.1 * D d w χ.1‖ := by
      exact add_le_add (norm_principal_term_le d u v w) (norm_sum_le _ _)
    _ = (d.L : ℝ) ^ 3 / d.N +
        ∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
          (Real.sqrt d.p / d.N) * (d.L : ℝ) ^ 3 *
            ‖x d u χ.1 * x d v χ.1 * x d w χ.1‖ := by
      apply congrArg ((d.L : ℝ) ^ 3 / d.N + ·)
      apply Finset.sum_congr rfl
      intro χ hχ
      exact norm_nonprincipal_term d u v w χ
    _ = _ := by
      rw [tripleProductSum_nonprincipal_eq_subtype, Finset.mul_sum]

lemma Q0_pos_assembly (d : Data) : 0 < Q0 d := by
  rw [Q0]
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  have hN : (0 : ℝ) < d.N := by exact_mod_cast N_pos d
  positivity

/-- Exact finite (3.9)-shape estimate, before inserting an asymptotic bound
 for the discarded set. -/
lemma trilinear_norm_div_Q0_le (d : Data) (u v w : Weight d.L) :
    ‖trilinearSum d u v w‖ / Q0 d ≤ 1 / Real.sqrt d.N +
      (Real.sqrt d.p / Real.sqrt d.N) *
        tripleProductSum d u v w (nonprincipalCharacters d) := by
  have h := trilinear_norm_le_expansion_bound d u v w
  have hQ := Q0_pos_assembly d
  have hdiv := div_le_div_of_nonneg_right h hQ.le
  rw [add_div] at hdiv
  refine hdiv.trans_eq ?_
  rw [Q0]
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  have hN : (0 : ℝ) < d.N := by exact_mod_cast N_pos d
  have hsN : 0 < Real.sqrt (d.N : ℝ) := Real.sqrt_pos.2 hN
  have hsP : 0 ≤ Real.sqrt (d.p : ℝ) := Real.sqrt_nonneg _
  have hsNsq : Real.sqrt (d.N : ℝ) ^ 2 = d.N := Real.sq_sqrt hN.le
  field_simp
  rw [hsNsq]

/-- The retained-plus-discarded form of the exact expansion estimate. -/
lemma trilinear_norm_div_Q0_le_retained (d : Data) (u v w : Weight d.L)
    (F : LargeSet d) (hF : F ⊆ nonprincipalCharacters d) :
    ‖trilinearSum d u v w‖ / Q0 d ≤ 1 / Real.sqrt d.N +
      (Real.sqrt d.p / Real.sqrt d.N) *
        (tripleProductSum d u v w (discardedCharacters d F) +
          tripleProductSum d u v w F) := by
  have h := trilinear_norm_div_Q0_le d u v w
  rw [← stability_tripleProductSum_nonprincipal_split d u v w F hF] at h
  exact h

lemma tendsto_retained_of_upper {ι : Type*} {l : Filter ι}
    (S E R A B K : ι → ℝ)
    (hupper : ∀ᶠ j in l, R j ≤ A j + B j * (E j + S j))
    (hSK : ∀ᶠ j in l, S j ≤ K j)
    (hR : Filter.Tendsto R l (nhds 1)) (hA : Filter.Tendsto A l (nhds 0))
    (hB : Filter.Tendsto B l (nhds 1)) (hE : Filter.Tendsto E l (nhds 0))
    (hK : Filter.Tendsto K l (nhds 1)) : Filter.Tendsto S l (nhds 1) := by
  have hBpos : ∀ᶠ j in l, 0 < B j := (tendsto_order.1 hB).1 0 zero_lt_one
  have hlow : ∀ᶠ j in l, (R j - A j) / B j - E j ≤ S j := by
    filter_upwards [hBpos, hupper] with j hBj hj
    have hdiv : (R j - A j) / B j ≤ E j + S j := by
      apply (div_le_iff₀ hBj).2
      nlinarith [hj]
    linarith
  have hlim : Filter.Tendsto (fun j => (R j - A j) / B j - E j) l (nhds 1) := by
    have hdiv := (hR.sub hA).div hB one_ne_zero
    have hsub := hdiv.sub hE
    simpa using hsub
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim hK hlow hSK

lemma tendsto_inv_sqrt_L {ι : Type*} {l : Filter ι} (d : ι → Data)
    (hL : Filter.Tendsto (fun j => (d j).L) l atTop) :
    Filter.Tendsto (fun j => 1 / Real.sqrt ((d j).L : ℝ)) l (nhds 0) := by
  have hLreal : Filter.Tendsto (fun j => ((d j).L : ℝ)) l atTop := by
    exact tendsto_natCast_atTop_atTop.comp hL
  have hsqrt : Filter.Tendsto (fun j => Real.sqrt ((d j).L : ℝ)) l atTop :=
    Real.tendsto_sqrt_atTop.comp hLreal
  have ht : Filter.Tendsto (fun j => (Real.sqrt ((d j).L : ℝ))⁻¹) l (nhds 0) :=
    (tendsto_inv_atTop_zero.comp hsqrt).congr (fun j => rfl)
  simpa [one_div] using ht

lemma tendsto_principal_coefficient {ι : Type*} {l : Filter ι} (d : ι → Data)
    (hL : Filter.Tendsto (fun j => (d j).L) l atTop) :
    Filter.Tendsto (fun j => 1 / Real.sqrt ((d j).N : ℝ)) l (nhds 0) := by
  have hbound : ∀ j, 1 / Real.sqrt ((d j).N : ℝ) ≤
      1 / Real.sqrt ((d j).L : ℝ) := by
    intro j
    apply one_div_le_one_div_of_le (Real.sqrt_pos.2 (by exact_mod_cast (d j).hL))
    apply Real.sqrt_le_sqrt
    exact_mod_cast (d j).L_le_N
  apply squeeze_zero' (Filter.Eventually.of_forall fun j => by positivity)
    (Filter.Eventually.of_forall hbound)
  exact tendsto_inv_sqrt_L d hL

lemma tendsto_nonprincipal_coefficient {ι : Type*} {l : Filter ι} (d : ι → Data)
    (hL : Filter.Tendsto (fun j => (d j).L) l atTop) :
    Filter.Tendsto (fun j => Real.sqrt ((d j).p : ℝ) /
      Real.sqrt ((d j).N : ℝ)) l (nhds 1) := by
  have hInv : Filter.Tendsto (fun j => 1 / ((d j).L : ℝ)) l (nhds 0) := by
    have hLreal : Filter.Tendsto (fun j => ((d j).L : ℝ)) l atTop :=
      tendsto_natCast_atTop_atTop.comp hL
    have ht : Filter.Tendsto (fun j => (((d j).L : ℝ))⁻¹) l (nhds 0) :=
      (tendsto_inv_atTop_zero.comp hLreal).congr (fun j => rfl)
    simpa [one_div] using ht
  have hupperlim : Filter.Tendsto (fun j => 1 + 1 / ((d j).L : ℝ)) l (nhds 1) := by
    simpa using tendsto_const_nhds.add hInv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupperlim
  · exact Filter.Eventually.of_forall fun j => (d j).sqrt_ratio_bounds.1
  · apply Filter.Eventually.of_forall
    intro j
    have h := (d j).sqrt_ratio_error_le_one_div_L
    linarith

lemma Q_pos_of_lower (d : Data) : 0 < Q d :=
  (Q0_pos_assembly d).trans_le (Q_lower_bound d)

lemma tendsto_norm_trilinear_div_Q0 {ι : Type*} {l : Filter ι}
    (d : ι → Data) (u v w : ∀ j, Weight (d j).L)
    (hnear : Filter.Tendsto
      (fun j => ‖trilinearSum (d j) (u j) (v j) (w j)‖ / (d j).Q) l (nhds 1))
    (hmagnitude : Filter.Tendsto (fun j => (d j).Q / (d j).Q0) l (nhds 1)) :
    Filter.Tendsto
      (fun j => ‖trilinearSum (d j) (u j) (v j) (w j)‖ / (d j).Q0) l (nhds 1) := by
  have hid : ∀ j, ‖trilinearSum (d j) (u j) (v j) (w j)‖ / (d j).Q0 =
      (‖trilinearSum (d j) (u j) (v j) (w j)‖ / (d j).Q) * ((d j).Q / (d j).Q0) := by
    intro j
    have hQ : (d j).Q ≠ 0 := (Q_pos_of_lower (d j)).ne'
    field_simp
  have hlim := hnear.mul hmagnitude
  apply Filter.Tendsto.congr' (Filter.Eventually.of_forall fun j => (hid j).symm)
  simpa using hlim

/-- Conditional sequence/filter form of Theorem 1.1's stability half.  The
 denominator in `hnear` is the actual `Q`; `hmagnitude` is the separate sharp
 magnitude input.  The remaining large-set inputs are exactly the estimates
 supplied by (3.1)–(3.7). -/
theorem tendsto_defect_of_nearMaximiser_largeSet {ι : Type*} {l : Filter ι}
    (d : ι → Data) (u v w : ∀ j, Weight (d j).L)
    (F : ∀ j, LargeSet (d j)) (Cu Cv Cw : ι → ℝ)
    (hEu : ∀ j, legEnergy (d j) (u j) (F j) ≤ Cu j)
    (hEv : ∀ j, legEnergy (d j) (v j) (F j) ≤ Cv j)
    (hEw : ∀ j, legEnergy (d j) (w j) (F j) ≤ Cw j)
    (hCu : Filter.Tendsto Cu l (nhds 1))
    (hCv : Filter.Tendsto Cv l (nhds 1))
    (hCw : Filter.Tendsto Cw l (nhds 1))
    (hdisc : Filter.Tendsto
      (fun j => tripleProductSum (d j) (u j) (v j) (w j)
        (discardedCharacters (d j) (F j))) l (nhds 0))
    (hFsubset : ∀ j, F j ⊆ nonprincipalCharacters (d j))
    (hL : Filter.Tendsto (fun j => (d j).L) l atTop)
    (hnear : Filter.Tendsto
      (fun j => ‖trilinearSum (d j) (u j) (v j) (w j)‖ / (d j).Q) l (nhds 1))
    (hmagnitude : Filter.Tendsto (fun j => (d j).Q / (d j).Q0) l (nhds 1)) :
    Filter.Tendsto (fun j => defect (d j) (u j) (v j) (w j)) l (nhds 0) := by
  have hR := tendsto_norm_trilinear_div_Q0 d u v w hnear hmagnitude
  have hA := tendsto_principal_coefficient d hL
  have hB := tendsto_nonprincipal_coefficient d hL
  have hK : Filter.Tendsto (fun j => Real.sqrt (Cv j) * Real.sqrt (Cw j)) l (nhds 1) := by
    simpa using hCv.sqrt.mul hCw.sqrt
  have hSK : ∀ j, tripleProductSum (d j) (u j) (v j) (w j) (F j) ≤
      Real.sqrt (Cv j) * Real.sqrt (Cw j) := by
    intro j
    let m := maximumModulus (d j) (u j) (F j)
    have hm0 : 0 ≤ m := maximumModulus_nonneg _ _ _
    have hm1 : m ≤ 1 := maximumModulus_le_one _ _ _
    have hv := Real.sqrt_le_sqrt (hEv j)
    have hw := Real.sqrt_le_sqrt (hEw j)
    calc
      _ ≤ m * Real.sqrt (legEnergy (d j) (v j) (F j)) *
          Real.sqrt (legEnergy (d j) (w j) (F j)) :=
        tripleProductSum_le_maximum _ _ _ _ _
      _ ≤ m * Real.sqrt (Cv j) * Real.sqrt (legEnergy (d j) (w j) (F j)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hv hm0) (Real.sqrt_nonneg _)
      _ ≤ m * Real.sqrt (Cv j) * Real.sqrt (Cw j) := by
        exact mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ 1 * (Real.sqrt (Cv j) * Real.sqrt (Cw j)) := by
        rw [show m * Real.sqrt (Cv j) * Real.sqrt (Cw j) =
          m * (Real.sqrt (Cv j) * Real.sqrt (Cw j)) by ring]
        exact mul_le_mul_of_nonneg_right hm1 (by positivity)
      _ = _ := by ring
  have hS : Filter.Tendsto
      (fun j => tripleProductSum (d j) (u j) (v j) (w j) (F j)) l (nhds 1) := by
    refine tendsto_retained_of_upper
      (fun j => tripleProductSum (d j) (u j) (v j) (w j) (F j))
      (fun j => tripleProductSum (d j) (u j) (v j) (w j)
        (discardedCharacters (d j) (F j)))
      (fun j => ‖trilinearSum (d j) (u j) (v j) (w j)‖ / (d j).Q0)
      (fun j => 1 / Real.sqrt ((d j).N : ℝ))
      (fun j => Real.sqrt ((d j).p : ℝ) / Real.sqrt ((d j).N : ℝ))
      (fun j => Real.sqrt (Cv j) * Real.sqrt (Cw j)) ?_ ?_ hR hA hB hdisc hK
    · exact Filter.Eventually.of_forall fun j =>
        trilinear_norm_div_Q0_le_retained (d j) (u j) (v j) (w j) (F j) (hFsubset j)
    · exact Filter.Eventually.of_forall hSK
  refine tendsto_defect_of_largeSet_estimates d u v w F Cu Cv Cw
    hEu hEv hEw hCu hCv hCw hS ?_
  intro j χ hχ
  exact (mem_nonprincipalCharacters (d j) χ).1 (hFsubset j hχ)

/-- The arbitrary-sequence and uniform epsilon–deficit formulations are
 equivalent; this is the converse of
 `uniformStability_implies_sequenceStability`. -/
theorem uniformStability_of_sequenceStability {β : ℝ}
    (H : SequenceStabilityStatement β) : UniformStabilityStatement β := by
  classical
  intro ε hε
  by_contra h
  push Not at h
  have hj (j : ℕ) := h (1 / ((j : ℝ) + 1)) (by positivity) j
  choose d hdRange hdL u v w hratio hdef using hj
  have hLd : Filter.Tendsto (fun j => (d j).L) atTop atTop := by
    apply tendsto_atTop_mono hdL
    exact tendsto_id
  have hupper : ∀ j, ‖trilinearSum (d j) (u j) (v j) (w j)‖ / (d j).Q ≤ 1 := by
    intro j
    apply (div_le_one (Q_pos_of_lower (d j))).2
    exact norm_trilinearSum_le_Q _ _ _ _
  have hsmall : Filter.Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlowerlim : Filter.Tendsto (fun j : ℕ => 1 - 1 / ((j : ℝ) + 1)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hsmall
  have hr : Filter.Tendsto
      (fun j => ‖trilinearSum (d j) (u j) (v j) (w j)‖ / (d j).Q) atTop (nhds 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowerlim tendsto_const_nhds
    · exact Filter.Eventually.of_forall fun j => (hratio j).le
    · exact Filter.Eventually.of_forall hupper
  have hlim := H d hdRange hLd u v w hr
  have hev : ∀ᶠ j in atTop, (d j).defect (u j) (v j) (w j) < ε :=
    (tendsto_order.1 hlim).2 ε hε
  have hfalse : ∀ᶠ _j : ℕ in atTop, False := by
    filter_upwards [hev] with j hj
    exact (not_le_of_gt hj) (hdef j)
  obtain ⟨j, hj⟩ := hfalse.exists
  exact hj

/-- The two source-faithful stability formulations are equivalent. -/
theorem uniformStability_iff_sequenceStability {β : ℝ} :
    UniformStabilityStatement β ↔ SequenceStabilityStatement β :=
  ⟨uniformStability_implies_sequenceStability, uniformStability_of_sequenceStability⟩

/-- Uniform magnitude implies the same limit along every admissible sequence. -/
theorem tendsto_Q_div_Q0_of_uniformMagnitude {β : ℝ}
    (H : UniformMagnitudeStatement β) (seq : ℕ → Data)
    (hseq : ∀ j, InRange (seq j) β)
    (hL : Filter.Tendsto (fun j => (seq j).L) atTop atTop) :
    Filter.Tendsto (fun j => (seq j).Q / (seq j).Q0) atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L₀, HL⟩ := H (ε / 2) (half_pos hε)
  have hev : ∀ᶠ j in atTop, L₀ ≤ (seq j).L :=
    hL.eventually (eventually_ge_atTop L₀)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun j hj => ?_⟩
  have h := HL (seq j) (hseq j) (hN j hj)
  rw [Real.dist_eq]
  exact h.trans_lt (half_lt_self hε)


/-- Version with a single Gram-error majorant, discharged by the checked
 Pólya–Vinogradov/Gram estimate for each leg. -/
theorem tendsto_defect_of_nearMaximiser_largeSet_gram {ι : Type*} {l : Filter ι}
    (d : ι → Data) (u v w : ∀ j, Weight (d j).L)
    (F : ∀ j, LargeSet (d j)) (E : ι → ℝ)
    (hgram : ∀ j, ((F j).card : ℝ) *
      (2 * Real.sqrt ((d j).p) * Real.log ((d j).p) / (d j).L) ≤ E j)
    (hE : Filter.Tendsto E l (nhds 0))
    (hdisc : Filter.Tendsto
      (fun j => tripleProductSum (d j) (u j) (v j) (w j)
        (discardedCharacters (d j) (F j))) l (nhds 0))
    (hFsubset : ∀ j, F j ⊆ nonprincipalCharacters (d j))
    (hL : Filter.Tendsto (fun j => (d j).L) l atTop)
    (hnear : Filter.Tendsto
      (fun j => ‖trilinearSum (d j) (u j) (v j) (w j)‖ / (d j).Q) l (nhds 1))
    (hmagnitude : Filter.Tendsto (fun j => (d j).Q / (d j).Q0) l (nhds 1)) :
    Filter.Tendsto (fun j => defect (d j) (u j) (v j) (w j)) l (nhds 0) := by
  have hmajor : ∀ a : (∀ j, Weight (d j).L), ∀ j,
      legEnergy (d j) (a j) (F j) ≤ 1 + E j := by
    intro a j
    have h := largeSet_energy_le_checked (d j) (F j) (a j)
    rw [← legEnergy_eq_subtype] at h
    linarith [hgram j]
  have hlim : Filter.Tendsto (fun j => 1 + E j) l (nhds 1) := by
    simpa using tendsto_const_nhds.add hE
  exact tendsto_defect_of_nearMaximiser_largeSet d u v w F
    (fun j => 1 + E j) (fun j => 1 + E j) (fun j => 1 + E j)
    (hmajor u) (hmajor v) (hmajor w) hlim hlim hlim hdisc hFsubset hL hnear hmagnitude

/-- Combined magnitude-and-stability sequence statement, with the remaining
 large-set estimates explicit. -/
theorem tendsto_defect_of_nearMaximiser_largeSet_of_uniformMagnitude {β : ℝ}
    (Hmag : UniformMagnitudeStatement β)
    (d : ℕ → Data) (hd : ∀ j, InRange (d j) β)
    (u v w : ∀ j, Weight (d j).L)
    (F : ∀ j, LargeSet (d j)) (Cu Cv Cw : ℕ → ℝ)
    (hEu : ∀ j, legEnergy (d j) (u j) (F j) ≤ Cu j)
    (hEv : ∀ j, legEnergy (d j) (v j) (F j) ≤ Cv j)
    (hEw : ∀ j, legEnergy (d j) (w j) (F j) ≤ Cw j)
    (hCu : Filter.Tendsto Cu atTop (nhds 1))
    (hCv : Filter.Tendsto Cv atTop (nhds 1))
    (hCw : Filter.Tendsto Cw atTop (nhds 1))
    (hdisc : Filter.Tendsto
      (fun j => tripleProductSum (d j) (u j) (v j) (w j)
        (discardedCharacters (d j) (F j))) atTop (nhds 0))
    (hFsubset : ∀ j, F j ⊆ nonprincipalCharacters (d j))
    (hL : Filter.Tendsto (fun j => (d j).L) atTop atTop)
    (hnear : Filter.Tendsto
      (fun j => ‖trilinearSum (d j) (u j) (v j) (w j)‖ / (d j).Q) atTop (nhds 1)) :
    Filter.Tendsto (fun j => defect (d j) (u j) (v j) (w j)) atTop (nhds 0) := by
  exact tendsto_defect_of_nearMaximiser_largeSet d u v w F Cu Cv Cw
    hEu hEv hEw hCu hCv hCw hdisc hFsubset hL hnear
    (tendsto_Q_div_Q0_of_uniformMagnitude Hmag d hd hL)

/-- Explicit majorant for the Gram error from a power bound on the retained
 set and the range bound on `p`. -/
lemma gramError_le_of_card_le {d : Data} (F : LargeSet d) {K α β : ℝ}
    (hK : 0 ≤ K) (hβ : 0 ≤ β)
    (hcard : (F.card : ℝ) ≤ K * (d.L : ℝ) ^ α)
    (hpβ : (d.p : ℝ) ≤ (d.L : ℝ) ^ β) :
    (F.card : ℝ) * (2 * Real.sqrt d.p * Real.log d.p / d.L) ≤
      2 * K * β * ((d.L : ℝ) ^ (α + β / 2 - 1) * Real.log d.L) := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  have hlogL : 0 ≤ Real.log (d.L : ℝ) := Real.log_natCast_nonneg d.L
  have hsqrt : Real.sqrt (d.p : ℝ) ≤ (d.L : ℝ) ^ (β / 2) := by
    rw [Real.sqrt_eq_rpow]
    calc
      (d.p : ℝ) ^ (1 / 2 : ℝ) ≤ ((d.L : ℝ) ^ β) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hp.le hpβ (by positivity)
      _ = (d.L : ℝ) ^ (β / 2) := by
        rw [← Real.rpow_mul hL.le]
        congr 1
        ring
  have hlog : Real.log (d.p : ℝ) ≤ β * Real.log (d.L : ℝ) := by
    have h := Real.log_le_log hp hpβ
    rw [Real.log_rpow hL] at h
    exact h
  have hβlog : 0 ≤ β * Real.log (d.L : ℝ) := mul_nonneg hβ hlogL
  have hlogp : 0 ≤ Real.log (d.p : ℝ) := Real.log_nonneg (by exact_mod_cast d.hp.one_lt.le)
  have hleft : 0 ≤ 2 * Real.sqrt (d.p : ℝ) * Real.log (d.p : ℝ) / d.L := by
    positivity
  have hprod : 2 * Real.sqrt (d.p : ℝ) * Real.log (d.p : ℝ) / d.L ≤
      2 * (d.L : ℝ) ^ (β / 2) * (β * Real.log (d.L : ℝ)) / d.L := by
    apply div_le_div_of_nonneg_right _ hL.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by positivity)) hlog
      hlogp (by positivity)
  have hcard' := mul_le_mul_of_nonneg_right hcard hleft
  have hright : 0 ≤ 2 * (d.L : ℝ) ^ (β / 2) * (β * Real.log (d.L : ℝ)) / d.L := by
    positivity
  have hprod' := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg F.card)
  calc
    _ ≤ (K * (d.L : ℝ) ^ α) *
        (2 * Real.sqrt (d.p : ℝ) * Real.log (d.p : ℝ) / d.L) := hcard'
    _ ≤ (K * (d.L : ℝ) ^ α) *
        (2 * (d.L : ℝ) ^ (β / 2) * (β * Real.log (d.L : ℝ)) / d.L) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 2 * K * β * ((d.L : ℝ) ^ (α + β / 2 - 1) * Real.log d.L) := by
      rw [Real.rpow_sub hL, Real.rpow_add hL, Real.rpow_one]
      field_simp

/-- The Gram error tends to zero along every admissible sequence on which
 `F.card ≤ K*L^α`, provided `α+β/2<1`. -/
theorem tendsto_gramError_of_card_le {ι : Type*} {l : Filter ι}
    (d : ι → Data) (F : ∀ j, LargeSet (d j)) {K α β : ℝ}
    (hK : 0 ≤ K) (hβ : 0 ≤ β) (hγ : 0 < 1 - α - β / 2)
    (hcard : ∀ j, ((F j).card : ℝ) ≤ K * ((d j).L : ℝ) ^ α)
    (hpβ : ∀ j, ((d j).p : ℝ) ≤ ((d j).L : ℝ) ^ β)
    (hL : Filter.Tendsto (fun j => (d j).L) l atTop) :
    Filter.Tendsto (fun j => ((F j).card : ℝ) *
      (2 * Real.sqrt ((d j).p) * Real.log ((d j).p) / (d j).L)) l (nhds 0) := by
  let γ : ℝ := 1 - α - β / 2
  have hγpos : 0 < γ := hγ
  have hLreal : Filter.Tendsto (fun j => ((d j).L : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hL
  have hbase : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ γ) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hγpos).tendsto_div_nhds_zero
  have hcomp : Filter.Tendsto (fun j => Real.log ((d j).L : ℝ) /
      ((d j).L : ℝ) ^ γ) l (nhds 0) :=
    (hbase.comp hLreal).congr (fun j => rfl)
  have hpoweq : ∀ j, ((d j).L : ℝ) ^ (α + β / 2 - 1) * Real.log ((d j).L : ℝ) =
      Real.log ((d j).L : ℝ) / ((d j).L : ℝ) ^ γ := by
    intro j
    have hL0 : (0 : ℝ) ≤ (d j).L := Nat.cast_nonneg _
    rw [show α + β / 2 - 1 = -γ by dsimp [γ]; ring,
      Real.rpow_neg hL0, div_eq_mul_inv, mul_comm]
  have hprod : Filter.Tendsto (fun j => ((d j).L : ℝ) ^ (α + β / 2 - 1) *
      Real.log ((d j).L : ℝ)) l (nhds 0) := by
    apply Filter.Tendsto.congr' (Filter.Eventually.of_forall fun j => (hpoweq j).symm)
    exact hcomp
  have hmajor : Filter.Tendsto (fun j => 2 * K * β *
      (((d j).L : ℝ) ^ (α + β / 2 - 1) * Real.log ((d j).L : ℝ))) l (nhds 0) := by
    simpa using hprod.const_mul (2 * K * β)
  apply squeeze_zero'
  · apply Filter.Eventually.of_forall
    intro j
    have hlogp : 0 ≤ Real.log ((d j).p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (d j).hp.one_lt.le)
    positivity
  · apply Filter.Eventually.of_forall
    intro j
    exact gramError_le_of_card_le (F j) hK hβ (hcard j) (hpβ j)
  · exact hmajor

/-- A uniform loss of `1/100` is more than sufficient for the Gram error
 throughout the open range `β < 9/7`; no endpoint statement is made. -/
lemma gram_margin_one_hundredth {β : ℝ} (hβ : β < 9 / 7) :
    0 < 1 - (1 / 10 + 1 / 100) - β / 2 := by
  linarith

/-- Stability with the large-set cardinality bound as the only Gram-side
 asymptotic input. -/
theorem tendsto_defect_of_nearMaximiser_largeSet_card {ι : Type*} {l : Filter ι}
    (d : ι → Data) (u v w : ∀ j, Weight (d j).L)
    (F : ∀ j, LargeSet (d j)) {K α β : ℝ}
    (hK : 0 ≤ K) (hβ : 0 ≤ β) (hγ : 0 < 1 - α - β / 2)
    (hcard : ∀ j, ((F j).card : ℝ) ≤ K * ((d j).L : ℝ) ^ α)
    (hpβ : ∀ j, ((d j).p : ℝ) ≤ ((d j).L : ℝ) ^ β)
    (hdisc : Filter.Tendsto
      (fun j => tripleProductSum (d j) (u j) (v j) (w j)
        (discardedCharacters (d j) (F j))) l (nhds 0))
    (hFsubset : ∀ j, F j ⊆ nonprincipalCharacters (d j))
    (hL : Filter.Tendsto (fun j => (d j).L) l atTop)
    (hnear : Filter.Tendsto
      (fun j => ‖trilinearSum (d j) (u j) (v j) (w j)‖ / (d j).Q) l (nhds 1))
    (hmagnitude : Filter.Tendsto (fun j => (d j).Q / (d j).Q0) l (nhds 1)) :
    Filter.Tendsto (fun j => defect (d j) (u j) (v j) (w j)) l (nhds 0) := by
  apply tendsto_defect_of_nearMaximiser_largeSet_gram d u v w F
    (fun j => ((F j).card : ℝ) *
      (2 * Real.sqrt ((d j).p) * Real.log ((d j).p) / (d j).L))
  · exact fun j => le_rfl
  · exact tendsto_gramError_of_card_le d F hK hβ hγ hcard hpβ hL
  · exact hdisc
  · exact hFsubset
  · exact hL
  · exact hnear
  · exact hmagnitude

/-- A single negative-power bound for all three error terms in the open
 subcritical range. -/
theorem errorTerms_le_three_rpow_neg {β : ℝ} (d : Data) (hd : InRange d β)
    (hβ : β < 9 / 7) :
    d.errorTerms ≤ 3 * (d.L : ℝ) ^ (-min (9 / 7 - β) (1 / 70)) := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  have hL1 : (1 : ℝ) ≤ d.L := by exact_mod_cast d.hL
  let γ := min (9 / 7 - β) (1 / 70)
  have hγδ : γ ≤ 9 / 7 - β := min_le_left _ _
  have hγ70 : γ ≤ (1 / 70 : ℝ) := min_le_right _ _
  have hfirst : (d.p : ℝ) ^ (3 / 4 : ℝ) / d.L ≤ (d.L : ℝ) ^ (-γ) := by
    have hnum := Real.rpow_le_rpow hp.le hd (by norm_num : (0 : ℝ) ≤ 3 / 4)
    calc
      _ ≤ ((d.L : ℝ) ^ β) ^ (3 / 4 : ℝ) / d.L :=
        div_le_div_of_nonneg_right hnum hL.le
      _ = (d.L : ℝ) ^ (β * (3 / 4) - 1) := by
        rw [← Real.rpow_mul hL.le]
        conv_lhs =>
          rhs
          rw [← Real.rpow_one (d.L : ℝ)]
        rw [← Real.rpow_sub hL]
      _ ≤ (d.L : ℝ) ^ (-γ) := by
        apply Real.rpow_le_rpow_of_exponent_le hL1
        dsimp [γ] at hγ70
        nlinarith
  have hsecond : (d.p : ℝ) ^ (7 / 6 : ℝ) / (d.L : ℝ) ^ (3 / 2 : ℝ) ≤
      (d.L : ℝ) ^ (-γ) := by
    have hnum := Real.rpow_le_rpow hp.le hd (by norm_num : (0 : ℝ) ≤ 7 / 6)
    calc
      _ ≤ ((d.L : ℝ) ^ β) ^ (7 / 6 : ℝ) / (d.L : ℝ) ^ (3 / 2 : ℝ) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ = (d.L : ℝ) ^ (β * (7 / 6) - 3 / 2) := by
        rw [← Real.rpow_mul hL.le, ← Real.rpow_sub hL]
      _ ≤ (d.L : ℝ) ^ (-γ) := by
        apply Real.rpow_le_rpow_of_exponent_le hL1
        dsimp [γ] at hγδ
        nlinarith
  have hthird : (d.p : ℝ) / (d.L : ℝ) ^ (13 / 10 : ℝ) ≤ (d.L : ℝ) ^ (-γ) := by
    have hnum : (d.p : ℝ) ≤ (d.L : ℝ) ^ β := hd
    calc
      _ ≤ (d.L : ℝ) ^ β / (d.L : ℝ) ^ (13 / 10 : ℝ) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ = (d.L : ℝ) ^ (β - 13 / 10) := by rw [← Real.rpow_sub hL]
      _ ≤ (d.L : ℝ) ^ (-γ) := by
        apply Real.rpow_le_rpow_of_exponent_le hL1
        dsimp [γ] at hγ70
        nlinarith
  rw [errorTerms]
  calc
    _ ≤ (d.L : ℝ) ^ (-γ) + (d.L : ℝ) ^ (-γ) + (d.L : ℝ) ^ (-γ) := by
      exact add_le_add (add_le_add hfirst hsecond) hthird
    _ = 3 * (d.L : ℝ) ^ (-γ) := by ring

lemma stability_E_nonneg (d : Data) : 0 ≤ d.E := by
  rw [E]
  positivity

/-- The subcritical error tends to zero with an explicit power saving. -/
theorem E_le_three_rpow_neg {β : ℝ} (d : Data) (hd : InRange d β)
    (hβ : β < 9 / 7) :
    d.E ≤ 3 * (d.L : ℝ) ^ (-min (9 / 7 - β) (1 / 70)) :=
  (E_le_errorTerms d).trans (errorTerms_le_three_rpow_neg d hd hβ)

theorem tendsto_E_of_subcritical {β : ℝ} {ι : Type*} {l : Filter ι}
    (hβ : β < 9 / 7) (d : ι → Data) (hd : ∀ j, InRange (d j) β)
    (hL : Filter.Tendsto (fun j => (d j).L) l atTop) :
    Filter.Tendsto (fun j => (d j).E) l (nhds 0) := by
  let γ := min (9 / 7 - β) (1 / 70)
  have hγ : 0 < γ := by
    apply lt_min
    · linarith
    · norm_num
  have hLreal : Filter.Tendsto (fun j => ((d j).L : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hL
  have hpow : Filter.Tendsto (fun j => ((d j).L : ℝ) ^ (-γ)) l (nhds 0) :=
    (tendsto_rpow_neg_atTop hγ).comp hLreal
  have hmajor : Filter.Tendsto (fun j => 3 * ((d j).L : ℝ) ^ (-γ)) l (nhds 0) := by
    simpa using hpow.const_mul 3
  apply squeeze_zero' (Filter.Eventually.of_forall fun j => stability_E_nonneg (d j))
  · apply Filter.Eventually.of_forall
    intro j
    exact E_le_three_rpow_neg (d j) (hd j) hβ
  · exact hmajor

/-- The exact majorant produced by the discarded third-moment estimate. -/
def discardedMajorant (d : Data) (Cs Cf ε : ℝ) : ℝ :=
  3 * ((Cs * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ (-(1 / 20 : ℝ)) + d.E)) ^ (1 / 3 : ℝ) *
    (Cf * (d.L : ℝ) ^ ε * (1 + d.E)) ^ (1 / 3 : ℝ) *
      (Cf * (d.L : ℝ) ^ ε * (1 + d.E)) ^ (1 / 3 : ℝ))

/-- The discarded majorant is bounded by a constant times one power of `L`. -/
lemma discardedMajorant_le_power {d : Data} {Cs Cf ε δ γ : ℝ}
    (hCs : 0 ≤ Cs) (hCf : 0 ≤ Cf) (hγ : 0 ≤ γ)
    (hδη : δ ≤ (1 / 20 : ℝ)) (hδγ : δ ≤ γ)
    (hE : d.E ≤ 3 * (d.L : ℝ) ^ (-γ)) :
    discardedMajorant d Cs Cf ε ≤
      3 * ((4 * Cs) ^ (1 / 3 : ℝ) * (4 * Cf) ^ (1 / 3 : ℝ) *
        (4 * Cf) ^ (1 / 3 : ℝ) * (d.L : ℝ) ^ (ε - δ / 3)) := by
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  have hL1 : (1 : ℝ) ≤ d.L := by exact_mod_cast d.hL
  have hE0 : 0 ≤ d.E := stability_E_nonneg d
  have hsmall : (d.L : ℝ) ^ (-(1 / 20 : ℝ)) + d.E ≤ 4 * (d.L : ℝ) ^ (-δ) := by
    have h1 : (d.L : ℝ) ^ (-(1 / 20 : ℝ)) ≤ (d.L : ℝ) ^ (-δ) := by
      apply Real.rpow_le_rpow_of_exponent_le hL1
      linarith
    have h2 : (d.L : ℝ) ^ (-γ) ≤ (d.L : ℝ) ^ (-δ) := by
      apply Real.rpow_le_rpow_of_exponent_le hL1
      linarith
    linarith
  have hE1 : 1 + d.E ≤ 4 := by
    have h1 : (d.L : ℝ) ^ (-γ) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le hL1 (show -γ ≤ 0 by linarith)
      simpa using h
    linarith
  have hA0 : 0 ≤ Cs * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ (-(1 / 20 : ℝ)) + d.E) := by
    positivity
  have hA : Cs * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ (-(1 / 20 : ℝ)) + d.E) ≤
      4 * Cs * (d.L : ℝ) ^ (ε - δ) := by
    calc
      _ ≤ Cs * (d.L : ℝ) ^ ε * (4 * (d.L : ℝ) ^ (-δ)) := by
        exact mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = 4 * Cs * (d.L : ℝ) ^ (ε - δ) := by
        rw [Real.rpow_sub hL, Real.rpow_neg hL.le]
        ring
  have hB : Cf * (d.L : ℝ) ^ ε * (1 + d.E) ≤ 4 * Cf * (d.L : ℝ) ^ ε := by
    calc
      _ ≤ Cf * (d.L : ℝ) ^ ε * 4 :=
        mul_le_mul_of_nonneg_left hE1 (by positivity)
      _ = 4 * Cf * (d.L : ℝ) ^ ε := by ring
  have hrootA := Real.rpow_le_rpow hA0 hA (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hB0 : 0 ≤ Cf * (d.L : ℝ) ^ ε * (1 + d.E) := by positivity
  have hrootB := Real.rpow_le_rpow hB0 hB (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [discardedMajorant]
  calc
    _ ≤ 3 * ((4 * Cs * (d.L : ℝ) ^ (ε - δ)) ^ (1 / 3 : ℝ) *
        (4 * Cf * (d.L : ℝ) ^ ε) ^ (1 / 3 : ℝ) *
          (4 * Cf * (d.L : ℝ) ^ ε) ^ (1 / 3 : ℝ)) := by
      have hAr0 : 0 ≤ (4 * Cs * (d.L : ℝ) ^ (ε - δ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_nonneg (by positivity) _
      have hBr0 : 0 ≤ (4 * Cf * (d.L : ℝ) ^ ε) ^ (1 / 3 : ℝ) :=
        Real.rpow_nonneg (by positivity) _
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul hrootA hrootB (Real.rpow_nonneg hB0 _) hAr0) hrootB
          (Real.rpow_nonneg hB0 _) (mul_nonneg hAr0 hBr0)) (by norm_num)
    _ = 3 * ((4 * Cs) ^ (1 / 3 : ℝ) * (4 * Cf) ^ (1 / 3 : ℝ) *
        (4 * Cf) ^ (1 / 3 : ℝ) * (d.L : ℝ) ^ (ε - δ / 3)) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 4 * Cs) (Real.rpow_nonneg hL.le _),
        Real.mul_rpow (by positivity : 0 ≤ 4 * Cf) (Real.rpow_nonneg hL.le _)]
      rw [← Real.rpow_mul hL.le, ← Real.rpow_mul hL.le]
      calc
        _ = 3 * ((4 * Cs) ^ (1 / 3 : ℝ) * (4 * Cf) ^ (1 / 3 : ℝ) *
            (4 * Cf) ^ (1 / 3 : ℝ) *
            ((d.L : ℝ) ^ ((ε - δ) * (1 / 3)) * (d.L : ℝ) ^ (ε * (1 / 3)) *
              (d.L : ℝ) ^ (ε * (1 / 3)))) := by ring
        _ = _ := by
          rw [← Real.rpow_add hL, ← Real.rpow_add hL]
          ring_nf

/-- The CGL frozen range follows from any real power range with exponent at
 most `3/2`. -/
lemma frozenRange_of_inRange_of_beta_le {β : ℝ} (d : Data) (hd : InRange d β)
    (hβ : β ≤ 3 / 2) : FrozenRange d := by
  apply hd.trans
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast d.hL) hβ

/-- The discarded third-moment majorant tends to zero for every fixed
 subcritical exponent. -/
theorem tendsto_discardedMajorant_of_subcritical {β : ℝ} (hβ : β < 9 / 7)
    {Cs Cf : ℝ} (hCs : 0 ≤ Cs) (hCf : 0 ≤ Cf)
    {ι : Type*} {l : Filter ι} (d : ι → Data) (hd : ∀ j, InRange (d j) β)
    (hL : Filter.Tendsto (fun j => (d j).L) l atTop) :
    Filter.Tendsto (fun j => discardedMajorant (d j) Cs Cf
      (min (1 / 20 : ℝ) (min (9 / 7 - β) (1 / 70)) / 6)) l (nhds 0) := by
  let γ := min (9 / 7 - β) (1 / 70)
  let δ := min (1 / 20 : ℝ) γ
  let ε := δ / 6
  change Filter.Tendsto (fun j => discardedMajorant (d j) Cs Cf ε) l (nhds 0)
  have hγ : 0 < γ := by
    apply lt_min
    · linarith
    · norm_num
  have hδ : 0 < δ := by
    apply lt_min
    · norm_num
    · exact hγ
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hLreal : Filter.Tendsto (fun j => ((d j).L : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hL
  have hpow : Filter.Tendsto (fun j => ((d j).L : ℝ) ^ (-ε)) l (nhds 0) :=
    (tendsto_rpow_neg_atTop hε).comp hLreal
  have hmajor : Filter.Tendsto (fun j =>
      3 * ((4 * Cs) ^ (1 / 3 : ℝ) * (4 * Cf) ^ (1 / 3 : ℝ) *
        (4 * Cf) ^ (1 / 3 : ℝ) * ((d j).L : ℝ) ^ (ε - δ / 3))) l (nhds 0) := by
    have hpow' : Filter.Tendsto (fun j => ((d j).L : ℝ) ^ (ε - δ / 3)) l (nhds 0) := by
      convert hpow using 1
      · funext j
        congr 1
        dsimp [ε]
        ring
    have ht := hpow'.const_mul
      (3 * ((4 * Cs) ^ (1 / 3 : ℝ) * (4 * Cf) ^ (1 / 3 : ℝ) * (4 * Cf) ^ (1 / 3 : ℝ)))
    simpa only [mul_assoc, mul_zero] using ht
  apply squeeze_zero'
  · apply Filter.Eventually.of_forall
    intro j
    rw [discardedMajorant]
    have hE0 := stability_E_nonneg (d j)
    positivity
  · apply Filter.Eventually.of_forall
    intro j
    apply discardedMajorant_le_power hCs hCf hγ.le (min_le_left _ _) (min_le_right _ _)
    exact E_le_three_rpow_neg (d j) (hd j) hβ
  · exact hmajor

/-- Map a finite set of nonprincipal-subtype characters to the plain-character
 format used by the Gram module. -/
def plainCharacterSet {p : ℕ} (S : Finset {χ : DirichletCharacter ℂ p // χ ≠ 1}) :
    Finset (DirichletCharacter ℂ p) :=
  S.map ⟨Subtype.val, Subtype.val_injective⟩

lemma tripleProductSum_plainCharacterSet (d : Data) (u v w : Weight d.L)
    (S : Finset {χ : DirichletCharacter ℂ d.p // χ ≠ 1}) :
    tripleProductSum d u v w (plainCharacterSet S) =
      ∑ χ ∈ S, ‖x d u χ.1 * x d v χ.1 * x d w χ.1‖ := by
  simp [tripleProductSum, plainCharacterSet]

lemma plainCharacterSet_card {p : ℕ} (S : Finset {χ : DirichletCharacter ℂ p // χ ≠ 1}) :
    (plainCharacterSet S).card = S.card := by
  simp [plainCharacterSet]

lemma plainCharacterSet_subset_nonprincipal (d : Data)
    (S : Finset {χ : DirichletCharacter ℂ d.p // χ ≠ 1}) :
    plainCharacterSet S ⊆ nonprincipalCharacters d := by
  intro χ hχ
  simp only [plainCharacterSet, Finset.mem_map] at hχ
  obtain ⟨ψ, hψ, rfl⟩ := hχ
  exact (mem_nonprincipalCharacters d ψ.1).2 ψ.2

lemma discarded_plain_simultaneousLargeSet (d : Data) (u v w : Weight d.L) :
    discardedCharacters d (plainCharacterSet (simultaneousLargeSet d u v w)) =
      plainCharacterSet (smallUnion d u v w) := by
  classical
  ext χ
  simp [discardedCharacters, nonprincipalCharacters, plainCharacterSet,
    simultaneousLargeSet, smallUnion, smallSet]
  simp only [← not_lt]
  tauto

/-- C's simplified subcritical cardinality bound, mapped to the plain Gram
 coordinates without using `SmallSets.lean`. -/
theorem plain_simultaneousLargeSet_card_subcritical_of_largeValues
    (H : UniformLargeValuesStatement) {β : ℝ} (hβ : β < 9 / 7) :
    ∃ K α : ℝ, 0 ≤ K ∧ α = 1 / 10 + 1 / 100 ∧
      ∀ d : Data, InRange d β → ∀ u v w : Weight d.L,
        ((plainCharacterSet (simultaneousLargeSet d u v w)).card : ℝ) ≤
          K * (d.L : ℝ) ^ α := by
  obtain ⟨C, hC, HC⟩ := H (1 / 100 : ℝ) (by norm_num)
  refine ⟨4 * C, 1 / 10 + 1 / 100, by positivity, rfl, ?_⟩
  intro d hd u v w
  rw [plainCharacterSet_card]
  apply simultaneousLargeSet_card_subcritical d u v w
    (ε := 1 / 100) (δ := 9 / 7 - β) (by norm_num)
    (by positivity) (by exact_mod_cast d.hL) hC
  · dsimp [SubcriticalRange]
    rw [show 9 / 7 - (9 / 7 - β) = β by ring]
    exact hd
  · intro V hV
    exact HC d (frozenRange_of_inRange_of_beta_le d hd (by linarith)) u V hV

/-- C's small-union product estimate in the exact majorant coordinates. -/
theorem smallUnion_product_le_discardedMajorant (H : UniformTruncatedThirdMomentStatement)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Cs Cf : ℝ, 0 ≤ Cs ∧ 0 ≤ Cf ∧ ∀ d : Data, FrozenRange d →
      ∀ u v w : Weight d.L,
        (∑ χ ∈ smallUnion d u v w, ‖x d u χ.1 * x d v χ.1 * x d w χ.1‖) ≤
          discardedMajorant d Cs Cf ε := by
  obtain ⟨Cs, hCs, HS⟩ := uniformSmallThirdMoment_of_thirdMoment H ε hε
  obtain ⟨Cf, hCf, HF⟩ := uniformFullThirdMoment_of_thirdMoment H ε hε
  refine ⟨Cs, Cf, hCs, hCf, ?_⟩
  intro d hd u v w
  have hE0 := stability_E_nonneg d
  have hterm (a b c : Weight d.L) :
      (∑ χ ∈ d.smallSet a, ‖d.x a χ.1‖ ^ 3) ^ (1 / 3 : ℝ) *
        (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.x b χ.1‖ ^ 3) ^ (1 / 3 : ℝ) *
          (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, ‖d.x c χ.1‖ ^ 3) ^ (1 / 3 : ℝ) ≤
      (Cs * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ (-eta) + d.E)) ^ (1 / 3 : ℝ) *
        (Cf * (d.L : ℝ) ^ ε * (1 + d.E)) ^ (1 / 3 : ℝ) *
          (Cf * (d.L : ℝ) ^ ε * (1 + d.E)) ^ (1 / 3 : ℝ) := by
    have hA := Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ => by positivity) (HS d hd a) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hB := Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ => by positivity) (HF d hd b) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hC := Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ => by positivity) (HF d hd c) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hAr : 0 ≤ (Cs * (d.L : ℝ) ^ ε * ((d.L : ℝ) ^ (-eta) + d.E)) ^ (1 / 3 : ℝ) :=
      Real.rpow_nonneg (by positivity) _
    have hBr : 0 ≤ (Cf * (d.L : ℝ) ^ ε * (1 + d.E)) ^ (1 / 3 : ℝ) :=
      Real.rpow_nonneg (by positivity) _
    exact mul_le_mul (mul_le_mul hA hB
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _) hAr) hC
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _)
      (mul_nonneg hAr hBr)
  have hu := hterm u v w
  have hv := hterm v u w
  have hw := hterm w u v
  have hbase := smallUnion_product_le d u v w
  simp_rw [norm_mul]
  simp only [discardedMajorant]
  have hsum := add_le_add (add_le_add hu hv) hw
  have heta : eta = (1 / 20 : ℝ) := rfl
  rw [heta] at hsum
  exact hbase.trans (hsum.trans_eq (by ring))

/-- The plain discarded product sum tends to zero directly from C's integrated
 subtype API. -/
theorem tendsto_plain_discarded_tripleProductSum_of_thirdMoment {β : ℝ} (hβ : β < 9 / 7)
    (H : UniformTruncatedThirdMomentStatement)
    {ι : Type*} {l : Filter ι} (d : ι → Data) (hd : ∀ j, InRange (d j) β)
    (u v w : ∀ j, Weight (d j).L)
    (hL : Filter.Tendsto (fun j => (d j).L) l atTop) :
    Filter.Tendsto (fun j => tripleProductSum (d j) (u j) (v j) (w j)
      (discardedCharacters (d j)
        (plainCharacterSet (simultaneousLargeSet (d j) (u j) (v j) (w j))))) l (nhds 0) := by
  let γ := min (9 / 7 - β) (1 / 70)
  let δ := min (1 / 20 : ℝ) γ
  let ε := δ / 6
  have hγ : 0 < γ := by
    apply lt_min
    · linarith
    · norm_num
  have hδ : 0 < δ := by
    apply lt_min
    · norm_num
    · exact hγ
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨Cs, Cf, hCs, hCf, HC⟩ := smallUnion_product_le_discardedMajorant H hε
  have hmajor := tendsto_discardedMajorant_of_subcritical hβ hCs hCf d hd hL
  change Filter.Tendsto (fun j => discardedMajorant (d j) Cs Cf ε) l (nhds 0) at hmajor
  refine squeeze_zero' ?_ ?_ hmajor
  · apply Filter.Eventually.of_forall
    intro j
    exact Finset.sum_nonneg fun χ hχ => norm_nonneg _
  · apply Filter.Eventually.of_forall
    intro j
    rw [discarded_plain_simultaneousLargeSet, tripleProductSum_plainCharacterSet]
    exact HC (d j) (frozenRange_of_inRange_of_beta_le (d j) (hd j) (by linarith))
      (u j) (v j) (w j)

/-- Full direct-C stability deduction from CGL and independent magnitude. -/
theorem tendsto_defect_of_cgl_and_magnitude_direct {β : ℝ}
    (hβ1 : 1 < β) (hβ : β < 9 / 7) (H : CGLAllCasesStatement)
    {ι : Type*} {l : Filter ι} (d : ι → Data) (hd : ∀ j, InRange (d j) β)
    (u v w : ∀ j, Weight (d j).L)
    (hL : Filter.Tendsto (fun j => (d j).L) l atTop)
    (hnear : Filter.Tendsto
      (fun j => ‖trilinearSum (d j) (u j) (v j) (w j)‖ / (d j).Q) l (nhds 1))
    (hmagnitude : Filter.Tendsto (fun j => (d j).Q / (d j).Q0) l (nhds 1)) :
    Filter.Tendsto (fun j => defect (d j) (u j) (v j) (w j)) l (nhds 0) := by
  obtain ⟨K, α, hK, hα, hcard⟩ :=
    plain_simultaneousLargeSet_card_subcritical_of_largeValues (uniformLargeValues_of_cgl H) hβ
  subst α
  have hdisc := tendsto_plain_discarded_tripleProductSum_of_thirdMoment hβ
    (uniformTruncatedThirdMoment_of_cgl H) d hd u v w hL
  exact tendsto_defect_of_nearMaximiser_largeSet_card d u v w
    (fun j => plainCharacterSet (simultaneousLargeSet (d j) (u j) (v j) (w j)))
    hK (by linarith) (gram_margin_one_hundredth hβ)
    (fun j => hcard (d j) (hd j) (u j) (v j) (w j)) hd hdisc
    (fun j => plainCharacterSet_subset_nonprincipal _ _) hL hnear hmagnitude

/-- Arbitrary-admissible-sequence stability using only C's integrated API. -/
theorem sequenceStability_of_cgl_and_uniformMagnitude_direct {β : ℝ}
    (hβ1 : 1 < β) (hβ : β < 9 / 7)
    (H : CGLAllCasesStatement) (Hmag : UniformMagnitudeStatement β) :
    SequenceStabilityStatement β := by
  intro d hd hL u v w hnear
  exact tendsto_defect_of_cgl_and_magnitude_direct hβ1 hβ H d hd u v w hL hnear
    (tendsto_Q_div_Q0_of_uniformMagnitude Hmag d hd hL)

/-- Uniform epsilon–deficit stability using only C's integrated API. -/
theorem uniformStability_of_cgl_and_uniformMagnitude_direct {β : ℝ}
    (hβ1 : 1 < β) (hβ : β < 9 / 7)
    (H : CGLAllCasesStatement) (Hmag : UniformMagnitudeStatement β) :
    UniformStabilityStatement β :=
  uniformStability_of_sequenceStability
    (sequenceStability_of_cgl_and_uniformMagnitude_direct hβ1 hβ H Hmag)

end
end Data
end SATG
