import SATG.Compactness

/-!
# Manuscript-level asymptotic statements

The definitions in this file are propositions to be proved, not hypotheses or
proof certificates.  In particular, the external CGL interface is not hidden in
any of them.
-/

open scoped BigOperators
open Filter Topology

namespace SATG
namespace Data

noncomputable section
set_option autoImplicit false

variable (d : Data)

lemma two_lt_p : 2 < d.p := by
  have hL := d.hL
  have h2L := d.h2L
  omega

instance factTwoLtP : Fact (2 < d.p) := ⟨two_lt_p d⟩

lemma exists_nonprincipal_character : ∃ χ : DirichletCharacter ℂ d.p, χ ≠ 1 := by
  obtain ⟨χ, hχ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity
    ℂ (n := d.p) (a := (-1 : ZMod d.p)) ZMod.neg_one_ne_one
  refine ⟨χ, ?_⟩
  intro h
  rw [h] at hχ
  exact hχ (MulChar.one_apply isUnit_one.neg)

lemma phaseDistance_nonneg (a : Weight d.L) (χ : DirichletCharacter ℂ d.p) (ζ : Circle) :
    0 ≤ phaseDistance d a χ ζ := by
  unfold phaseDistance
  positivity

lemma phaseMin_nonneg (a : Weight d.L) (χ : DirichletCharacter ℂ d.p) :
    0 ≤ phaseMin d a χ := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨ζ, rfl⟩
  exact phaseDistance_nonneg d a χ ζ

lemma defect_nonneg (u v w : Weight d.L) : 0 ≤ defect d u v w := by
  obtain ⟨χ, hχ⟩ := exists_nonprincipal_character d
  letI : Nonempty {χ : DirichletCharacter ℂ d.p // χ ≠ 1} := ⟨⟨χ, hχ⟩⟩
  unfold defect
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨χ, rfl⟩
  exact (phaseMin_nonneg d u χ.1).trans (le_max_left _ _)

end

/-- `p ≤ L^β` with a real exponent. -/
def InRange (d : Data) (β : ℝ) : Prop := (d.p : ℝ) ≤ (d.L : ℝ) ^ β

/-- Uniform sharp `Q/Q₀` asymptotic, with `β` fixed outside this proposition. -/
def UniformMagnitudeStatement (β : ℝ) : Prop :=
  ∀ ε > 0, ∃ L₀ : ℕ, ∀ d : Data, InRange d β → L₀ ≤ d.L →
    |d.Q / d.Q0 - 1| ≤ ε

/-- The equivalent asymptotic using `M` and `√p`. -/
def UniformMStatement (β : ℝ) : Prop :=
  ∀ ε > 0, ∃ L₀ : ℕ, ∀ d : Data, InRange d β → L₀ ≤ d.L →
    |d.M / ((d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.p) - 1| ≤ ε

/-- Uniform epsilon–deficit formulation of common-character stability. -/
def UniformStabilityStatement (β : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ L₀ : ℕ, ∀ d : Data, InRange d β → L₀ ≤ d.L →
    ∀ u v w : Weight d.L, 1 - δ < ‖d.trilinearSum u v w‖ / d.Q →
      d.defect u v w < ε

/-- The manuscript's arbitrary-admissible-sequence formulation of stability. -/
def SequenceStabilityStatement (β : ℝ) : Prop :=
  ∀ seq : ℕ → Data, (∀ j, InRange (seq j) β) →
    Tendsto (fun j => (seq j).L) atTop atTop →
    ∀ (u : ∀ j, Weight (seq j).L) (v : ∀ j, Weight (seq j).L)
      (w : ∀ j, Weight (seq j).L),
    Tendsto (fun j => ‖(seq j).trilinearSum (u j) (v j) (w j)‖ / (seq j).Q)
      atTop (𝓝 1) →
    Tendsto (fun j => (seq j).defect (u j) (v j) (w j)) atTop (𝓝 0)

/-- The uniform formulation implies the paper's sequence formulation with no
change to the actual-maximum denominator. -/
theorem uniformStability_implies_sequenceStability {β : ℝ}
    (H : UniformStabilityStatement β) : SequenceStabilityStatement β := by
  intro seq hseq hL u v w hr
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, L₀, Hδ⟩ := H ε hε
  have hδlt : (1 : ℝ) - δ < 1 := by linarith
  have hevL : ∀ᶠ j in atTop, L₀ ≤ (seq j).L :=
    hL.eventually (eventually_ge_atTop L₀)
  have hevr : ∀ᶠ j in atTop,
      1 - δ < ‖(seq j).trilinearSum (u j) (v j) (w j)‖ / (seq j).Q :=
    (tendsto_order.1 hr).1 _ hδlt
  have hev : ∀ᶠ j in atTop,
      dist ((seq j).defect (u j) (v j) (w j)) 0 < ε := by
    filter_upwards [hevL, hevr] with j hjL hjr
    have hdef := Hδ (seq j) (hseq j) hjL (u j) (v j) (w j) hjr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ((seq j).defect_nonneg (u j) (v j) (w j))]
    exact hdef
  exact eventually_atTop.1 hev

end Data
end SATG
