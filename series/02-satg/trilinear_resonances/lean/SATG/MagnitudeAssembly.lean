import SATG.CardBridge
import SATG.Subcritical
import SATG.GramPV

open scoped BigOperators
open Filter Topology

namespace SATG
namespace Data

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

lemma tendsto_one_div_sqrt_N (d : ℕ → Data)
    (hL : Tendsto (fun j => (d j).L) atTop atTop) :
    Tendsto (fun j => 1 / Real.sqrt ((d j).N : ℝ)) atTop (nhds 0) := by
  have hLreal : Tendsto (fun j => ((d j).L : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hL
  have hNreal : Tendsto (fun j => ((d j).N : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun j => by exact_mod_cast (d j).L_le_N) hLreal
  have hinv := tendsto_inv_atTop_zero.comp hNreal
  simpa [Real.sqrt_inv, one_div] using hinv.sqrt

lemma tendsto_sqrt_p_div_sqrt_N (d : ℕ → Data)
    (hL : Tendsto (fun j => (d j).L) atTop atTop) :
    Tendsto (fun j => Real.sqrt ((d j).p) / Real.sqrt ((d j).N : ℝ)) atTop (nhds 1) := by
  have hLreal : Tendsto (fun j => ((d j).L : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hL
  have hNreal : Tendsto (fun j => ((d j).N : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun j => by exact_mod_cast (d j).L_le_N) hLreal
  have hinv := tendsto_inv_atTop_zero.comp hNreal
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  have hs := h.sqrt
  convert hs using 1
  · funext j
    rw [← Real.sqrt_div (Nat.cast_nonneg (d j).p) ((d j).N : ℝ), (d j).p_div_N_eq]
    simp only [Function.comp_apply, one_div]
  · norm_num

/-- The retained triple sum is bounded by one plus the Gram error. -/
lemma tripleProductSum_large_le_one_add_gram (d : Data) (u v w : Weight d.L)
    (F : LargeSet d) :
    tripleProductSum d u v w F ≤
      1 + (F.card : ℝ) * (2 * Real.sqrt d.p * Real.log d.p / d.L) := by
  let G := (F.card : ℝ) * (2 * Real.sqrt d.p * Real.log d.p / d.L)
  have hlogp : 0 ≤ Real.log (d.p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast d.hp.one_lt.le)
  have hG : 0 ≤ G := by
    dsimp [G]
    positivity
  have hv : legEnergy d v F ≤ 1 + G := by
    have h := largeSet_energy_le_checked d F v
    rw [← legEnergy_eq_subtype] at h
    exact h
  have hw : legEnergy d w F ≤ 1 + G := by
    have h := largeSet_energy_le_checked d F w
    rw [← legEnergy_eq_subtype] at h
    exact h
  have hv0 : 0 ≤ legEnergy d v F := Finset.sum_nonneg fun χ hχ => sq_nonneg _
  have hw0 : 0 ≤ legEnergy d w F := Finset.sum_nonneg fun χ hχ => sq_nonneg _
  have hsv : Real.sqrt (legEnergy d v F) ≤ Real.sqrt (1 + G) :=
    Real.sqrt_le_sqrt hv
  have hsw : Real.sqrt (legEnergy d w F) ≤ Real.sqrt (1 + G) :=
    Real.sqrt_le_sqrt hw
  have hprod : Real.sqrt (legEnergy d v F) * Real.sqrt (legEnergy d w F) ≤ 1 + G := by
    calc
      _ ≤ Real.sqrt (1 + G) * Real.sqrt (1 + G) :=
        mul_le_mul hsv hsw (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 1 + G := by
        rw [← Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
  have hm := maximumModulus_le_one d u F
  exact (tripleProductSum_le_maximum d u v w F).trans (by
    calc
      maximumModulus d u F * Real.sqrt (legEnergy d v F) * Real.sqrt (legEnergy d w F) =
          maximumModulus d u F * (Real.sqrt (legEnergy d v F) * Real.sqrt (legEnergy d w F)) := by
        rw [mul_assoc]
      _ ≤ 1 * (1 + G) :=
        mul_le_mul hm hprod (by positivity) zero_le_one
      _ = 1 + G := by ring)

/-- Every trilinear sum has a single majorant tending to one. -/
lemma trilinear_div_Q0_le_majorant (d : Data) (u v w : Weight d.L) :
    ‖trilinearSum d u v w‖ / Q0 d ≤ 1 / Real.sqrt d.N +
      (Real.sqrt d.p / Real.sqrt d.N) *
        (tripleProductSum d u v w (discardedCharacters d (simultaneousLarge d u v w)) +
          1 + (simultaneousLarge d u v w).card *
            (2 * Real.sqrt d.p * Real.log d.p / d.L)) := by
  have hFsubset := simultaneousLarge_subset_nonprincipal d u v w
  have h := trilinear_norm_div_Q0_le_retained d u v w
    (simultaneousLarge d u v w) hFsubset
  have hs := tripleProductSum_large_le_one_add_gram d u v w (simultaneousLarge d u v w)
  have htotal : tripleProductSum d u v w (discardedCharacters d (simultaneousLarge d u v w)) +
      tripleProductSum d u v w (simultaneousLarge d u v w) ≤
        tripleProductSum d u v w (discardedCharacters d (simultaneousLarge d u v w)) +
          1 + (simultaneousLarge d u v w).card *
            (2 * Real.sqrt d.p * Real.log d.p / d.L) := by
    linarith
  exact h.trans (by
    have hfactor : 0 ≤ Real.sqrt d.p / Real.sqrt d.N := by positivity
    have hmul := mul_le_mul_of_nonneg_left htotal hfactor
    nlinarith)

/-- Sharp magnitude along arbitrary admissible sequences. -/
theorem tendsto_Q_div_Q0_of_cgl {β : ℝ} (hβ1 : 1 < β) (hβ : β < 9 / 7)
    (H : CGLAllCasesStatement) (d : ℕ → Data) (hd : ∀ j, InRange (d j) β)
    (hL : Tendsto (fun j => (d j).L) atTop atTop) :
    Tendsto (fun j => (d j).Q / (d j).Q0) atTop (nhds 1) := by
  obtain ⟨K, α, hK, hα, hcard⟩ :=
    simultaneousLarge_card_subcritical_of_largeValues (uniformLargeValues_of_cgl H) hβ
  subst α
  have hε : 0 < 9 / 7 - β := by linarith
  let u : ∀ j, Weight (d j).L := fun j => Classical.choose (Q_attained (d j))
  let v : ∀ j, Weight (d j).L := fun j => Classical.choose (Classical.choose_spec (Q_attained (d j)))
  let w : ∀ j, Weight (d j).L := fun j =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Q_attained (d j))))
  have hQ : ∀ j, (d j).Q = ‖trilinearSum (d j) (u j) (v j) (w j)‖ := by
    intro j
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Q_attained (d j))))
  let F : ∀ j, LargeSet (d j) := fun j => simultaneousLarge (d j) (u j) (v j) (w j)
  have hdisc : Tendsto (fun j => tripleProductSum (d j) (u j) (v j) (w j)
      (discardedCharacters (d j) (F j))) atTop (nhds 0) := by
    apply tendsto_discarded_subcritical (uniformTruncatedThirdMoment_of_cgl H)
      d hε (fun j => by rw [show 9 / 7 - (9 / 7 - β) = β by ring]; exact hd j)
      u v w hL
  have hgram := tendsto_gramError_of_card_le d F hK (by linarith)
    (gram_margin_one_hundredth hβ) (fun j => hcard (d j) (hd j) (u j) (v j) (w j)) hd hL
  have hprincipal := tendsto_one_div_sqrt_N d hL
  have hratio := tendsto_sqrt_p_div_sqrt_N d hL
  have hsum : Tendsto (fun j => tripleProductSum (d j) (u j) (v j) (w j)
      (discardedCharacters (d j) (F j)) + 1 +
        (F j).card * (2 * Real.sqrt ((d j).p) * Real.log ((d j).p) / (d j).L))
      atTop (nhds 1) := by
    simpa only [add_assoc, add_zero, zero_add] using
      hdisc.add ((tendsto_const_nhds (x := (1 : ℝ))).add hgram)
  have hmajor : Tendsto (fun j => 1 / Real.sqrt ((d j).N : ℝ) +
      (Real.sqrt ((d j).p) / Real.sqrt ((d j).N : ℝ)) *
        (tripleProductSum (d j) (u j) (v j) (w j) (discardedCharacters (d j) (F j)) +
          1 + (F j).card * (2 * Real.sqrt ((d j).p) * Real.log ((d j).p) / (d j).L)))
      atTop (nhds 1) := by
    simpa using hprincipal.add (hratio.mul hsum)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor
  · apply Filter.Eventually.of_forall
    intro j
    have hQ0 : 0 < Q0 (d j) := Q0_pos_assembly (d j)
    exact (le_div_iff₀ hQ0).2 (by simpa using Character.Q_lower_bound (d j))
  · apply Filter.Eventually.of_forall
    intro j
    have h := trilinear_div_Q0_le_majorant (d j) (u j) (v j) (w j)
    rw [← hQ j] at h
    exact h

/-- The sequence form implies the manuscript's uniform epsilon form. -/
theorem uniformMagnitude_of_sequenceMagnitude {β : ℝ}
    (H : ∀ seq : ℕ → Data, (∀ j, InRange (seq j) β) →
      Tendsto (fun j => (seq j).L) atTop atTop →
      Tendsto (fun j => (seq j).Q / (seq j).Q0) atTop (nhds 1)) :
    UniformMagnitudeStatement β := by
  classical
  intro ε hε
  by_contra h
  push Not at h
  have hj (j : ℕ) := h j
  choose d hdRange hdL hbad using hj
  have hLd : Tendsto (fun j => (d j).L) atTop atTop :=
    tendsto_atTop_mono hdL tendsto_id
  have hlim := H d hdRange hLd
  have hev : ∀ᶠ j in atTop, |(d j).Q / (d j).Q0 - 1| < ε :=
    Metric.tendsto_atTop.1 hlim ε hε |>.elim fun N hN => eventually_atTop.2 ⟨N, hN⟩
  have hfalse : ∀ᶠ _j : ℕ in atTop, False := by
    filter_upwards [hev] with j hj
    exact (not_lt_of_ge (hbad j).le) hj
  obtain ⟨j, hj⟩ := hfalse.exists
  exact hj

/-- Theorem 1.1, sharp magnitude, as a verified deduction from CGL. -/
theorem uniformMagnitude_of_cgl {β : ℝ} (hβ1 : 1 < β) (hβ : β < 9 / 7)
    (H : CGLAllCasesStatement) : UniformMagnitudeStatement β :=
  uniformMagnitude_of_sequenceMagnitude (tendsto_Q_div_Q0_of_cgl hβ1 hβ H)

end
end Data
end SATG
