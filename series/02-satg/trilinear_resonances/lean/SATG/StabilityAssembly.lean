import SATG.MagnitudeAssembly

open scoped BigOperators
open Filter Topology Asymptotics

namespace SATG
namespace Data

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- The discarded triple product tends to zero from C's uniform truncated
 third moment, throughout the open subcritical range. -/
theorem tendsto_discarded_tripleProductSum_of_thirdMoment {β : ℝ} (hβ : β < 9 / 7)
    (H : UniformTruncatedThirdMomentStatement)
    {ι : Type*} {l : Filter ι} (d : ι → Data) (hd : ∀ j, InRange (d j) β)
    (u v w : ∀ j, Weight (d j).L)
    (hL : Filter.Tendsto (fun j => (d j).L) l atTop) :
    Filter.Tendsto (fun j => tripleProductSum (d j) (u j) (v j) (w j)
      (discardedCharacters (d j) (simultaneousLarge (d j) (u j) (v j) (w j)))) l (nhds 0) := by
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
  obtain ⟨Cs, Cf, hCs, hCf, HC⟩ := discarded_tripleProductSum_le_of_thirdMoment H ε hε
  have hmajor := tendsto_discardedMajorant_of_subcritical hβ hCs hCf d hd hL
  change Filter.Tendsto (fun j => discardedMajorant (d j) Cs Cf ε) l (nhds 0) at hmajor
  apply squeeze_zero'
  · apply Filter.Eventually.of_forall
    intro j
    exact Finset.sum_nonneg fun χ hχ => norm_nonneg _
  · apply Filter.Eventually.of_forall
    intro j
    exact HC (d j) (frozenRange_of_inRange_of_beta_le (d j) (hd j) (by linarith))
      (u j) (v j) (w j)
  · exact hmajor

/-- Full sequence-level stability deduction from CGL and the independent
 sharp magnitude statement. -/
theorem tendsto_defect_of_cgl_and_magnitude {β : ℝ}
    (hβ1 : 1 < β) (hβ : β < 9 / 7)
    (H : CGLAllCasesStatement)
    {ι : Type*} {l : Filter ι} (d : ι → Data) (hd : ∀ j, InRange (d j) β)
    (u v w : ∀ j, Weight (d j).L)
    (hL : Filter.Tendsto (fun j => (d j).L) l atTop)
    (hnear : Filter.Tendsto
      (fun j => ‖trilinearSum (d j) (u j) (v j) (w j)‖ / (d j).Q) l (nhds 1))
    (hmagnitude : Filter.Tendsto (fun j => (d j).Q / (d j).Q0) l (nhds 1)) :
    Filter.Tendsto (fun j => defect (d j) (u j) (v j) (w j)) l (nhds 0) := by
  obtain ⟨K, α, hK, hα, hcard⟩ :=
    simultaneousLarge_card_subcritical_of_largeValues (uniformLargeValues_of_cgl H) hβ
  subst α
  have hdisc := tendsto_discarded_tripleProductSum_of_thirdMoment hβ
    (uniformTruncatedThirdMoment_of_cgl H) d hd u v w hL
  exact tendsto_defect_of_nearMaximiser_largeSet_card d u v w
    (fun j => simultaneousLarge (d j) (u j) (v j) (w j))
    hK (by linarith) (gram_margin_one_hundredth hβ)
    (fun j => hcard (d j) (hd j) (u j) (v j) (w j)) hd hdisc
    (fun j => simultaneousLarge_subset_nonprincipal _ _ _ _) hL hnear hmagnitude

/-- The manuscript's arbitrary-admissible-sequence stability statement from
 CGL and the separate uniform magnitude statement. -/
theorem sequenceStability_of_cgl_and_uniformMagnitude {β : ℝ}
    (hβ1 : 1 < β) (hβ : β < 9 / 7)
    (H : CGLAllCasesStatement) (Hmag : UniformMagnitudeStatement β) :
    SequenceStabilityStatement β := by
  intro d hd hL u v w hnear
  exact tendsto_defect_of_cgl_and_magnitude hβ1 hβ H d hd u v w hL hnear
    (tendsto_Q_div_Q0_of_uniformMagnitude Hmag d hd hL)

/-- The equivalent uniform epsilon–deficit stability statement. -/
theorem uniformStability_of_cgl_and_uniformMagnitude {β : ℝ}
    (hβ1 : 1 < β) (hβ : β < 9 / 7)
    (H : CGLAllCasesStatement) (Hmag : UniformMagnitudeStatement β) :
    UniformStabilityStatement β :=
  uniformStability_of_sequenceStability
    (sequenceStability_of_cgl_and_uniformMagnitude hβ1 hβ H Hmag)

end
end Data
end SATG
