import ParityTunneling.SixConnectivity
import ParityTunneling.EvenGap
import ParityTunneling.OddExact
import Mathlib.Analysis.Asymptotics.Lemmas

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Normalized spectral gaps tend to zero on all three nanotube sequences.
The indices below start each tail where its quantitative estimates apply. -/
namespace ParityTunneling.GapLimits
open Filter Asymptotics
private theorem inverse {k : Nat → Nat} (large : ∀ t, t≤k t) :
    Tendsto (fun t => 1/((k t : Nat):ℝ)) atTop (nhds 0) := by
  have h : Tendsto k atTop atTop := tendsto_atTop_mono large tendsto_id
  simpa only [one_div,Pi.inv_def,Function.comp_def] using
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp h).inv_tendsto_atTop
theorem five : Tendsto (fun t : Nat => Spectral.gap (FiveGap.graph (t+10) (by omega)
    (CapEvents.fiveResidue (t+10) (Diameter.larger (t+10) (by omega))))
    (FiveGap.order (t+10) (by omega) (Diameter.larger (t+10) (by omega)))) atTop (nhds 0) :=
  TubeConnectivity.five_largest_gap_bigO.trans_tendsto (inverse (fun t => by omega))
theorem odd : Tendsto (fun t : Nat => Spectral.gap (PhysicalMoves.graph (2*(t+3)) .all)
    (OddGap.order t)) atTop (nhds 0) :=
  OddGap.spectral_gap_bigO.trans_tendsto (inverse (fun t => by omega))
theorem even : Tendsto (fun t : Nat => Spectral.gap (PhysicalMoves.graph (2*(t+3)+1) .balanced)
    (EvenVolume.order t)) atTop (nhds 0) :=
  EvenGap.spectral_gap_bigO.trans_tendsto (inverse (fun t => by omega))
end ParityTunneling.GapLimits
