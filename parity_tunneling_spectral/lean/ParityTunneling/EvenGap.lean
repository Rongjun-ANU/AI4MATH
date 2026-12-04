import ParityTunneling.PhysicalCut
import ParityTunneling.WidthRows
import Mathlib.Analysis.Asymptotics.Defs

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The normalized spectral gap on the balanced component of an even
six-fold tube. Each marked block is transported into a single component
of the two-color factor on the complete set of physical edges. -/
namespace ParityTunneling.EvenGap
open Tait.Nanotube Tait.Nanotube.Connectivity SixOrbits BlockSwitches PhysicalMoves Spectral
open Filter Asymptotics

theorem interior_adjacent {L q z} (h : EvenVolume.Interior (L:=L) q z) : (graph L .balanced).Adj q z := by
  obtain ⟨x,rfl,neq,y,rfl,_,_,_,pos,⟨off,n,position,depth⟩,pre,l,t,b,c,xs,len,cx,cy,_,o,vs,cert⟩ := h
  have physicalCert := InteriorSwitch.physical_certificate cert
  obtain ⟨a,cycle⟩ := WidthPatch.sound physicalCert.2
  have np : pre≠[] := by intro hz; simp [hz] at len; omega
  have layout := WidthRows.closed_layout (Or.inr rfl) pre n x y np (by omega) cx cy physicalCert.1
  have move := WidthPatch.embed (Or.inr rfl) (by omega : (2*n)%2=0) (by omega : 2*n+2≤L)
    cycle layout.reads (layout.changes cycle)
  exact ⟨Ne.symm neq,physical x,physical y,rfl,rfl,move⟩

theorem block_bound (t : Nat) : gap (graph (2*(t+3)+1) .balanced) (EvenVolume.order t) ≤
    8/((1636/2251)*(((t+3)/3 : Nat):ℝ)) :=
  even_gap_of_interior t (fun _ _ => interior_adjacent)

theorem polar_conductance (t : Nat) : conductance (graph (2*(t+3)+1) .balanced) polar ≤
    4/((1636/2251)*(((t+3)/3 : Nat):ℝ)) :=
  (EvenVolume.estimates_of_adjacency t _ (fun _ _ => interior_adjacent) (polar_four _ _)).1

theorem inverse_length (t : Nat) : gap (graph (2*(t+3)+1) .balanced) (EvenVolume.order t) ≤
    (96/(1636/2251))/((2*(t+3)+2 : Nat):ℝ) :=
  EvenVolume.inverse_length_of_adjacency t _ (fun _ _ => interior_adjacent) (polar_four _ _)

/-- The length parameter is k=2t+8, with exactly k-1 belts.
The explicit bound and the Big-O assertion use the simple-neighbor
normalized Laplacian on actual global-color orbits. -/
theorem spectral_gap_bigO :
    (fun t : Nat => gap (graph (2*(t+3)+1) .balanced) (EvenVolume.order t)) =O[atTop]
      (fun t : Nat => 1/((2*(t+3)+2 : Nat):ℝ)) := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨96/(1636/2251),Filter.Eventually.of_forall (fun t => ?_)⟩
  rw [Real.norm_of_nonneg (gap_nonneg _ _),Real.norm_of_nonneg (by positivity)]
  simpa only [mul_one_div] using inverse_length t
end ParityTunneling.EvenGap
