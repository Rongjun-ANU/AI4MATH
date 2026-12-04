import ParityTunneling.PhysicalMoves
import ParityTunneling.EvenVolume
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The four-neighbor crossing bound on the same edge-coloring quotient as
the balanced-volume estimate. -/
namespace ParityTunneling.PhysicalMoves
open Tait.Nanotube Tait.Nanotube.Connectivity SixOrbits Spectral
noncomputable instance (L : Nat) (s : Sector) : DecidableRel (graph L s).Adj := Classical.decRel _
noncomputable instance (L : Nat) (s : Sector) : DecidableEq (Orbits L s) := Classical.decEq _

theorem polar_four (L : Nat) (s : Sector) (q : Orbits L s) : across (graph L s) polar q≤4 := by
  classical
  obtain ⟨choices,len,all⟩ := polar_targets q
  let outside := Finset.univ.filter (fun z => (graph L s).Adj q z ∧ polar q≠polar z)
  have covered : outside ⊆ choices.toFinset := by
    intro z hz
    have pair := (Finset.mem_filter.mp hz).2
    exact List.mem_toFinset.mpr (all z pair.1 (Ne.symm pair.2))
  have count : across (graph L s) polar q=outside.card := by
    unfold across outside
    simp only [Finset.sum_boole,Nat.cast_id]
  rw [count,← len]
  exact (Finset.card_le_card covered).trans (List.toFinset_card_le choices)

/-- The cut, crossing count, volumes and normalized Laplacian now all
refer to the same graph of physical single-cycle switches. -/
theorem even_gap_of_interior (t : Nat)
    (moves : ∀ q z, EvenVolume.Interior q z → (graph (2*(t+3)+1) .balanced).Adj q z) :
    gap (graph (2*(t+3)+1) .balanced) (EvenVolume.order t) ≤ 8/((1636/2251)*(((t+3)/3 : Nat):ℝ)) :=
  EvenVolume.gap_of_adjacency t _ moves (polar_four _ _)
end ParityTunneling.PhysicalMoves
