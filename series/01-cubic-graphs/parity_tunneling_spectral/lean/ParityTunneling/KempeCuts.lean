import ParityTunneling.Spectral
import ParityTunneling.SixFold
import Mathlib.Tactic.NormNum

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Normalized-Laplacian inequalities on actual simple-neighbor Kempe graphs.
The vertex list consists of proper colorings normalized at the reference
vertex. A row lists normalized single-cycle switches. -/
namespace ParityTunneling.KempeCuts
open Tait Tait.Finite
open ParityTunneling.Spectral

structure Table where
  colorings : Array Coloring
  moves : Array (List Nat)

def fromRotation (g : Rotation) (domain : Coloring → Bool) : Table :=
  let xs := (Tait.Finite.colorings g).filter domain
  ⟨xs,Tait.Finite.kempeAdj g xs⟩

abbrev Vertex (t : Table) := Fin t.colorings.size

def graph (t : Table) : SimpleGraph (Vertex t) :=
  SimpleGraph.fromRel (fun i j => j.val ∈ t.moves[i.val]!)

instance (t : Table) : DecidableRel (graph t).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (j.val ∈ t.moves[i.val]! ∨ i.val ∈ t.moves[j.val]!)))

def side (t : Table) (event : Coloring → Bool) (i : Vertex t) : Bool := event t.colorings[i.val]!

def oddBase := fromRotation (tube 6 3) (fun _ => true)
def evenBase := fromRotation (tube 6 4) SixFold.balanced

theorem odd_order : Fintype.card (Vertex oddBase) = 152 := by
  rw [Fintype.card_fin]
  native_decide

theorem even_order : Fintype.card (Vertex evenBase) = 992 := by
  rw [Fintype.card_fin]
  native_decide

private def oddSide := side oddBase (fun x => !SixFold.balanced x)
private def evenSide := side evenBase SixFold.polar

private theorem odd_counts :
    (∀ i, 0<(graph oddBase).degree i) ∧ volumeNat (graph oddBase) oddSide = 152 ∧
    volumeNat (graph oddBase) (fun i => !(oddSide i)) = 624 ∧
    crossingArcs (graph oddBase) oddSide = 48 := by native_decide

private theorem even_counts :
    (∀ i, 0<(graph evenBase).degree i) ∧ volumeNat (graph evenBase) evenSide = 6184 ∧
    volumeNat (graph evenBase) (fun i => !(evenSide i)) = 1808 ∧
    crossingArcs (graph evenBase) evenSide = 928 := by native_decide

/-- The exact nonbalanced cut at k = 3 bounds the second eigenvalue
of the full 152-vertex simple graph. -/
theorem odd_base_gap : gap (graph oddBase) (by rw [odd_order]; decide) ≤ 6/19 := by
  obtain ⟨degrees,a,b,c⟩ := odd_counts
  have h := gap_le_count (graph oddBase) (by rw [odd_order]; decide) degrees oddSide
    152 624 48 a b c (by decide) (by decide)
  norm_num at h ⊢
  exact h

/-- The polar cut at k = 4 bounds the second eigenvalue on the
992-vertex balanced component. -/
theorem even_base_gap : gap (graph evenBase) (by rw [even_order]; decide) ≤ 58/113 := by
  obtain ⟨degrees,a,b,c⟩ := even_counts
  have h := gap_le_count (graph evenBase) (by rw [even_order]; decide) degrees evenSide
    6184 1808 928 a b c (by decide) (by decide)
  norm_num at h ⊢
  exact h

end ParityTunneling.KempeCuts
