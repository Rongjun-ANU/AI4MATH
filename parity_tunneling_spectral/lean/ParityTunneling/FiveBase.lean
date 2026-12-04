import ParityTunneling.KempeCuts
import ParityTunneling.MarkedCuts
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The majority-port cut on the largest component of the five-fold tube
at k=5. Adjacency is taken in the full enumerated graph. -/
namespace ParityTunneling.FiveBase
open Tait Tait.Finite
open KempeCuts Spectral

def full := fromRotation (tube 5 5) (fun _ => true)
def large (v : Vertex full) := plusCount full.colorings[v.val]! % 4 == 1
abbrev Major := {v : Vertex full // large v = true}
def component : SimpleGraph Major := (graph full).induce {v | large v=true}
instance : DecidableRel component.Adj := fun _ _ => inferInstanceAs (Decidable ((graph full).Adj _ _))
def secondPort (v : Major) :=
  let c := full.colorings[v.val.val]!
  ((List.range 5).map (fun j => (colors c[j]!).a)).count 1 == 3

theorem covers : (colorings (tube 5 5)).toList.Nodup ∧ ∀ c,
    c∈(colorings (tube 5 5)).toList ↔ Coverage.valid (tube 5 5) c=true := by
  exact ⟨by native_decide,Coverage.sound_and_complete _ (by native_decide)⟩
theorem population : Fintype.card Major=720 ∧ Fintype.card (Vertex full)=1040 := by native_decide
theorem closed : ∀ v w : Vertex full, (graph full).Adj v w → large v=large w := by native_decide

private def ranks (t : Table) (start : Nat) := Id.run do
  let mut distance := (Array.replicate t.colorings.size (t.colorings.size+1)).set! start 0
  let mut queue := #[start]
  for i in [:t.colorings.size] do
    if i<queue.size then
      let v := queue[i]!
      for u in t.moves[v]! do
        if distance[u]!>t.colorings.size then
          distance := distance.set! u (distance[v]!+1)
          queue := queue.push u
  return distance

private def first := full.colorings.findIdx (fun c => plusCount c%4==1)
private def root : Major := ⟨⟨first,by native_decide⟩,by native_decide⟩
private def rank (v : Major) := (ranks full first)[v.val.val]!

/-- Every vertex descends along actual edges to a fixed root. -/
theorem connected : component.Connected := by
  have tree : ∀ i : Major, i=root ∨ ∃ j : Major, component.Adj i j ∧ rank j < rank i := by native_decide
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G:=component)).mpr
  refine ⟨root,fun i => ?_⟩
  let n := rank i
  have walk (m : Nat) : ∀ v : Major, rank v=m → component.Reachable root v := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro v d
      rcases tree v with rfl|⟨j,e,lt⟩
      · exact .refl _
      · exact (ih (rank j) (lt.trans_eq d) j rfl).trans e.symm.reachable
  exact walk n i rfl

private theorem side_invariant {v w} (p : (graph full).Reachable v w) : large v=large w := by
  obtain ⟨p⟩ := p
  induction p with
  | nil => rfl
  | cons e _ ih => exact (closed _ _ e).trans ih

theorem largest_class (v : Vertex full) :
    (graph full).Reachable root.val v ↔ large v=true := by
  constructor
  · intro p
    exact (side_invariant p).symm.trans root.property
  · intro h
    let incl : component →g graph full := ⟨Subtype.val,fun e => e⟩
    exact (connected.preconnected root ⟨v,h⟩).map incl

theorem other_class_bound (v : Vertex full) (small : large v=false) :
    Nat.card {w // (graph full).Reachable v w} ≤ 320 := by
  let T := {w : Vertex full // large w=false}
  let f (w : {w // (graph full).Reachable v w}) : T := ⟨w.val,(side_invariant w.property).symm.trans small⟩
  have sz : Fintype.card T=320 := by native_decide
  rw [← sz,← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective f (fun _ _ e => Subtype.ext (congrArg (fun t : T => t.val) e))

theorem cut_counts : sideSize secondPort=144 ∧ volumeNat component secondPort=928 ∧
    volumeNat component (fun v => !(secondPort v))=3712 ∧ crossingArcs component secondPort=256 ∧
    (∀ v, across component secondPort v≤4) := by native_decide

theorem largest_base_gap : gap component (show 2≤Fintype.card Major by rw [population.1]; decide) ≤ 8/29 := by
  have a := cut_counts
  have g := gap_le_count component (by rw [population.1]; decide) (by native_decide) secondPort
    928 3712 256 a.2.1 a.2.2.1 a.2.2.2.1 (by decide) (by decide)
  norm_num at g ⊢
  linarith
end ParityTunneling.FiveBase
