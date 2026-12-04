import ParityTunneling.MixedNeighbors
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Both exact conductances and the sharp normalized-Laplacian gap bound on
the same physical graph at every odd length, including the 36-vertex tube. -/
namespace ParityTunneling.OddExact
open Tait.Nanotube Tait.Nanotube.Connectivity
open SixOrbits PhysicalMoves OddConductance OddSectorCut Spectral

private theorem induced_degree {L} (v : {q : Orbits L .all // kind q=.mono}) :
    ((graph L .all).induce {q | kind q=.mono}).degree v=neighbors (graph L .all) kind v.val .mono := by
  classical
  let G := graph L .all
  let H := G.induce {q | kind q=.mono}
  let e : H.neighborSet v ≃ {z : Orbits L .all // G.Adj v.val z ∧ kind z=.mono} :=
    ⟨fun w => ⟨w.val.val,w.property,w.val.property⟩,fun w => ⟨⟨w.val,w.property.2⟩,w.property.1⟩,fun _ => rfl,fun _ => rfl⟩
  change H.degree v=_
  rw [← H.card_neighborSet_eq_degree,Fintype.card_congr e,Fintype.card_subtype]
  simp [neighbors,G,Finset.sum_boole]
private theorem base_order : Fintype.card (Orbits 2 .all)=152 := by
  have raw : TubeCounts.closed 6 2 Sector.all.accepts=912 := by native_decide
  rw [quotient_count,Nat.card_eq_fintype_card] at raw
  omega
private theorem base_volume : 152≤volumeNat (graph 2 .all) (atKind kind .balanced) := by
  classical
  let G := graph 2 .all
  let M : Set (Orbits 2 .all) := {q | kind q=.mono}
  let H := G.induce M
  have mCard : Fintype.card M=8 := by
    have bound := Nat.card_congr (sectorEquiv 2 .mono).symm
    change Nat.card M=Nat.card (Orbits 2 .monochromatic) at bound
    rw [(nonbalanced_quotient_sizes 2).1,Nat.card_eq_fintype_card] at bound
    exact bound
  haveI : Nonempty M := Fintype.card_pos_iff.mp (by omega)
  have four (v : M) : H.degree v=4 := (induced_degree v).trans (MonoNeighbors.horizontal 2 (by decide) v.val v.property)
  have eM := H.sum_degrees_eq_twice_card_edges
  simp_rw [four] at eM
  rw [Finset.sum_const,Finset.card_univ,mCard,smul_eq_mul] at eM
  have nonforest : ¬G.IsAcyclic := by
    intro tree
    have bound := (tree.induce M).ncard_edgeSet_add_one_le_card
    change H.edgeSet.ncard+1≤Nat.card M at bound
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← H.edgeFinset_card,Nat.card_eq_fintype_card,mCard] at bound
    omega
  have conn : G.Connected := SixConnectivity.odd_connected 2 (by decide) (by decide)
  have edges : Nat.card (Orbits 2 .all)≤Nat.card G.edgeSet := by
    have le := conn.card_vert_le_card_edgeSet_add_one
    by_contra! small
    have tree := (SimpleGraph.isTree_iff_connected_and_card (G:=G)).mpr ⟨conn,by omega⟩
    exact nonforest tree.isAcyclic
  have total := G.sum_degrees_eq_twice_card_edges
  rw [Nat.card_eq_fintype_card,base_order,Nat.card_eq_fintype_card,← G.edgeFinset_card] at edges
  have pop (s : Kind) := size 2 s
  have mono : sideSize (atKind (kind (L:=2)) .mono)=2^3 := (pop .mono).trans (nonbalanced_quotient_sizes 2).1
  have mixed : sideSize (atKind (kind (L:=2)) .mixed)=3*2^3 := (pop .mixed).trans (nonbalanced_quotient_sizes 2).2
  have nbVol : volumeNat G (nb kind)=152 :=
    (counts_of_profiles G kind 3 mono mixed (MonoNeighbors.horizontal 2 (by decide)) (mono_balanced 2)
      (MixedNeighbors.profile 1)).2.2.1
  have parts : volumeNat G (nb kind)+volumeNat G (atKind kind .balanced)=∑ v, G.degree v := by
    simp only [volumeNat,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _
    cases e : kind v <;> simp [nb,atKind,e]
  change 152≤volumeNat G (atKind kind .balanced)
  omega

/-- Theorem 4.3 on the full physical simple-neighbor Kempe graph. -/
theorem sharp (k : Nat) (le : 3≤k) (odd : k%2=1) :
    ∃ h : 2≤Fintype.card (Orbits (k-1) .all),
      conductance (graph (k-1) .all) (atKind kind .mono)=3/((k:ℝ)+4) ∧
      conductance (graph (k-1) .all) (nb kind)=3/((k:ℝ)+16) ∧
      gap (graph (k-1) .all) h≤6/((k:ℝ)+16) := by
  by_cases small : k=3
  · subst k
    have order : 2≤Fintype.card (Orbits 2 .all) := by rw [base_order]; decide
    exact ⟨order,exact_of_profiles (graph 2 .all) kind 3 order
      ((size 2 .mono).trans (nonbalanced_quotient_sizes 2).1)
      ((size 2 .mixed).trans (nonbalanced_quotient_sizes 2).2)
      (MonoNeighbors.horizontal 2 (by decide)) (mono_balanced 2) (MixedNeighbors.profile 1) base_volume⟩
  · obtain ⟨t,eq⟩ : ∃ t : Nat, k=5+2*t := ⟨(k-5)/2,by omega⟩
    subst k
    rw [show 5+2*t-1=4+2*t by omega]
    exact MixedNeighbors.exact_odd t
end ParityTunneling.OddExact
