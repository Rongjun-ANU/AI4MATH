import HomologicalSnark.OddCoverSearch

/-! An odd matching cover of the 34-vertex Hägglund snark. The windmill
construction is due to Esperet and Mazzuoccolo, Section 3.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.WindmillCover
open Presentation

/-- In each Petersen copy use outer cycle 0..4, spokes i--(5+i) and inner
step two. Remove 0 and 5. The three blocks of eight vertices retain the order
1,2,3,4,6,7,8,9. Vertices 24..32 are the triples (aᵢ,bᵢ,cᵢ), and 33 is the
hub. The x-neighbours are 1,4 and the y-neighbours are 7,8. Edges are in
lexicographic endpoint order. -/
def graph : Presentation 51 := ⟨[
  (0,1,2),(0,3,4),(3,5,6),(5,7,8),(1,9,10),(4,11,12),(6,9,13),(7,10,11),
  (14,15,16),(14,17,18),(17,19,20),(19,21,22),(15,23,24),(18,25,26),(20,23,27),(21,24,25),
  (28,29,30),(28,31,32),(31,33,34),(33,35,36),(29,37,38),(32,39,40),(34,37,41),(35,38,39),
  (16,40,42),(22,41,43),(42,43,44),(12,30,45),(13,36,46),(45,46,47),
  (2,26,48),(8,27,49),(48,49,50),(44,47,50)]⟩

/-- Five positive and two negative perfect matchings sum to the unit edge vector. -/
def terms : List (Int × BitVec 51) := [
  (1,0x446434d084a21), (1,0x4295410348b0c), (-1,0x18855490d0a21),
  (-1,0x44928cc228a21), (1,0x15128ca4280d2), (1,0x2880d24a33421), (1,0x188b0c90d0a21)]

def matchings : List (BitVec 51) := terms.map Prod.snd

private theorem perfect (x : BitVec 51) (hx : x ∈ matchings) : graph.PerfectMatching x := by
  have check : matchings.all (fun y => graph.stars.all (fun s => decide (~~~y &&& s.mask ∈ s.pairs))) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check x hx) s hs)

theorem lattice_one : graph.MatchingLatticeOne := by
  exact ⟨terms,fun t ht => perfect _ (List.mem_map_of_mem ht),by decide +kernel⟩

/-- The kernel checks all seven matchings against all 34 stars, and their
exclusive-or against all 51 edges. -/
theorem seven_matchings : OddMatchingCover graph := by
  exact ⟨matchings,perfect,by decide +kernel,(odd_edges_iff _).mpr (by decide +kernel)⟩

theorem search_succeeds : (OddCoverSearch.findCover graph).isSome = true :=
  (OddCoverSearch.findCover_iff graph).mpr seven_matchings

end HomologicalSnark.WindmillCover
