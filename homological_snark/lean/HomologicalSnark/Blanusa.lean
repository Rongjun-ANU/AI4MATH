import HomologicalSnark.Certificates
import HomologicalSnark.Incidence

/-! Graphs and rank certificates for Theorem 5.1(a).
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark
open Presentation

def petersenEdges : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,0),(5,7),(7,9),(9,6),(6,8),(8,5),
   (0,5),(1,6),(2,7),(3,8),(4,9)]

/-- Delete edges 01 and cd in the first Petersen graph, remove vertices 0 and 1
in the second copy, then attach the four resulting terminals as in the paper's programs. -/
def blanusaEdges (c d : Nat) : List (Nat × Nat) :=
  (petersenEdges.filter fun e => e != (0,1) && e != (c,d)) ++
  ((petersenEdges.filter fun e => 2 ≤ e.1 && 2 ≤ e.2).map fun e => (e.1 + 8, e.2 + 8)) ++
  [(0,12),(1,13),(c,10),(d,14)]

def blanusaOne : Presentation 27 := ⟨[
  (3,8,23),(0,9,24),(0,1,10),(1,2,11),(2,3,12),(4,7,8),(5,6,9),
  (4,10,25),(6,7,11),(5,12,26),(13,20,25),(13,14,21),(14,22,23),
  (15,19,24),(17,18,26),(15,16,20),(18,19,21),(16,17,22)]⟩

def blanusaTwo : Presentation 27 := ⟨[
  (2,8,23),(0,9,24),(0,10,25),(1,11,26),(1,2,12),(3,7,8),(5,6,9),
  (3,4,10),(6,7,11),(4,5,12),(13,20,25),(13,14,21),(14,22,23),
  (15,19,24),(17,18,26),(15,16,20),(18,19,21),(16,17,22)]⟩

theorem blanusaOne_incidence : incidenceMatches blanusaOne 18 (blanusaEdges 7 9) = true := by decide
theorem blanusaTwo_incidence : incidenceMatches blanusaTwo 18 (blanusaEdges 2 3) = true := by decide

/- For the lower bounds, the listed cycles must have distinct images under
every map with sum-free factor image. Nine images exceed eight; seventeen
exceed sixteen. The checker finds the three factors for each difference. -/
def certificateOne : RankCertificate 27 where
  factors := [0x28ffabb, 0x28fffa5, 0x19f7d75, 0x19f7eba, 0x7bb40ff,
    0x7bb57c6, 0x64defad, 0x64dfb5b, 0x55d6d7d, 0x55d7f5a, 0x7e5a0ff,
    0x7e5b7c6, 0x376d97b, 0x376dfaa, 0x1f6bd75, 0x1f6beba, 0x67acfad,
    0x67adb5b, 0x4faaebd, 0x4fabf55]
  forms := [[10,12,25],[10,12,26],[19,21,22,24,25,26],[21,24,26]]
  images := [1,2,4,8,15]
  separated := [0x0, 0x7bb52d8, 0x31f1ab4, 0x6d1, 0x6242ab3,
    0x6242c62, 0x64deab3, 0x7bb5409, 0x55d6d7d]

def certificateTwo : RankCertificate 27 where
  factors := [0x28feabf, 0x28ffb5b, 0x19f7d6b, 0x7bb40ff, 0x7bb57d2,
    0x7bb5eac, 0x64dfb5d, 0x55d65f7, 0x55d7d6d, 0x7e5a0ff, 0x7e5b7d2,
    0x7e5beac, 0x5eefb7, 0x376c97f, 0x376cfb6, 0x1f6bd6b, 0x67adb5d,
    0x4fab7d3, 0x4fabead]
  forms := [[10,19,21,25],[10,12,19,21,24,25,26],[12,24,25],
    [19,21,22,24,25,26],[22,24]]
  images := [1,2,4,8,15,16,22,27,29]
  separated := [0x0, 0x19f65f1, 0x62423c7, 0x516631, 0x67545f6,
    0x6131223, 0x6755d6c, 0x64dfb5d, 0x7e5af48, 0x49cf89c, 0x6427412,
    0x190eabe, 0x6243b5d, 0x49ce978, 0x2d103c1, 0x189a, 0x517eab]

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem certificateOne_valid : certificateOne.Valid blanusaOne := by
  apply RankCertificate.valid_of_check
  decide +kernel

theorem certificateTwo_valid : certificateTwo.Valid blanusaTwo := by
  apply RankCertificate.valid_of_check
  decide +kernel

theorem blanusaOne_rank : blanusaOne.HasRank 4 := certificateOne.rank certificateOne_valid
theorem blanusaTwo_rank : blanusaTwo.HasRank 5 := certificateTwo.rank certificateTwo_valid

theorem blanusaTwo_no_rank_four_map (L : blanusaTwo.CycleMap 4) : ¬ L.SumFreeImage := by
  intro yes
  have impossible := blanusaTwo_rank.2.2 4 (by decide) ⟨L, yes⟩
  omega

theorem blanusaOne_factors (x : BitVec 27) : x ∈ certificateOne.factors ↔ blanusaOne.Factor x :=
  ⟨certificateOne_valid.2.2.1 x,
   fun hx => certificateOne_valid.2.1 ▸ factor_mem_enumeration certificateOne_valid.1 hx⟩

theorem blanusaTwo_factors (x : BitVec 27) : x ∈ certificateTwo.factors ↔ blanusaTwo.Factor x :=
  ⟨certificateTwo_valid.2.2.1 x,
   fun hx => certificateTwo_valid.2.1 ▸ factor_mem_enumeration certificateTwo_valid.1 hx⟩

theorem blanusa_factor_counts :
    (enumerateFactors blanusaOne.stars).length = 20 ∧
    (enumerateFactors blanusaTwo.stars).length = 19 ∧
    (enumerateFactors blanusaOne.stars).Nodup ∧ (enumerateFactors blanusaTwo.stars).Nodup := by
  rw [certificateOne_valid.2.1, certificateTwo_valid.2.1]
  decide

end HomologicalSnark
