import HomologicalSnark.CatalogueBounds

/-! House of Graphs, order 26, one-based record 161. All proofs refer to
the decoded graph6 record. The catalogue position is source metadata.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.Catalogue.Record26
open Presentation NamedExamples

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
set_option Elab.async false

abbrev Word := BitVec 39
def graph6 := "Y?gW@eOGG?GB_??_g_??@??C?A?C???O???I??@W??W???XO?O??AC?_"
def graph : Presentation 39 := ⟨[(0,7,14),(11,17,34),(1,4,9),(2,5,8),(0,1,3),
  (2,3,18),(6,15,22),(4,5,6),(7,8,10),(9,10,12),
  (13,23,36),(11,12,13),(14,16,21),(15,16,35),(17,18,19),
  (19,20,37),(20,24,29),(21,26,30),(22,25,31),(23,27,32),
  (24,25,28),(26,27,28),(29,30,33),(31,32,33),(34,35,38),
  (36,37,38)]⟩

theorem incidence :
    (decodeSmall graph6).1 = 26 ∧
    incidenceMatches graph 26 (decodeSmall graph6).2 = true := by decide +kernel

def factors : List Word :=
  [0x56d9fd9cb7,0x5736fd9cb7,0x66d9f7b4b7,0x6736f7b4b7,0x66afadaee7,0x55fa3daee7,
  0x3f2f6d2ee7,0x3df96d2ee7,0x6ad9f72ee7,0x6b36f72ee7,0x56cf9ddd57,0x55f69ddd57,
  0x3eafacdd57,0x66cf97f557,0x65f697f557,0x3dfa36f557,0x3df5cd5d57,0x3f4f577557,
  0x66afabb3dd,0x55fa3bb3dd,0x5ad9fb1bdd,0x5b36fb1bdd,0x3f2f6b33dd,0x3df96b33dd,
  0x56d9fd9bb9,0x5736fd9bb9,0x66d9f7b3b9,0x6736f7b3b9,0x6aafaaef5d,0x59fa3aef5d,
  0x69f5cb6f5d,0x5b4f5b6f5d,0x65f5cdef39,0x574f5def39,0x3f2f6cef39,0x3df96cef39,
  0x6ad9f6ef39,0x6b36f6ef39,0x5ad9fadcbe,0x5b36fadcbe,0x65f5cbf4be,0x574f5bf4be,
  0x3f2f6af4be,0x3df96af4be,0x6aafaaeeee,0x59fa3aeeee,0x69f5cb6eee,0x5b4f5b6eee,
  0x56cf9ddbea,0x55f69ddbea,0x3eafacdbea,0x66cf97f3ea,0x65f697f3ea,0x3dfa36f3ea,
  0x3df5cd5bea,0x3f4f5773ea]

theorem factor_count : ExactFactors graph factors 56 :=
  exact_of_check [(31,32,33),(29,30,33),(22,25,31),(24,25,28),(26,27,28),
  (21,26,30),(23,27,32),(20,24,29),(19,20,37),(36,37,38),
  (13,23,36),(17,18,19),(11,17,34),(34,35,38),(15,16,35),
  (14,16,21),(11,12,13),(6,15,22),(9,10,12),(7,8,10),
  (4,5,6),(2,5,8),(2,3,18),(1,4,9),(0,7,14),
  (0,1,3)]
    (by decide +kernel)

theorem five : MinimumFive graph :=
  five_of_check factor_count [0x3df5cd5bea,0x3df96af4be,0x3f2f6af4be,0x59fa3aef5d,0x66d9f7b4b7]
    (by decide +kernel) (by decide +kernel)

def forms : List (List (Fin 39)) := [[28,33,35,38],[8,16,18,27,28,32,35,38],[8,16,18,25,28,30,35,38],[8,16,18,25,28,32]]
def code (x : Word) : Color := linearForms forms x

theorem image (z : Color) :
    (∃ x, graph.Factor x ∧ code x = z) ↔ z ∈ palette := by
  have h : (factors.map code).eraseDups.Perm palette := by decide +kernel
  rw [← h.mem_iff,List.mem_eraseDups,List.mem_map]
  simp only [factor_count.1]

theorem admissible : (graph.formMap forms).SumFreeImage := by
  apply forms_give_upper_bound forms (fun x hx => (factor_count.1 x).mpr hx)
  intro a ha b hb c hc
  have sf : ∀ a ∈ palette, ∀ b ∈ palette, ∀ c ∈ palette, a ^^^ b ^^^ c ≠ 0 := by decide +kernel
  have good (x) (hx : x ∈ factors) : code x ∈ palette :=
    (image _).mp ⟨x,(factor_count.1 _).mp hx,rfl⟩
  exact sf _ (good a ha) _ (good b hb) _ (good c hc)

theorem rank_four : graph.HasRank 4 :=
  ⟨by decide,⟨graph.formMap forms,admissible⟩,fun _ pos ⟨L,h⟩ => five.low_bound L h pos⟩

private def steps : List (Entry 39) :=
  [(0x55f69ddbea,[(0x3df5cd5bea,221),(0x3f2f6af4be,540),(0x59fa3aef5d,557),(0x66d9f7b4b7,2395)]),
  (0x55f69ddd57,[(0x3df5cd5bea,221),(0x3f2f6af4be,579),(0x59fa3aef5d,2349),(0x66d9f7b4b7,603)]),
  (0x56cf9ddbea,[(0x3df5cd5bea,221),(0x3df96af4be,604),(0x59fa3aef5d,621),(0x66d9f7b4b7,2394)]),
  (0x56cf9ddd57,[(0x3df5cd5bea,221),(0x3df96af4be,579),(0x59fa3aef5d,2413),(0x66d9f7b4b7,602)]),
  (0x5736fd9bb9,[(0x3df5cd5bea,877),(0x3df96af4be,579),(0x3f2f6af4be,578),(0x66d9f7b4b7,590)]),
  (0x5736fd9cb7,[(0x3df5cd5bea,861),(0x3df96af4be,603),(0x3f2f6af4be,602),(0x59fa3aef5d,843)]),
  (0x59fa3aeeee,[(0x3df5cd5bea,1741),(0x3df96af4be,605),(0x3f2f6af4be,541),(0x59fa3aef5d,624)]),
  (0x65f697f3ea,[(0x3df5cd5bea,243),(0x3f2f6af4be,1960),(0x59fa3aef5d,205),(0x66d9f7b4b7,2393)]),
  (0x65f697f557,[(0x3df5cd5bea,205),(0x3f2f6af4be,579),(0x59fa3aef5d,205),(0x66d9f7b4b7,601)]),
  (0x66cf97f3ea,[(0x3df5cd5bea,244),(0x3df96af4be,1960),(0x59fa3aef5d,206),(0x66d9f7b4b7,2392)]),
  (0x66cf97f557,[(0x3df5cd5bea,206),(0x3df96af4be,579),(0x59fa3aef5d,206),(0x66d9f7b4b7,600)]),
  (0x6736f7b3b9,[(0x3df5cd5bea,884),(0x3df96af4be,579),(0x3f2f6af4be,578),(0x66d9f7b4b7,587)]),
  (0x6736f7b4b7,[(0x3df5cd5bea,846),(0x3df96af4be,603),(0x3f2f6af4be,602),(0x59fa3aef5d,846)]),
  (0x6ad9f72ee7,[(0x3df96af4be,218),(0x3f2f6af4be,1836),(0x59fa3aef5d,2929),(0x66d9f7b4b7,1738)]),
  (0x6b36f72ee7,[(0x3df96af4be,1836),(0x3f2f6af4be,218),(0x59fa3aef5d,2928),(0x66d9f7b4b7,1739)]),
  (0x3df5cd5d57,[(0x3df96af4be,1709),(0x3f2f6af4be,1709),(0x59fa3aef5d,205),(0x5736fd9cb7,861)]),
  (0x3df96b33dd,[(0x3df5cd5bea,157),(0x56cf9ddbea,2371),(0x59fa3aef5d,2413),(0x66d9f7b4b7,2394)]),
  (0x3df96cef39,[(0x3df5cd5bea,157),(0x56cf9ddbea,1923),(0x59fa3aef5d,162),(0x66d9f7b4b7,1779)]),
  (0x3df96d2ee7,[(0x3df5cd5bea,157),(0x56cf9ddbea,1795),(0x59fa3aef5d,240),(0x66d9f7b4b7,1741)]),
  (0x3dfa36f3ea,[(0x3df96af4be,1920),(0x3f2f6af4be,1920),(0x5736fd9bb9,2957),(0x5736fd9cb7,1933)]),
  (0x3dfa36f557,[(0x3df96af4be,2968),(0x3f2f6af4be,2968),(0x5736fd9bb9,2957),(0x5736fd9cb7,1933)]),
  (0x3eafacdd57,[(0x3df96af4be,1775),(0x3f2f6af4be,1775),(0x6736f7b3b9,3014),(0x66d9f7b4b7,884)]),
  (0x3f2f6b33dd,[(0x3df5cd5bea,157),(0x55f69ddbea,2371),(0x59fa3aef5d,2349),(0x66d9f7b4b7,2395)]),
  (0x3f2f6cef39,[(0x3df5cd5bea,157),(0x55f69ddbea,1922),(0x59fa3aef5d,163),(0x66d9f7b4b7,1952)]),
  (0x3f2f6d2ee7,[(0x3df5cd5bea,157),(0x55f69ddbea,1794),(0x59fa3aef5d,133),(0x66d9f7b4b7,1796)]),
  (0x3f4f577557,[(0x3df96af4be,2841),(0x3f2f6af4be,2841),(0x5736fd9bb9,2822),(0x66d9f7b4b7,1805)]),
  (0x55fa3bb3dd,[(0x55f69ddbea,157),(0x56cf9ddbea,221),(0x59fa3aef5d,240),(0x66d9f7b4b7,1905)]),
  (0x55fa3daee7,[(0x55f69ddbea,157),(0x56cf9ddbea,221),(0x59fa3aef5d,240),(0x66d9f7b4b7,1905)]),
  (0x56d9fd9bb9,[(0x6ad9f72ee7,205),(0x3df96af4be,578),(0x3f2f6af4be,579),(0x66d9f7b4b7,589)]),
  (0x56d9fd9cb7,[(0x6ad9f72ee7,1741),(0x3df96af4be,602),(0x3f2f6af4be,603),(0x59fa3aef5d,3333)]),
  (0x574f5bf4be,[(0x3df96af4be,223),(0x3f2f6af4be,159),(0x5736fd9bb9,879),(0x66d9f7b4b7,2033)]),
  (0x574f5def39,[(0x55f69ddbea,159),(0x56cf9ddbea,223),(0x5736fd9bb9,879),(0x66d9f7b4b7,2033)]),
  (0x5ad9fadcbe,[(0x55f69ddd57,217),(0x56cf9ddd57,216),(0x59fa3aef5d,3373),(0x66d9f7b4b7,1741)]),
  (0x5ad9fb1bdd,[(0x55f69ddbea,217),(0x56cf9ddbea,216),(0x59fa3aef5d,941),(0x66d9f7b4b7,1779)]),
  (0x5b36fadcbe,[(0x55f69ddd57,216),(0x56cf9ddd57,217),(0x59fa3aef5d,3309),(0x66d9f7b4b7,1742)]),
  (0x5b36fb1bdd,[(0x55f69ddbea,216),(0x56cf9ddbea,217),(0x59fa3aef5d,877),(0x66d9f7b4b7,1780)]),
  (0x5b4f5b6eee,[(0x6ad9f72ee7,2033),(0x3df96af4be,607),(0x3f2f6af4be,543),(0x5736fd9bb9,865)]),
  (0x5b4f5b6f5d,[(0x6ad9f72ee7,3057),(0x3df96af4be,623),(0x3f2f6af4be,559),(0x66d9f7b4b7,846)]),
  (0x65f5cbf4be,[(0x3df96af4be,1923),(0x3f2f6af4be,1922),(0x5736fd9bb9,2957),(0x66d9f7b4b7,1969)]),
  (0x65f5cdef39,[(0x55f69ddbea,1922),(0x56cf9ddbea,1923),(0x5736fd9bb9,2957),(0x66d9f7b4b7,1969)]),
  (0x66afabb3dd,[(0x55f69ddbea,1794),(0x56cf9ddbea,1795),(0x5736fd9bb9,2829),(0x66d9f7b4b7,1841)]),
  (0x66afadaee7,[(0x55f69ddbea,1794),(0x56cf9ddbea,1795),(0x5736fd9bb9,2829),(0x66d9f7b4b7,1841)]),
  (0x66d9f7b3b9,[(0x6ad9f72ee7,202),(0x3df96af4be,578),(0x3f2f6af4be,579),(0x66d9f7b4b7,586)]),
  (0x69f5cb6eee,[(0x6ad9f72ee7,1969),(0x3df96af4be,606),(0x3f2f6af4be,542),(0x5736fd9bb9,846)]),
  (0x69f5cb6f5d,[(0x6ad9f72ee7,2993),(0x3df96af4be,622),(0x3f2f6af4be,558),(0x66d9f7b4b7,2097)]),
  (0x6aafaaeeee,[(0x6ad9f72ee7,1841),(0x3df96af4be,604),(0x3f2f6af4be,540),(0x5736fd9bb9,836)]),
  (0x6aafaaef5d,[(0x6ad9f72ee7,2865),(0x3df96af4be,620),(0x3f2f6af4be,556),(0x66d9f7b4b7,843)]),
  (0x6ad9f6ef39,[(0x55f69ddbea,219),(0x56cf9ddbea,218),(0x59fa3aef5d,2891),(0x66d9f7b4b7,1776)]),
  (0x6b36f6ef39,[(0x55f69ddbea,218),(0x56cf9ddbea,219),(0x59fa3aef5d,2890),(0x66d9f7b4b7,1777)]),
  (0x3eafacdbea,[(0x3df96af4be,223),(0x3f2f6af4be,223),(0x56d9fd9bb9,879),(0x66d9f7b4b7,846)]),
  (0x3f4f5773ea,[(0x3df96af4be,1793),(0x3f2f6af4be,1793),(0x56d9fd9bb9,2829),(0x66d9f7b4b7,1805)])]

def certificate : Data 39 where
  G := graph
  fs := factors
  code := code
  lift i := ([0x0,0x3df5cd5bea,0x3df96af4be,0xca7af54,
  0x3f2f6af4be,0x2daa7af54,0x2d6000000,0x3f23cd5bea,
  0x59fa3aef5d,0x640ff7b4b7,0x6403501be3,0x59f69d4009,
  0x66d5501be3,0x5b209d4009,0x5b2c3aef5d,0x66d9f7b4b7] : List Word)[i.toNat]!
  steps := steps
  seeds := [0x3df5cd5d57,0x3df96b33dd,0x3df96cef39,0x3dfa36f3ea,
  0x3eafacdbea,0x3f4f5773ea,0x55f69ddbea,0x56d9fd9bb9,
  0x56d9fd9cb7]
  odd := 0x3f23cd5a67
  pivots := [(2,0x18d),(5,0x1b3),(6,0x1c053),(9,0x683),
  (11,0x61c89),(20,0x603c4009),(23,0xca07480),(24,0x75000000),
  (25,0x16618000),(31,0x2c0618000),(32,0x34c000000),(34,0xc00074009),
  (36,0x5800017480),(37,0x68000d4009)]
  stars := [(31,32,33),(20,24,29),(24,25,28),(23,27,32),(36,37,38),
  (22,25,31),(13,23,36),(19,20,37),(11,17,34),(29,30,33),
  (26,27,28),(34,35,38),(6,15,22),(11,12,13),(17,18,19),
  (4,5,6),(21,26,30),(15,16,35),(9,10,12),(2,5,8),
  (2,3,18),(1,4,9),(14,16,21),(7,8,10),(0,1,3),
  (0,7,14)]

theorem checked : certificate.Valid where
  exactFactors := factor_count.1
  additive := by decide +kernel
  zero := by decide +kernel
  cycles := by decide +kernel
  factors := by decide +kernel
  forbidden := by decide +kernel
  propagate := by decide +kernel
  seedFactors := by decide +kernel
  oddCycle := by decide +kernel
  perm := by decide +kernel
  triangular := by decide +kernel

/-- Check small blocks separately to bound peak memory in kernel replay. -/
private theorem cap0 :
    ([0,1] : List Color).all (fun k => decide (cost (certificate.kernelList k) + 83 ≤ 10*11)) = true :=
  by decide +kernel

private theorem cap1 :
    ([2,3] : List Color).all (fun k => decide (cost (certificate.kernelList k) + 83 ≤ 10*11)) = true :=
  by decide +kernel

private theorem cap2 :
    ([4,5] : List Color).all (fun k => decide (cost (certificate.kernelList k) + 83 ≤ 10*11)) = true :=
  by decide +kernel

private theorem cap3 :
    ([6,7] : List Color).all (fun k => decide (cost (certificate.kernelList k) + 83 ≤ 10*11)) = true :=
  by decide +kernel

private theorem cap4 :
    ([8,9] : List Color).all (fun k => decide (cost (certificate.kernelList k) + 83 ≤ 10*11)) = true :=
  by decide +kernel

private theorem cap5 :
    ([10,11] : List Color).all (fun k => decide (cost (certificate.kernelList k) + 83 ≤ 10*11)) = true :=
  by decide +kernel

private theorem cap6 :
    ([12,13] : List Color).all (fun k => decide (cost (certificate.kernelList k) + 83 ≤ 10*11)) = true :=
  by decide +kernel

private theorem cap7 :
    ([14,15] : List Color).all (fun k => decide (cost (certificate.kernelList k) + 83 ≤ 10*11)) = true :=
  by decide +kernel

private theorem combine {xs ys : List Color} {f : Color → Bool}
    (a : xs.all f = true) (b : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append,a,b]; rfl

theorem support_minimum : Bound graph 11 83 := by
  apply weight_bound (f := 11) (minimum := 83) checked
  have parts : vectors 4 = ([0,1] : List Color) ++
    ([2,3] : List Color) ++
    ([4,5] : List Color) ++
    ([6,7] : List Color) ++
    ([8,9] : List Color) ++
    ([10,11] : List Color) ++
    ([12,13] : List Color) ++
    ([14,15] : List Color) := by decide +kernel
  rw [parts]
  exact (combine (combine (combine (combine (combine (combine (combine cap0 cap1) cap2) cap3) cap4) cap5) cap6) cap7)

def shortest : List Word :=
  [0x683,0x3e,0x30000a2800,0x1c1e0,0x61d04,0x1ef000000,
  0x6bd,0x580000b250,0x30000c3504,0x68000d4009,0x35a618000]

theorem minimum_attained :
    ∃ (L : graph.CycleMap 4) (xs : List Word), L.SumFreeImage ∧ xs.Nodup ∧ xs.length = 11 ∧
      (∀ x ∈ xs, graph.IsCycle x ∧ x ≠ 0 ∧ L.read x = 0) ∧ (xs.map weight).sum = 83 := by
  refine ⟨graph.formMap forms,shortest,admissible,by decide +kernel,by decide +kernel,?_,
    by decide +kernel⟩
  have test : (shortest.all fun x => x != 0 && code x == 0 && graph.stars.all
      (fun s => (0 :: s.pairs).contains (x &&& s.mask))) = true := by decide +kernel
  simp only [List.all_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,List.contains_iff_mem] at test
  intro x hx
  obtain ⟨⟨nz,nul⟩,cy⟩ := test x hx
  have hc : graph.IsCycle x := cy
  have hz : (graph.formMap forms).read x = 0 := by
    unfold CycleMap.read
    split
    · exact nul
    · rename_i hnot
      exact (hnot hc).elim
  exact ⟨hc,nz,hz⟩

end HomologicalSnark.Catalogue.Record26
