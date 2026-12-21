import HomologicalSnark.CatalogueBounds

/-! House of Graphs, order 22, one-based record 7. All proofs refer to
the decoded graph6 record. The catalogue position is source metadata.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.Catalogue.Record22
open Presentation NamedExamples

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
set_option Elab.async false

abbrev Word := BitVec 33
def graph6 := "U?_W@C?GG?GB_AO_g_?CP_G?P?@O??`????K???w"
def graph : Presentation 33 := ⟨[(0,10,20),(7,12,15),(3,5,24),(1,22,26),(0,2,25),
  (1,2,16),(4,13,17),(3,4,23),(6,21,27),(5,6,8),
  (9,11,18),(7,8,9),(10,11,14),(12,13,14),(15,16,19),
  (17,18,19),(20,21,28),(22,23,29),(24,25,30),(26,27,31),
  (28,29,32),(30,31,32)]⟩

theorem incidence :
    (decodeSmall graph6).1 = 22 ∧
    incidenceMatches graph 22 (decodeSmall graph6).2 = true := by decide +kernel

def factors : List Word :=
  [0xf5aabf4f,0xf5ace6f7,0xf567d75d,0x15de7d735,0xf56d3ddd,0x15ded3db5,
  0xf95ce9df,0xf95adb5f,0x16dbce9b7,0x16dbadb37,0x15dd7e9cd,0x15ddb5af5,
  0x19be7d733,0x19bed3db3,0xfa67d73b,0xfa6d3dbb,0xf6a7e6eb,0xf6ab3eeb,
  0x19bd7e9cb,0x19bdb5af3,0x1a7b7e9cb,0x1a7bb5af3,0xfa5b5afb,0x16eb7e9ab,
  0x19bdabf4e,0x19bdce6f6,0x1a7babf4e,0x1a7bce6f6,0xfa5ce6fe,0x16ebabf2e,
  0x1a777d75c,0x1a77d3ddc,0x15ed7e6ec,0x16e77d73c,0x15edb3eec,0x16e7d3dbc]

theorem factor_count : ExactFactors graph factors 36 :=
  exact_of_check [(9,11,18),(7,8,9),(17,18,19),(7,12,15),(12,13,14),
  (4,13,17),(10,11,14),(5,6,8),(3,4,23),(22,23,29),
  (28,29,32),(20,21,28),(6,21,27),(26,27,31),(30,31,32),
  (3,5,24),(15,16,19),(1,22,26),(24,25,30),(1,2,16),
  (0,10,20),(0,2,25)]
    (by decide +kernel)

theorem five : MinimumFive graph :=
  five_of_check factor_count [0xf567d75d,0xf5aabf4f,0xf6ab3eeb,0x16dbce9b7,0x19bdabf4e]
    (by decide +kernel) (by decide +kernel)

def forms : List (List (Fin 33)) := [[14,16,18,19,21,25,32],[14,16,18,19,21,27,29,31],[23,25,29,31],[21,23,29,31,32]]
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

private def steps : List (Entry 33) :=
  [(0xf56d3ddd,[(0xf5aabf4f,1545),(0xf6ab3eeb,1987),(0x16dbce9b7,866),(0x19bdabf4e,592)]),
  (0xf6a7e6eb,[(0xf567d75d,1987),(0xf5aabf4f,1378),(0xf6ab3eeb,1738),(0x19bdabf4e,1695)]),
  (0xf95adb5f,[(0xf567d75d,1987),(0xf5aabf4f,1669),(0x16dbce9b7,1751),(0x19bdabf4e,1677)]),
  (0xf95ce9df,[(0xf567d75d,1989),(0xf5aabf4f,1667),(0xf6ab3eeb,1731),(0x19bdabf4e,1676)]),
  (0xfa5b5afb,[(0xf567d75d,1544),(0xf6ab3eeb,1669),(0x16dbce9b7,1673),(0x19bdabf4e,519)]),
  (0x15ddb5af5,[(0xf567d75d,1224),(0xf6ab3eeb,1679),(0x16dbce9b7,1673),(0x19bdabf4e,2274)]),
  (0x15de7d735,[(0xf567d75d,1991),(0xf5aabf4f,1670),(0xf6ab3eeb,1734),(0x16dbce9b7,1373)]),
  (0x15ded3db5,[(0xf567d75d,1990),(0xf5aabf4f,1671),(0xf6ab3eeb,1686),(0x16dbce9b7,1751)]),
  (0x15ed7e6ec,[(0xf567d75d,841),(0xf5aabf4f,1359),(0xf6ab3eeb,1359),(0x19bdabf4e,1677)]),
  (0x15edb3eec,[(0xf567d75d,840),(0xf5aabf4f,1359),(0x16dbce9b7,1693),(0x19bdabf4e,1676)]),
  (0x16dbadb37,[(0xf567d75d,864),(0xf5aabf4f,1249),(0x16dbce9b7,1738),(0x19bdabf4e,1695)]),
  (0x16e77d73c,[(0xf5aabf4f,1224),(0xf6ab3eeb,847),(0x16dbce9b7,2018),(0x19bdabf4e,1864)]),
  (0x16e7d3dbc,[(0xf5aabf4f,1250),(0xf6ab3eeb,846),(0x16dbce9b7,2018),(0x19bdabf4e,1865)]),
  (0x16ebabf2e,[(0xf567d75d,1224),(0xf6ab3eeb,1232),(0x16dbce9b7,1347),(0x19bdabf4e,2249)]),
  (0x19bdb5af3,[(0xf567d75d,1864),(0xf5aabf4f,2274),(0xf6ab3eeb,1374),(0x16dbce9b7,1374)]),
  (0x19be7d733,[(0xf567d75d,546),(0xf6ab3eeb,2255),(0x16dbce9b7,2181),(0x19bdabf4e,1698)]),
  (0x19bed3db3,[(0xf567d75d,546),(0xf6ab3eeb,2254),(0x16dbce9b7,2181),(0x19bdabf4e,1696)]),
  (0x1a777d75c,[(0xf567d75d,327),(0xf6ab3eeb,1753),(0x16dbce9b7,1753),(0x19bdabf4e,1672)]),
  (0x1a77d3ddc,[(0xf567d75d,326),(0xf6ab3eeb,326),(0x16dbce9b7,2274),(0x19bdabf4e,1673)]),
  (0x1a7babf4e,[(0xf5aabf4f,327),(0xf6ab3eeb,1944),(0x16dbce9b7,1944),(0x19bdabf4e,1993)]),
  (0xf5ace6f7,[(0xf567d75d,1608),(0xf6ab3eeb,1731),(0x16dbce9b7,1617),(0x15de7d735,1734)]),
  (0xfa5ce6fe,[(0xf56d3ddd,1160),(0xf6ab3eeb,1283),(0x16dbce9b7,1289),(0x15de7d735,1314)]),
  (0xfa67d73b,[(0x16e77d73c,1993),(0xfa5b5afb,1378),(0xf6ab3eeb,1738),(0x16dbce9b7,1693)]),
  (0xfa6d3dbb,[(0x16e77d73c,1992),(0xf5aabf4f,1378),(0xf6ab3eeb,1376),(0x16dbce9b7,1737)]),
  (0x15dd7e9cd,[(0xf567d75d,1160),(0xf6ab3eeb,1742),(0x16dbce9b7,1737),(0x15de7d735,1314)]),
  (0x16eb7e9ab,[(0xf567d75d,1634),(0xf6ab3eeb,1616),(0x16dbce9b7,1733),(0x15ded3db5,1736)]),
  (0x19bd7e9cb,[(0xf567d75d,546),(0x19be7d733,1314),(0xf6ab3eeb,1310),(0x16dbce9b7,1310)]),
  (0x19bdce6f6,[(0xf567d75d,1506),(0x19be7d733,1762),(0xf6ab3eeb,1758),(0x16dbce9b7,1758)]),
  (0x1a7b7e9cb,[(0x19be7d733,1186),(0xf6ab3eeb,1938),(0x16dbce9b7,1938),(0x15de7d735,2208)]),
  (0x1a7bb5af3,[(0xf5aabf4f,2191),(0xf6ab3eeb,1939),(0x16dbce9b7,1939),(0x15de7d735,1864)]),
  (0x1a7bce6f6,[(0x19be7d733,1634),(0xf6ab3eeb,1945),(0x16dbce9b7,1945),(0x15de7d735,401)])]

def certificate : Data 33 where
  G := graph
  fs := factors
  code := code
  lift i := ([0x0,0xf567d75d,0xf5aabf4f,0xcd6812,
  0xf6ab3eeb,0x3cce9b6,0x30181a4,0xf66656f9,
  0x16dbce9b7,0x198db3eea,0x1981656f8,0x16d7181a5,
  0x19b17d75c,0x16e700001,0x16ebd6813,0x19bdabf4e] : List Word)[i.toNat]!
  steps := steps
  seeds := [0xf56d3ddd,0xf5ace6f7,0xf6a7e6eb,0xf95adb5f,
  0xfa5ce6fe,0xfa67d73b,0x15dd7e9cd]
  odd := 0xf5565698
  pivots := [(4,0x3006419),(5,0x3300061),(7,0x5a80),(8,0x300f40),
  (15,0x1d405),(17,0x66800),(19,0xd0c05),(22,0x30500007),
  (23,0x33900009),(26,0xc300007),(31,0xca300001),(32,0x152100001)]
  stars := [(3,4,23),(22,23,29),(26,27,31),(5,6,8),(4,13,17),
  (7,12,15),(17,18,19),(7,8,9),(30,31,32),(3,5,24),
  (15,16,19),(1,22,26),(28,29,32),(6,21,27),(12,13,14),
  (9,11,18),(24,25,30),(1,2,16),(20,21,28),(10,11,14),
  (0,2,25),(0,10,20)]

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
    ([0,1,2,3,4,5,6,7] : List Color).all (fun k => decide (cost (certificate.kernelList k) + 72 ≤ 10*9)) = true :=
  by decide +kernel

private theorem cap1 :
    ([8,9,10,11,12,13,14,15] : List Color).all (fun k => decide (cost (certificate.kernelList k) + 72 ≤ 10*9)) = true :=
  by decide +kernel

private theorem combine {xs ys : List Color} {f : Color → Bool}
    (a : xs.all f = true) (b : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append,a,b]; rfl

theorem support_minimum : Bound graph 9 72 := by
  apply weight_bound (f := 9) (minimum := 72) checked
  have parts : vectors 4 = ([0,1,2,3,4,5,6,7] : List Color) ++
    ([8,9,10,11,12,13,14,15] : List Color) := by decide +kernel
  rw [parts]
  exact (combine cap0 cap1)

def shortest : List Word :=
  [0xc8280,0x66800,0x1d405,0x31b8,0xaea80,0x7bc05,
  0x1a8700007,0xff00009,0x1a780000e]

theorem minimum_attained :
    ∃ (L : graph.CycleMap 4) (xs : List Word), L.SumFreeImage ∧ xs.Nodup ∧ xs.length = 9 ∧
      (∀ x ∈ xs, graph.IsCycle x ∧ x ≠ 0 ∧ L.read x = 0) ∧ (xs.map weight).sum = 72 := by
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

end HomologicalSnark.Catalogue.Record22
