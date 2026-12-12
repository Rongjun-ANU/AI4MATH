import HomologicalSnark.PetersenBrick
import HomologicalSnark.FactorHyperplane
import HomologicalSnark.Flower

/-! Factor counts, odd zero-sums and the explicit rank-four map in Table 1.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.NamedExamples
open Presentation

variable {m : Nat} {G : Presentation m} {fs : List (BitVec m)} {n : Nat}

/-- The table lists every factor exactly once. The order of the visited
vertices can be chosen to keep the search small. -/
def ExactFactors (G : Presentation m) (fs : List (BitVec m)) (n : Nat) :=
  (∀ x, x ∈ fs ↔ G.Factor x) ∧ fs.Nodup ∧ fs.length = n

def checkFactors (G : Presentation m) (ss : List (Star m)) (fs : List (BitVec m))
    (n : Nat) : Bool :=
  decide (ss.Perm G.stars) && support ss == BitVec.allOnes m &&
  enumerateFactors ss == fs && (fs.all fun x => G.stars.all fun s =>
    s.pairs.contains (x &&& s.mask)) && decide fs.Nodup && fs.length == n

theorem exact_of_check (ss : List (Star m))
    (h : checkFactors G ss fs n = true) : ExactFactors G fs n := by
  simp only [checkFactors,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨perm,covered⟩,eq⟩,sound⟩,nd⟩,len⟩ := h
  refine ⟨fun x => ⟨sound x,fun hx => ?_⟩,nd,len⟩
  rw [← eq]
  exact factor_mem_enumeration (G := ⟨ss⟩) covered
    (fun s hs => hx s (perm.mem_iff.mp hs))

def OddSumLength (G : Presentation m) (k : Nat) : Prop :=
  ∃ xs : List (BitVec m), (∀ x ∈ xs, G.Factor x) ∧
    xs.length = k ∧ k % 2 = 1 ∧ cycleListSum xs = 0

def MinimumFive (G : Presentation m) : Prop :=
  OddSumLength G 5 ∧ ∀ k, OddSumLength G k → 5 ≤ k

def avoidsZero (G : Presentation m) (fs : List (BitVec m)) : Bool :=
  support G.stars == BitVec.allOnes m &&
  (G.stars.all fun s => s.pairs.all fun a => s.pairs.all fun b =>
    !(s.pairs.contains (a ^^^ b)) || (a ||| b) == s.mask) &&
  (fs.all fun a => fs.all fun b => (a ||| b) != BitVec.allOnes m)

private theorem union_all (x : BitVec m) (ss : List (Star m))
    (full : ∀ s ∈ ss, x &&& s.mask = s.mask) : x &&& support ss = support ss := by
  induction ss with
  | nil => simp [support]
  | cons s ss ih =>
    rw [support,BitVec.and_or_distrib_left,full s (by simp),ih (fun t ht => full t (by simp [ht]))]

theorem avoidsZero_sound (h : ExactFactors G fs n) (test : avoidsZero G fs = true) :
    ¬ G.Forbidden 0 := by
  rintro ⟨a,b,c,ha,hb,hc,eq⟩
  have e : a ^^^ b = c := BitVec.xor_eq_zero_iff.mp eq
  subst c
  simp only [avoidsZero,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,bne_iff_ne] at test
  obtain ⟨⟨support_eq,pairs⟩,miss⟩ := test
  apply miss a ((h.1 _).mpr ha) b ((h.1 _).mpr hb)
  have full (s : Star m) (hs : s ∈ G.stars) : (a ||| b) &&& s.mask = s.mask := by
    have hc' := hc s hs
    have xor : (a ^^^ b) &&& s.mask = (a &&& s.mask) ^^^ (b &&& s.mask) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_xor,BitVec.getLsbD_and]
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases s.mask.getLsbD i <;> rfl
    rw [xor] at hc'
    rw [BitVec.and_comm,BitVec.and_or_distrib_left,BitVec.and_comm _ a,BitVec.and_comm _ b]
    exact (pairs s hs _ (ha _ hs) _ (hb _ hs)).resolve_left
      (fun ne => ne (List.contains_iff_mem.mpr hc'))
  simpa only [support_eq,BitVec.and_allOnes] using union_all (a ||| b) G.stars full

theorem five_of_check (h : ExactFactors G fs n) (xs : List (BitVec m))
    (five : xs.length = 5 ∧ xs.all (fun x => fs.contains x) = true ∧ cycleListSum xs = 0)
    (test : avoidsZero G fs = true) : MinimumFive G := by
  simp only [List.all_eq_true,List.contains_iff_mem] at five
  have no := avoidsZero_sound h test
  refine ⟨⟨xs,fun x hx => (h.1 _).mp (five.2.1 x hx),five.1,rfl,five.2.2⟩,?_⟩
  rintro k ⟨ys,hf,len,odd,zero⟩
  apply Nat.le_of_not_gt
  intro lt
  apply no
  have short : ys.length = 1 ∨ ys.length = 3 := by omega
  rcases short with h1 | h3
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp h1
    have ha := hf a (by simp)
    exact ⟨a,a,a,ha,ha,ha,by simpa [cycleListSum] using zero⟩
  · obtain ⟨a,b,c,rfl⟩ : ∃ a b c, ys = [a,b,c] := by
      cases ys with
      | nil => contradiction
      | cons a ys =>
        cases ys with
        | nil => simp at h3
        | cons b ys =>
          have len : ys.length = 1 := by simpa using h3
          obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp len
          exact ⟨a,b,c,rfl⟩
    exact ⟨a,b,c,hf _ (by simp),hf _ (by simp),hf _ (by simp),
      by simpa [cycleListSum,BitVec.xor_assoc] using zero⟩

theorem MinimumFive.not_rank_one (h : MinimumFive G) : ¬ G.HasRank 1 := by
  obtain ⟨xs,fac,len,odd,zero⟩ := h.1
  exact fun rank => (rank_one_iff_no_odd_matching_cover G).mp rank
    ((odd_sum_iff_odd_matching_cover G).mp ⟨xs,fac,len.symm ▸ odd,zero⟩)

theorem MinimumFive.low_bound (h : MinimumFive G) (L : G.CycleMap r) (sf : L.SumFreeImage)
    (pos : 0 < r) : 4 ≤ r := by
  obtain ⟨xs,fac,len,odd,zero⟩ := h.1
  apply Nat.le_of_not_gt
  intro lt
  exact odd_zero_sum_no_low_rank xs fac (len.symm ▸ odd) zero pos (by omega) L sf

theorem no_odd_of_rank_one (h : G.HasRank 1) (k : Nat) : ¬ OddSumLength G k := by
  rintro ⟨xs,fac,len,odd,zero⟩
  exact (rank_one_iff_no_odd_matching_cover G).mp h
    ((odd_sum_iff_odd_matching_cover G).mp ⟨xs,fac,len.symm ▸ odd,zero⟩)

def doubleEdges : List (Nat × Nat) :=
  petersenEdges.tail ++ (petersenEdges.tail.map fun e => (e.1+10,e.2+10)) ++ [(0,10),(1,11)]

def hog6 := "S?hW@eOGG??B_?O@g???C?a???wC@??Oc"

/-- Graph6 for orders at most 62, in its native edge order. -/
def decodeSmall (s : String) : Nat × List (Nat × Nat) :=
  let order := (s.toList.headD '?').toNat - 63
  let bits := s.toList.tail.flatMap fun c =>
    [5,4,3,2,1,0].map fun i => (c.toNat - 63).testBit i
  let pairs := (List.range order).flatMap fun j => (List.range j).map fun i => (i,j)
  (order,((pairs.zip bits).filter Prod.snd).map Prod.fst)

def loupekineEdges (twist : Bool) : List (Nat × Nat) :=
  let copies := (List.range 3).flatMap fun i =>
    (petersenEdges.filter fun e => 3 ≤ e.1 && 3 ≤ e.2).map fun e =>
      (7*i + (e.1-3),7*i + (e.2-3))
  let center := (List.range 3).map fun i => (21,7*i+3)
  let links := (List.range 3).flatMap fun i =>
    let j := 7*((i+1)%3)
    if twist && i == 0 then [(7*i,j+2),(7*i+4,j+1)] else [(7*i,j+1),(7*i+4,j+2)]
  copies ++ center ++ links

def goldbergEdges : List (Nat × Nat) :=
  (List.range 3).flatMap fun i =>
    [(0,1),(2,3),(2,4),(3,5),(4,1),(4,7),(1,5),(5,6),(6,7),(7,14),(3,10),(0,8)].map
      fun e => (8*i+e.1,(8*i+e.2)%24)

set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option Elab.async false

def petersenFactors : List (BitVec 15) :=
  [0x3ff,0x3eda,0x5f4d,0x6d76,0x75ab,0x7ab5]

theorem petersen_exact : ExactFactors petersen petersenFactors 6 :=
  exact_of_check petersen.stars (by decide +kernel)

def doublePetersen : Presentation 30 := ⟨[(3,9,28),(0,10,29),(0,1,11),(1,2,12),(2,3,13),(4,8,9),
  (6,7,10),(4,5,11),(7,8,12),(5,6,13),(17,23,28),(14,24,29),
  (14,15,25),(15,16,26),(16,17,27),(18,22,23),(20,21,24),(18,19,25),
  (21,22,26),(19,20,27)]⟩

theorem doublePetersen_incidence :
    incidenceMatches doublePetersen 20 doubleEdges = true := by decide +kernel

def doublePetersenFactors : List (BitVec 30) :=
  [0x307fc1ff,0x307fefa6,0x307ffad5,0x307ffd5a,0x7db5f6d,0x7db76bb,
  0x3be981ff,0x3be9afa6,0x3be9bad5,0x3be9bd5a,0xdaedf6d,0xdaef6bb,
  0x3eb541ff,0x3eb56fa6,0x3eb57ad5,0x3eb57d5a,0x3f5681ff,0x3f56afa6,
  0x3f56bad5,0x3f56bd5a]

theorem doublePetersen_exact : ExactFactors doublePetersen doublePetersenFactors 20 :=
  exact_of_check doublePetersen.stars (by decide +kernel)

theorem blanusaOne_exact : ExactFactors blanusaOne certificateOne.factors 20 :=
  ⟨blanusaOne_factors,by decide +kernel,by decide +kernel⟩

theorem blanusaOne_minimum : MinimumFive blanusaOne :=
  five_of_check blanusaOne_exact
    [0x7bb57c6,0x64defad,0x1f6bd75,0x28ffabb,0x28fffa5]
    (by decide +kernel) (by decide +kernel)

theorem blanusaTwo_exact : ExactFactors blanusaTwo certificateTwo.factors 19 :=
  ⟨blanusaTwo_factors,by decide +kernel,by decide +kernel⟩

theorem blanusaTwo_minimum : MinimumFive blanusaTwo :=
  five_of_check blanusaTwo_exact
    [0x7bb5eac,0x7e5a0ff,0x5eefb7,0x28feabf,0x28ffb5b]
    (by decide +kernel) (by decide +kernel)

def hog20 : Presentation 30 := ⟨[(0,8,14),(2,15,18),(1,5,10),(3,6,9),(0,1,4),(2,3,4),
  (7,20,25),(5,6,7),(8,9,11),(10,11,12),(13,21,27),(12,13,16),
  (14,17,19),(15,16,17),(18,22,26),(19,23,28),(20,21,24),(22,23,24),
  (25,26,29),(27,28,29)]⟩

theorem hog20_incidence :
    (decodeSmall hog6).1 = 20 ∧
    incidenceMatches hog20 20 (decodeSmall hog6).2 = true := by decide +kernel

def hog20Factors : List (BitVec 30) :=
  [0x1f59ee75,0x1f5ab775,0x1f5ab96f,0x1f69d7d6,0x1f69daaf,0x1f96f97a,
  0x1f976e75,0x1fa757d6,0x1fa75aaf,0x2afdd97a,0x2aff1775,0x2aff196f,
  0x2cf9d7d6,0x2cf9daaf,0x2d9dedda,0x2d9deeb9,0x2d9eb7b9,0x2d9f2dcf,
  0x32f6f97a,0x32f76e75,0x336dedda,0x336deeb9,0x336eb7b9,0x336f2dcf,
  0x34f2f7d6,0x34f2faaf]

theorem hog20_exact : ExactFactors hog20 hog20Factors 26 :=
  exact_of_check hog20.stars (by decide +kernel)

theorem hog20_minimum : MinimumFive hog20 :=
  five_of_check hog20_exact
    [0x1f59ee75,0x1f5ab775,0x1f69daaf,0x2d9dedda,0x32f76e75]
    (by decide +kernel) (by decide +kernel)

/-- The four masks of the manuscript in most-significant-bit-first order.
Their least-significant-first order in graph6 coordinates is checked below. -/
def hogForms : List (List (Fin 30)) :=
  [[9,16,17,23,24,28],[21,23,26,28],[9,16,29],[17,21,28]]

theorem hog_masks : hogForms.reverse.map (fun row =>
    (row.map Star.bit).foldr (· ||| ·) 0) = [0x10220000,0x20010200,0x14a00000,0x11830200] :=
  by decide +kernel

def code (x : BitVec 30) : BitVec 4 := linearForms hogForms x

theorem hog_image (z : BitVec 4) :
    (∃ x, hog20.Factor x ∧ code x = z) ↔ z ∈ [1,2,4,8,15] := by
  have h : (hog20Factors.map code).eraseDups.Perm [1,2,4,8,15] := by decide +kernel
  rw [← h.mem_iff,List.mem_eraseDups,List.mem_map]
  simp only [hog20_exact.1]

theorem hog20_rank : hog20.HasRank 4 := by
  refine ⟨by decide,⟨hog20.formMap hogForms,?_⟩,?_⟩
  · apply forms_give_upper_bound hogForms (fun x hx => (hog20_exact.1 x).mpr hx)
    intro a ha b hb c hc
    have sf : ∀ a ∈ ([1,2,4,8,15] : List (BitVec 4)), ∀ b ∈ ([1,2,4,8,15] : List (BitVec 4)),
        ∀ c ∈ ([1,2,4,8,15] : List (BitVec 4)), a ^^^ b ^^^ c ≠ 0 := by decide +kernel
    have good (x : BitVec 30) (hx : x ∈ hog20Factors) : code x ∈ [1,2,4,8,15] :=
      (hog_image _).mp ⟨x,(hog20_exact.1 _).mp hx,rfl⟩
    exact sf _ (good a ha) _ (good b hb) _ (good c hc)
  · rintro k pos ⟨L,h⟩
    exact hog20_minimum.low_bound L h pos

end HomologicalSnark.NamedExamples
