import SnarkRank.Chain
import HomologicalSnark.Certificates
/-! Complete star assignments for the two poles.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Bl
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
/-- An ordered copy in an arbitrary cubic star presentation is specified by
the ambient edge number in each slot. Every local star must be an ambient
star. The argument needs no other hypotheses on the exterior. -/
abbrev Star (m : Nat) := Fin m × Fin m × Fin m
def meets (b : Bool) (x : BitVec m) (s : Star m) : Bool :=
  star b (x.getLsbD s.1.val) (x.getLsbD s.2.1.val) (x.getLsbD s.2.2.val)
def ambient {m : Nat} (ss : List (Star m)) : Model (BitVec m) :=
  ⟨(· ^^^ ·), fun x => ∀ a ∈ ss, meets false x a = true, fun x => ∀ a ∈ ss, meets true x a = true⟩

def localStars (s : Bool) : List (Star 29) :=
  [(1,10,25),(2,4,26),(2,6,if s then 23 else 5),(7,9,if s then 24 else 5),
   (7,10,12),(0,1,8),(3,4,11),(0,6,if s then 5 else 23),(3,8,9),
   (11,12,if s then 5 else 24),(15,17,23),(15,18,20),(18,22,27),(13,19,28),
   (14,21,24),(13,16,17),(14,19,20),(16,21,22)]

def relabel {m} (e : Fin 29 → Fin m) (a : Star 29) : Star m :=
  (e a.1,e a.2.1,e a.2.2)

def restrictTo {m} (e : Fin 29 → Fin m) (x : BitVec m) : Pole :=
  (BitVec.ofBoolListLE (List.ofFn fun i => x.getLsbD (e i).val)).cast (by simp)

theorem restrictBit {m} (e : Fin 29 → Fin m) (x : BitVec m) (i : Fin 29) :
    (restrictTo e x).getLsbD i.val = x.getLsbD (e i).val := by
  simp only [restrictTo,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]

theorem restrictAdd {m} (e : Fin 29 → Fin m) (x y : BitVec m) :
    restrictTo e (x ^^^ y) = restrictTo e x ^^^ restrictTo e y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor,restrictBit e _ ⟨i,hi⟩,restrictBit e x ⟨i,hi⟩,
    restrictBit e y ⟨i,hi⟩,BitVec.getLsbD_xor]

set_option maxHeartbeats 3000000 in
theorem stars_ok (s b) (x : Pole) :
    (∀ a ∈ localStars s, meets b x a = true) ↔ valid s b x = true := by
  cases s <;>
    simp [localStars,meets,valid,anchor,block,lastB,M,and_assoc] <;> rfl


open HomologicalSnark.Presentation

private theorem onehot {m} (a : Fin m) (i : Nat) :
    (HomologicalSnark.Star.bit a).getLsbD i = decide (a.val = i) := by
  unfold HomologicalSnark.Star.bit
  rw [BitVec.getLsbD_shiftLeft]
  have e : (1 : BitVec m).getLsbD (i - a.val) =
      (decide (0 < m) && decide (i - a.val = 0)) := BitVec.getLsbD_one
  rw [e]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  omega

private theorem pattern {m} (x : BitVec m) (a b c : Fin m)
    (p : x.getLsbD a.val = true) (q : x.getLsbD b.val = true)
    (r : x.getLsbD c.val = false) (ne : a ≠ b) :
    x &&& HomologicalSnark.Star.mask (a,b,c) =
      HomologicalSnark.Star.bit a ^^^ HomologicalSnark.Star.bit b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [HomologicalSnark.Star.mask,BitVec.getLsbD_and,BitVec.getLsbD_or,
    BitVec.getLsbD_xor,onehot]
  have ab := Fin.val_ne_of_ne ne
  by_cases A : a.val = i
  · subst i; simp [p,Ne.symm ab]
  by_cases B : b.val = i
  · subst i; simp [q,ab]
  by_cases C : c.val = i
  · subst i; rw [r]; simp [A,B]
  simp [A,B,C]

private theorem localPair {m} (x : BitVec m) (a : Star m) (ok : meets true x a)
    (nd : a.1 ≠ a.2.1 ∧ a.1 ≠ a.2.2 ∧ a.2.1 ≠ a.2.2) :
    x &&& HomologicalSnark.Star.mask a ∈ HomologicalSnark.Star.pairs a := by
  obtain ⟨u,v,w⟩ := a
  have rule : ∀ p q r, star true p q r →
      (p = true ∧ q = true ∧ r = false) ∨ (p = true ∧ r = true ∧ q = false) ∨
      (q = true ∧ r = true ∧ p = false) := by decide
  simp only [HomologicalSnark.Star.pairs,List.mem_cons,List.not_mem_nil,or_false]
  rcases rule _ _ _ ok with ⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩
  · exact .inl (pattern x u v w p q r nd.1)
  · right; left
    have e := pattern x u w v p q r nd.2.1
    simp only [HomologicalSnark.Star.mask] at *
    exact Eq.trans (by ac_rfl) e
  · right; right
    have e := pattern x v w u p q r nd.2.2
    simp only [HomologicalSnark.Star.mask] at *
    rw [show HomologicalSnark.Star.bit u ^^^ HomologicalSnark.Star.bit v ^^^
          (HomologicalSnark.Star.bit u ^^^ HomologicalSnark.Star.bit w) =
          HomologicalSnark.Star.bit v ^^^ HomologicalSnark.Star.bit w by
      rw [BitVec.xor_comm (HomologicalSnark.Star.bit u) (HomologicalSnark.Star.bit v),
        BitVec.xor_assoc,← BitVec.xor_assoc (HomologicalSnark.Star.bit u)]
      simp]
    exact Eq.trans (by ac_rfl) e

def poleStars (s : Bool) : List (Star 29) := (localStars s).reverse

theorem inEnum (s) (x : Pole) (h : valid s true x) :
    x ∈ enumerateFactors (poleStars s) := by
  have nd : ∀ a ∈ poleStars s, a.1 ≠ a.2.1 ∧ a.1 ≠ a.2.2 ∧ a.2.1 ≠ a.2.2 := by
    cases s <;> decide +kernel
  apply factor_mem_enumeration (G := ⟨poleStars s⟩) (by cases s <;> decide +kernel)
  exact fun a ha => localPair x a ((stars_ok s true x).mpr h a (List.mem_reverse.mp ha)) (nd a ha)

def fs1 : List Pole :=
  [30273494,30275135,33435606,33437247,107936463,107937649,
   130936237,130937338,134098349,134099450,179174358,179175221,
   192589781,192590559,212729391,212729714,226143951,226145915,
   318143446,318144309,323997653,323998431,351698479,351698802,
   357551823,357553787,431951830,431953471,433188822,433190463,
   506452687,506453873,510851791,510852977,532614573,532615674,
   533851565,533852666]

theorem complete1 (x : Pole) : valid false true x = true ↔ x ∈ fs1 := by
  constructor
  · intro h
    have t : (enumerateFactors (poleStars false)).all fs1.contains := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp t _ (inEnum _ x h))
  · have t : fs1.all (valid false true) := by decide +kernel
    exact List.all_eq_true.mp t x

def fs2 : List Pole :=
  [7270390,30275135,33437247,107936463,130936237,130937338,
   130940753,134098349,134099450,134102865,179171253,179172031,
   192590334,192593749,212725423,212725746,226143726,226147919,
   318140341,318141119,323998206,324001621,351694511,351694834,
   357551598,357555791,405786614,410185718,431953471,433190463,
   506452687,510851791,532614573,532615674,532619089,533851565,
   533852666,533856081]

theorem complete2 (x : Pole) : valid true true x = true ↔ x ∈ fs2 := by
  constructor
  · intro h
    have t : (enumerateFactors (poleStars true)).all fs2.contains := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp t _ (inEnum _ x h))
  · have t : fs2.all (valid true true) := by decide +kernel
    exact List.all_eq_true.mp t x

end SnarkRank.Bl
