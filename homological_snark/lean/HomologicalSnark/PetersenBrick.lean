import HomologicalSnark.Matching

/-! Pullback of the Petersen pentagon functional in Theorem 3.1(a).
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark
open Presentation

def petersen : Presentation 15 := ⟨[
  (0,4,10),(0,1,11),(1,2,12),(2,3,13),(3,4,14),
  (5,9,10),(7,8,11),(5,6,12),(8,9,13),(6,7,14)]⟩

theorem petersen_incidence : incidenceMatches petersen 10 petersenEdges = true := by decide

def pentagon : List (Fin 15) := [0,1,2,3,4]

theorem petersen_pentagon {x : BitVec 15} (hf : petersen.Factor x) :
    parity pentagon x = true := by
  have covered : support petersen.stars = BitVec.allOnes 15 := by decide
  have checked : (enumerateFactors petersen.stars).all (parity pentagon) = true := by decide +kernel
  exact List.all_eq_true.mp checked x (factor_mem_enumeration covered hf)

/-- The input sends an edge of the contracted graph to its original edge. -/
def restrictEdges (edge : Fin n → Fin m) (x : BitVec m) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn fun i => x.getLsbD (edge i).val)).cast (by simp)

theorem restrict_bit (edge : Fin n → Fin m) (x : BitVec m) (i : Fin n) :
    (restrictEdges edge x).getLsbD i.val = x.getLsbD (edge i).val := by
  simp only [restrictEdges, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]

theorem restrict_complement (edge : Fin n → Fin m) (x : BitVec m) :
    restrictEdges edge (~~~x) = ~~~(restrictEdges edge x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin n := ⟨j,hj⟩
  change (restrictEdges edge (~~~x)).getLsbD i.val = (~~~(restrictEdges edge x)).getLsbD i.val
  simp only [restrict_bit, BitVec.getLsbD_not, i.isLt, (edge i).isLt, decide_true, Bool.true_and]

theorem restrict_parity (edge : Fin n → Fin m) (x : BitVec m) (indices : List (Fin n)) :
    parity (indices.map edge) x = parity indices (restrictEdges edge x) := by
  induction indices with
  | nil => rfl
  | cons i tail ih => simp only [List.map_cons, parity, ih, restrict_bit]

/-- Matching restriction is the property of each tight-cut contraction used by the proof. -/
def MatchingRestriction (G : Presentation m) (H : Presentation n) (edge : Fin n → Fin m) :=
  ∀ x, G.PerfectMatching x → H.PerfectMatching (restrictEdges edge x)

theorem restriction_compose {G : Presentation m} {H : Presentation n} {K : Presentation l}
    {edge : Fin n → Fin m} {next : Fin l → Fin n} (h : MatchingRestriction G H edge)
    (k : MatchingRestriction H K next) : MatchingRestriction G K (edge ∘ next) := by
  intro x hx
  have eq : restrictEdges (edge ∘ next) x = restrictEdges next (restrictEdges edge x) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change (restrictEdges (edge ∘ next) x).getLsbD (⟨i,hi⟩ : Fin l).val = _
    rw [restrict_bit, restrict_bit next _ ⟨i,hi⟩, restrict_bit]
    rfl
  rw [eq]
  exact k _ (h _ hx)

theorem petersen_restriction_rank_one {G : Presentation m} (edge : Fin 15 → Fin m)
    (res : MatchingRestriction G petersen edge) : G.HasRank 1 := by
  let L : G.CycleMap 1 := {
    eval := fun z => BitVec.ofBool (parity (pentagon.map edge) z.val)
    add := fun z w => by simp only [cycleSum, parity_xor, BitVec.ofBool_xor_ofBool] }
  have odd : ∀ x, G.Factor x → parity (pentagon.map edge) x = true := by
    intro x hx
    have comp : G.PerfectMatching (~~~x) := by simpa [PerfectMatching] using hx
    have contracted := res _ comp
    simp only [PerfectMatching, restrict_complement, BitVec.not_not] at contracted
    rw [restrict_parity]; exact petersen_pentagon contracted
  refine ⟨by decide, ⟨L, ?_⟩, fun k hk _ => hk⟩
  intro a b c ha hb hc
  simp only [CycleMap.read, dite_eq_left ha.isCycle, dite_eq_left hb.isCycle,
    dite_eq_left hc.isCycle, L, odd _ ha, odd _ hb, odd _ hc]
  exact (by decide : (1 : BitVec 1) ^^^ 1 ^^^ 1 ≠ 0)

theorem petersen_rank_one : petersen.HasRank 1 := by
  apply petersen_restriction_rank_one id
  intro x hx
  have eq : restrictEdges id x = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact restrict_bit id x ⟨i,hi⟩
  rwa [eq]

end HomologicalSnark
