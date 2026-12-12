import HomologicalSnark.PetersenBrick

/-! Matching restrictions through a sequence of cubic tight-cut contractions.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark
open Presentation

def mapStar (edge : Fin n → Fin m) (s : Star n) : Star m :=
  (edge s.1, edge s.2.1, edge s.2.2)

def touches (s : Star m) (e : Fin m) := e = s.1 ∨ e = s.2.1 ∨ e = s.2.2
def crosses (G : Presentation m) (shore : Fin G.stars.length → Bool) (e : Fin m) :=
  ∃ u v, shore u ≠ shore v ∧ touches G.stars[u.val] e ∧ touches G.stars[v.val] e

def degreeAt (s : Star m) (x : BitVec m) :=
  (x.getLsbD s.1.val).toNat + (x.getLsbD s.2.1.val).toNat + (x.getLsbD s.2.2.val).toNat

/-- Incidence data used at a contraction. Only the contracted vertex has a new star.
Its three original edges are exactly the cut, and every perfect matching meets it once. -/
structure TightCutStep (G : Presentation m) (H : Presentation n) where
  edge : Fin n → Fin m
  injective : ∀ {a b}, edge a = edge b → a = b
  shore : Fin G.stars.length → Bool
  cut : Star n
  cut_vertex : cut ∈ H.stars
  distinct : cut.1 ≠ cut.2.1 ∧ cut.1 ≠ cut.2.2 ∧ cut.2.1 ≠ cut.2.2
  cut_edges : ∀ e, crosses G shore e ↔ touches (mapStar edge cut) e
  inherited : ∀ s ∈ H.stars, s = cut ∨ mapStar edge s ∈ G.stars
  tight : ∀ x, G.PerfectMatching x → degreeAt (mapStar edge cut) x = 1

private theorem restrict_op (edge : Fin n → Fin m) (x y : BitVec m) :
    restrictEdges edge (x &&& y) = restrictEdges edge x &&& restrictEdges edge y ∧
    restrictEdges edge (x ||| y) = restrictEdges edge x ||| restrictEdges edge y ∧
    restrictEdges edge (x ^^^ y) = restrictEdges edge x ^^^ restrictEdges edge y := by
  refine ⟨?_,?_,?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  all_goals
    let i : Fin n := ⟨j,hj⟩
    simp only [show j = i.val from rfl, restrict_bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_xor]

private theorem restricted_bitmask (edge : Fin n → Fin m) (inj : ∀ {a b}, edge a = edge b → a = b)
    (p : Fin n) : restrictEdges edge (Star.bit (edge p)) = Star.bit p := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin n := ⟨j,hj⟩
  change (restrictEdges edge (Star.bit (edge p))).getLsbD i.val = (Star.bit p).getLsbD i.val
  rw [restrict_bit,bitAt,bitAt]
  apply decide_eq_decide.mpr
  exact ⟨fun eq => congrArg Fin.val (inj (Fin.ext eq)),fun eq => congrArg (fun x => (edge x).val) (Fin.ext eq)⟩

private theorem inherited_star {G : Presentation m} {H : Presentation n} (c : TightCutStep G H)
    (s : Star n) (x : BitVec m) (h : x &&& (mapStar c.edge s).mask ∈ (mapStar c.edge s).pairs) :
    restrictEdges c.edge x &&& s.mask ∈ s.pairs := by
  obtain ⟨a,b,d⟩ := s
  have mask := fun (x y : BitVec m) => (restrict_op c.edge x y).2.1
  have xor := fun (x y : BitVec m) => (restrict_op c.edge x y).2.2
  simp only [mapStar,Star.pairs,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  rcases h with h | h | h
  all_goals
    have r := congrArg (restrictEdges c.edge) h
    simp only [Star.mask,(restrict_op c.edge _ _).1,mask,xor,restricted_bitmask c.edge c.injective] at r
    first | exact Or.inl r | exact Or.inr (Or.inl r) | exact Or.inr (Or.inr r)

theorem factor_complement_of_degree_one (s : Star n) (x : BitVec n)
    (hd : s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2) (tight : degreeAt s x = 1) :
    (~~~x) &&& s.mask ∈ s.pairs := by
  obtain ⟨a,b,c⟩ := s
  obtain ⟨ab,ac,bc⟩ := hd
  have nab : a.val ≠ b.val := fun h => ab (Fin.ext h)
  have nac : a.val ≠ c.val := fun h => ac (Fin.ext h)
  have nbc : b.val ≠ c.val := fun h => bc (Fin.ext h)
  have nba := Ne.symm nab
  have nca := Ne.symm nac
  have ncb := Ne.symm nbc
  simp only [Star.pairs,List.mem_cons,List.not_mem_nil,or_false]
  change (x.getLsbD a.val).toNat + (x.getLsbD b.val).toNat + (x.getLsbD c.val).toNat = 1 at tight
  cases ha : x.getLsbD a.val <;> cases hb : x.getLsbD b.val <;> cases hc : x.getLsbD c.val <;>
    simp at tight
  all_goals
    first | (apply Or.inl; guard_hyp hc : x.getLsbD c.val = true)
          | (apply Or.inr; apply Or.inl; guard_hyp hb : x.getLsbD b.val = true)
          | (apply Or.inr; apply Or.inr)
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let i : Fin n := ⟨j,hj⟩
    have bit (e : Fin n) : (Star.bit e).getLsbD j = decide (e.val = j) := bitAt e i
    simp only [Star.mask,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_xor,
      BitVec.getLsbD_not,hj,decide_true,Bool.true_and,bit]
    by_cases ja : a.val = j
    · subst j; simp_all
    by_cases jb : b.val = j
    · subst j; simp_all
    by_cases jc : c.val = j
    · subst j; simp_all
    simp [ja,jb,jc]

theorem tight_cut_restricts {G : Presentation m} {H : Presentation n} (c : TightCutStep G H) :
    MatchingRestriction G H c.edge := by
  intro x hx s hs
  rcases c.inherited s hs with rfl | kept
  · apply factor_complement_of_degree_one _ _ c.distinct
    simpa only [degreeAt,mapStar,restrict_bit] using c.tight x hx
  · rw [← restrict_complement]
    exact inherited_star c s (~~~x) (hx _ kept)

/-- A labelled branch of successive cubic tight-cut contractions ending at the Petersen graph. -/
inductive PetersenBranch : {m : Nat} → Presentation m → Prop
  | terminal : PetersenBranch petersen
  | step {G : Presentation m} {H : Presentation n} : TightCutStep G H → PetersenBranch H → PetersenBranch G

theorem petersen_branch_rank_one {G : Presentation m} (branch : PetersenBranch G) : G.HasRank 1 := by
  have restriction {k : Nat} {Q : Presentation k} (h : PetersenBranch Q) :
      ∃ f : Fin 15 → Fin k, MatchingRestriction Q petersen f := by
    induction h with
    | terminal =>
      refine ⟨id,fun x hx => ?_⟩
      have eq : restrictEdges id x = x := by
        apply BitVec.eq_of_getLsbD_eq
        exact fun j hj => restrict_bit id x ⟨j,hj⟩
      rwa [eq]
    | step c _ ih =>
      obtain ⟨f,hr⟩ := ih
      exact ⟨_, restriction_compose (tight_cut_restricts c) hr⟩
  obtain ⟨f,h⟩ := restriction branch
  exact petersen_restriction_rank_one f h

end HomologicalSnark
