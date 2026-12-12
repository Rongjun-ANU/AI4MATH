import HomologicalSnark.TightCuts

/-! Relabelling the terminal brick in Theorem 3.1.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark
open Presentation

def starList (s : Star m) := [s.1, s.2.1, s.2.2]

/-- A graph isomorphism on incidence triples. Each star may have its own ordering. -/
structure CubicIso (G : Presentation m) (H : Presentation n) where
  edge : Fin n → Fin m
  back : Fin m → Fin n
  leftInv : ∀ i, back (edge i) = i
  rightInv : ∀ i, edge (back i) = i
  incidence : List.Perm (H.stars.map (fun s => (starList (mapStar edge s)).mergeSort))
      (G.stars.map (fun s => (starList s).mergeSort))

private theorem local_pair {s : Star m} {x : BitVec m}
    (dist : s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2)
    (h : (~~~x) &&& s.mask ∈ s.pairs) : degreeAt s x = 1 := by
  obtain ⟨a,b,c⟩ := s
  obtain ⟨ab,ac,bc⟩ := dist
  have eqb (i j : Fin m) : decide (i.val = j.val) = decide (i = j) :=
    decide_eq_decide.mpr ⟨Fin.ext,congrArg Fin.val⟩
  simp only [Star.pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h
  all_goals
    have vals (i : Fin m) := congrArg (fun z : BitVec m => z.getLsbD i.val) h
    have A := vals a
    have B := vals b
    have C := vals c
    simp only [Star.mask,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_xor,
      BitVec.getLsbD_not,bitAt,eqb,Fin.isLt,decide_true,Bool.true_and] at A B C
    simp [ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc] at A B C
    simp_all [degreeAt]

theorem matching_at_star_iff {s : Star m} {x : BitVec m}
    (dist : s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2) :
    (~~~x) &&& s.mask ∈ s.pairs ↔ degreeAt s x = 1 :=
  ⟨local_pair dist, factor_complement_of_degree_one s x dist⟩

private theorem star_degree_perm {s t : Star m} (h : (starList s).Perm (starList t)) (x : BitVec m) :
    degreeAt s x = degreeAt t x := by
  have e := (h.map (fun i : Fin m => (x.getLsbD i.val).toNat)).sum_nat
  simpa [starList,degreeAt,Nat.add_assoc] using e

/-- Ambient coordinates may include discarded edge labels. Matching restriction
only needs an injective labelling of the retained edges and their incidence stars. -/
theorem labelled_matching_restriction {G : Presentation m} {H : Presentation n} (edge : Fin n → Fin m)
    (inj : ∀ a b, edge a = edge b → a = b)
    (incidence : List.Perm (H.stars.map (fun s => (starList (mapStar edge s)).mergeSort))
      (G.stars.map (fun s => (starList s).mergeSort)))
    (distinct : ∀ s ∈ H.stars, (starList s).Nodup) : MatchingRestriction G H edge := by
  intro x hx s hs
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp (incidence.mem_iff.mp (List.mem_map_of_mem hs))
  have perm : (starList (mapStar edge s)).Perm (starList t) :=
    (List.mergeSort_perm _ _).symm.trans (eq ▸ List.mergeSort_perm _ _)
  have nd : (starList t).Nodup := perm.nodup_iff.mp
    (List.pairwise_map.mpr ((distinct s hs).imp (fun {a b} ne eq => ne (inj a b eq))))
  have unpack {l : Nat} (q : Star l) (d : (starList q).Nodup) :
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2 := by
    simpa [starList,and_assoc] using d
  apply (matching_at_star_iff (unpack _ (distinct s hs))).mpr
  have deg := (star_degree_perm perm x).trans ((matching_at_star_iff (unpack _ nd)).mp (hx t ht))
  simpa only [degreeAt,mapStar,restrict_bit] using deg

/-- Restriction of a perfect matching respects arbitrary edge labels and star orders. -/
theorem iso_matching_restriction {G : Presentation m} {H : Presentation n} (iso : CubicIso G H)
    (distinct : ∀ s ∈ H.stars, (starList s).Nodup) : MatchingRestriction G H iso.edge :=
  labelled_matching_restriction iso.edge (fun a b eq =>
    (iso.leftInv a).symm.trans ((congrArg iso.back eq).trans (iso.leftInv b))) iso.incidence distinct

inductive PetersenBrickBranch : {m : Nat} → Presentation m → Prop
  | terminal {G : Presentation m} : CubicIso G petersen → PetersenBrickBranch G
  | step {G : Presentation m} {H : Presentation n} :
      TightCutStep G H → PetersenBrickBranch H → PetersenBrickBranch G

theorem brick_branch_restriction {G : Presentation m} (h : PetersenBrickBranch G) :
    ∃ f : Fin 15 → Fin m, MatchingRestriction G petersen f := by
  induction h with
  | terminal iso =>
    exact ⟨iso.edge,iso_matching_restriction iso (by unfold starList petersen; decide)⟩
  | step c _ ih =>
    obtain ⟨f,hf⟩ := ih
    exact ⟨_,restriction_compose (tight_cut_restricts c) hf⟩

theorem brick_branch_hyperplane {G : Presentation m} (h : PetersenBrickBranch G) :
    ∃ es : List (Fin m), ∀ x, G.Factor x → parity es x = true := by
  obtain ⟨f,hf⟩ := brick_branch_restriction h
  refine ⟨pentagon.map f,fun x hx => ?_⟩
  have hp := hf (~~~x) (by simpa [PerfectMatching] using hx)
  rw [PerfectMatching,restrict_complement,BitVec.not_not] at hp
  exact (restrict_parity f x pentagon).trans (petersen_pentagon hp)

theorem brick_branch_rank_one {G : Presentation m} (h : PetersenBrickBranch G) : G.HasRank 1 := by
  obtain ⟨f,hf⟩ := brick_branch_restriction h
  exact petersen_restriction_rank_one f hf

theorem brick_branch_excludes_matching_lattice {G : Presentation m} (v : G.HasCubicVertex)
    (h : PetersenBrickBranch G) : ¬ G.MatchingLatticeOne := by
  obtain ⟨L,sf⟩ := (brick_branch_rank_one h).2.1
  exact fun lat => matching_lattice_no_low_rank v lat L (by decide) sf

end HomologicalSnark
