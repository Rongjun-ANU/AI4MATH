import HomologicalSnark.PairingWitnesses

/-! The disjoint-cycle constraints force a forbidden class into the radical.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.AlternatingPairs
open BinarySubspaces BlanusaCensus CensusCheck Presentation

private theorem zero_total (B : Pairing) (xs : List Nat)
    (h : ∀ z ∈ xs, evaluate B 10 z = false) (m : Nat) :
    evaluate B 10 (total xs m) = false := by
  induction xs generalizing m with
  | nil => exact evaluate_zero _ _
  | cons a xs ih =>
    rw [total,evaluate_add,ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    split
    · rw [h a (by simp)]; rfl
    · rw [evaluate_zero]; rfl

private theorem basis_in (u : V) (vs : List V) (hu : u ∈ vs) : u ∈ sums vs := by
  have zz (L : List V) : 0 ∈ sums L := by
    induction L with
    | nil => simp [sums]
    | cons _ _ ih => exact List.mem_append_left _ ih
  induction vs with
  | nil => contradiction
  | cons a vs ih =>
    rcases List.mem_cons.mp hu with rfl|m
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨0,zz _,by simp⟩
    · exact List.mem_append_left _ (ih m)

set_option maxHeartbeats 1200000 in
theorem radical (B : Pairing) (sep : ∀ x y, edge x &&& edge y = 0 → B.eval x y = false)
    {s : Code} (dim : IsSubspaceOfDim second.pool s 3)
    (ker : ∀ u, has s u = true → ∀ y, B.eval (up u) y = false) :
    ∃ v : V, blanusaTwo.Forbidden (second.embed v) ∧ ∀ y, B.eval (up v) y = false := by
  have mem := (second_subspaces 3 (by decide) _).mpr dim
  rw [← witnesses_cover] at mem
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mem
  have vv := List.all_eq_true.mp witnesses_verified q mq
  simp only [valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at vv
  refine ⟨q.bad,?_,?_⟩
  · by_contra no
    have bad := vv.1
    rw [(second_coordinates.allowed _).mpr no] at bad
    contradiction
  have annihilate (x y : W) (m : (x,y) ∈ combinations q) : B.eval x y = false := by
    rcases List.mem_append.mp m with a|a
    · have sub := List.all_eq_true.mp exterior_relations (x,y) a
      change (edge x &&& edge y == 0) = true at sub
      exact sep x y (eq_of_beq sub)
    obtain ⟨u,hu,t⟩ := List.mem_flatMap.mp a
    obtain ⟨i,_,e⟩ := List.mem_map.mp t
    cases e
    exact ker u ((has_mask _ _).mpr (basis_in _ _ hu)) _
  apply eval_zero_basis
  intro j hj
  rw [← evaluate_exact,← vv.2 j (List.mem_range.mpr hj)]
  apply zero_total
  intro z hz
  obtain ⟨⟨x,y⟩,hm,rfl⟩ := List.mem_map.mp hz
  rw [evaluate_exact,annihilate x y hm]

end HomologicalSnark.AlternatingPairs
