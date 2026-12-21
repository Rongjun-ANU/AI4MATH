import HomologicalSnark.DotWalk

/-! Two distinct crossing edges for every nonconstant cut.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.Dots

/-- This simultaneously rules out a disconnection and a bridge. Both
orientations of each undirected edge occur in the dart list. -/
def ConnectedBridgeless (G : Graph) :=
  ∀ s : Nat → Bool, ∀ i ∈ G.nodes, ∀ j ∈ G.nodes, s i ≠ s j →
    ∃ a ∈ darts G.edges, ∃ b ∈ darts G.edges,
      s a.1 ≠ s a.2 ∧ s b.1 ≠ s b.2 ∧ a ≠ b ∧ a ≠ b.swap

/-- The least and greatest numbered vertices are adjacent. Every other
vertex is adjacent to vertices with both lower and higher numbers. The
two monotone searches never need the distinguished edge. -/
def ordering (G : Graph) (code last : Nat) :=
  let r := rename code
  decide (0 < G.n ∧ last < G.n) && (neigh G 0).contains last &&
  (G.nodes.all fun v =>
    (v == 0 || (neigh G v).any fun u =>
      decide (u < G.n ∧ r u < r v ∧ ¬ (v = last ∧ u = 0))) &&
    (v == last || (neigh G v).any fun u =>
      decide (u < G.n ∧ r v < r u)))

private theorem minimum (P : Nat → Prop) (f : Nat → Nat) (x) (hx : P x) :
    ∃ y, P y ∧ ∀ z, P z → f y ≤ f z := by
  generalize h : f x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    classical
    by_cases yes : ∃ z, P z ∧ f z < f x
    · obtain ⟨z,hz,lt⟩ := yes
      exact ih _ (h ▸ lt) z hz rfl
    exact ⟨x,hx,fun z hz => Nat.le_of_not_gt (fun lt => yes ⟨z,hz,lt⟩)⟩

private theorem adjacent {G : Graph} {v u : Nat} (h : u ∈ neigh G v) : (v,u) ∈ darts G.edges := by
  obtain ⟨⟨a,b⟩,he,hu⟩ := List.mem_filterMap.mp h
  split at hu
  · rename_i ha
    simp only [Option.some.injEq] at hu
    simpa only [← ha,← hu] using he
  contradiction

theorem ordering_sound {G : Graph} {code last : Nat} (ok : ordering G code last = true) :
    ConnectedBridgeless G := by
  simp only [ordering,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.any_eq_true,List.contains_iff_mem,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨pos,small⟩,edge⟩,rule⟩ := ok
  intro s i hi j hj ne
  let P := fun v => v ∈ G.nodes ∧ s v ≠ s 0
  have point : ∃ x, P x := by
    by_cases h : s i = s 0
    · exact ⟨j,hj,fun e => ne (h.trans e.symm)⟩
    exact ⟨i,hi,h⟩
  obtain ⟨x,hx⟩ := point
  obtain ⟨a,ha,lo⟩ := minimum P (rename code) x hx
  have t : a ≠ 0 := fun e => ha.2 (congrArg s e)
  obtain ⟨u,hu,su,lt,ex⟩ := (rule a ha.1).1.resolve_left t
  have same : s u = s 0 := by
    apply Classical.byContradiction
    intro diff
    exact Nat.not_le_of_lt lt (lo u ⟨List.mem_range.mpr su,diff⟩)
  have crossed : s a ≠ s u := by rw [same]; exact ha.2
  refine ⟨(a,u),adjacent hu,?_⟩
  by_cases d : s last = s 0
  · obtain ⟨b,hb,up⟩ := minimum P (fun v => 32 - rename code v) x hx
    have t : b ≠ last := fun e => hb.2 ((congrArg s e).trans d)
    obtain ⟨v,hv,sv,gt⟩ := (rule b hb.1).2.resolve_left t
    have same' : s v = s 0 := by
      apply Classical.byContradiction
      intro diff
      have bad := up v ⟨List.mem_range.mpr sv,diff⟩
      have h : rename code v < 32 := Nat.mod_lt _ (by decide)
      omega
    refine ⟨(b,v),adjacent hv,crossed,?_,?_,?_⟩
    · change s b ≠ s v
      rw [same']
      exact hb.2
    · intro e
      cases e
      omega
    intro e
    exact ha.2 ((congrArg s (congrArg Prod.fst e)).trans same')
  refine ⟨(0,last),adjacent edge,crossed,Ne.symm d,?_,?_⟩
  · exact fun e => t (congrArg Prod.fst e)
  exact fun e => ex ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

end HomologicalSnark.Dots
