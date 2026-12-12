import HomologicalSnark.NamedGirth

/-! Cyclic cut sizes in the sharpness remark and the House of Graphs example.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.NamedExamples
open CubicCuts Presentation

variable {v : Nat} {es : List (Edge v)} {f : Edge v → BitVec d}

def crossing (s : Fin v → Bool) (e : Edge v) := s e.1 ^^ s e.2
def atVertex (i j : Fin v) := decide (j = i)
def cut (es : List (Edge v)) (s : Fin v → Bool) := es.filter (crossing s)
def Connected (es : List (Edge v)) :=
  ∀ s, cut es s = [] → ∀ i j, s i = s j

private theorem cut_add (f : Edge v → BitVec d) (es : List (Edge v)) (s t : Fin v → Bool) :
    labelSum f (cut es (fun i => s i ^^ t i)) =
      labelSum f (cut es s) ^^^ labelSum f (cut es t) := by
  have bit (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  induction es with
  | nil => simp [cut,labelSum]
  | cons e es ih =>
    have eq : crossing (fun i => s i ^^ t i) e = (crossing s e ^^ crossing t e) :=
      bit _ _ _ _
    simp only [cut,List.filter_cons,eq] at *
    cases a : crossing s e <;> cases b : crossing t e <;>
      simp only [Bool.false_xor,Bool.true_xor,Bool.not_true,Bool.not_false,ite_true,
        Bool.false_eq_true,ite_false,labelSum,List.map_cons,List.foldr_cons] at ih ⊢
    · exact ih
    · rw [ih]; ac_rfl
    · rw [ih]; ac_rfl
    · rw [ih]
      generalize ((List.filter (crossing s) es).map f).foldr (· ^^^ ·) 0 = x
      generalize ((List.filter (crossing t) es).map f).foldr (· ^^^ ·) 0 = y
      calc x ^^^ y = (f e ^^^ f e) ^^^ (x ^^^ y) := by simp
           _ = _ := by ac_rfl

private def balanced (es : List (Edge v)) (f : Edge v → BitVec d) :=
  (List.finRange v).all fun i => labelSum f (cut es (atVertex i)) == 0

/-- The xor of the labels across a cut is zero, since the incidence
equation holds at every vertex. -/
private theorem cut_zero (test : balanced es f = true) (s : Fin v → Bool) :
    labelSum f (cut es s) = 0 := by
  suffices ∀ is : List (Fin v), (∀ i, s i = true → i ∈ is) →
      labelSum f (cut es s) = 0 from this (List.finRange _) (fun _ _ => List.mem_finRange _)
  intro is
  induction is generalizing s with
  | nil =>
    intro h
    have empty : cut es s = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e _
      have none (i) : s i = false := Bool.eq_false_iff.mpr (fun hi => by simpa using h i hi)
      simp [crossing,none]
    rw [empty]; rfl
  | cons i is ih =>
    intro h
    cases a : s i with
    | false =>
      apply ih
      intro j hj
      rcases List.mem_cons.mp (h j hj) with rfl|h
      · simp [a] at hj
      exact h
    | true =>
      have cancel := ih (fun j => s j ^^ atVertex i j) (by
        intro j hj
        by_cases e : j = i
        · subst j; simp [atVertex,a] at hj
        simp [atVertex,e] at hj
        exact (List.mem_cons.mp (h _ hj)).resolve_left e)
      have z := beq_iff_eq.mp (List.all_eq_true.mp test i (List.mem_finRange _))
      rw [cut_add,z] at cancel
      simpa using cancel

private theorem no_bridges (test : balanced es f = true)
    (nonzero : (es.all fun e => f e != 0) = true) : Bridgeless es := by
  intro s size
  obtain ⟨e,eq⟩ : ∃ e, cut es s = [e] := List.length_eq_one_iff.mp size
  have h := cut_zero test s
  rw [eq] at h
  have mem : e ∈ cut es s := by rw [eq]; simp
  apply bne_iff_ne.mp (List.all_eq_true.mp nonzero e (List.mem_filter.mp mem).1)
  simpa [labelSum] using h

private def tree (es : List (Edge v)) : List (Fin v) → List (Fin v) → Bool
  | [], seen => (List.finRange v).all fun i => seen.contains i
  | i :: rest, seen =>
    (es.any fun e => (e.1 == i && seen.contains e.2) || (e.2 == i && seen.contains e.1)) &&
      tree es rest (i::seen)

private theorem tree_sound (root : Fin v) (ls : List (Fin v)) (test : tree es ls [root] = true) :
    Connected es := by
  intro s h
  have same (e : Edge v) (he : e ∈ es) : s e.1 = s e.2 := by
    have z := List.filter_eq_nil_iff.mp h e he
    unfold crossing at z
    cases a : s e.1 <;> cases b : s e.2 <;> simp_all
  have reach (ls seen : List (Fin v)) (t : tree es ls seen = true)
      (good : ∀ i ∈ seen, s i = s root) : ∀ i, s i = s root := by
    induction ls generalizing seen with
    | nil =>
      simp only [tree,List.all_eq_true,List.contains_iff_mem] at t
      exact fun i => good i (t i (List.mem_finRange _))
    | cons i ls ih =>
      simp only [tree,Bool.and_eq_true,List.any_eq_true,Bool.or_eq_true,
        List.contains_iff_mem,beq_iff_eq] at t
      apply ih _ t.2
      intro j hj
      rcases List.mem_cons.mp hj with rfl|h
      · obtain ⟨e,he,⟨rfl,h⟩|⟨rfl,h⟩⟩ := t.1
        · exact (same e he).trans (good _ h)
        · exact (same e he).symm.trans (good _ h)
      exact good _ h
  have all := reach ls [root] test (by simp)
  exact fun i j => (all i).trans (all j).symm

private theorem has_edge {s : Fin v → Bool} (h : HasCycle (interior es s)) :
    ∃ e ∈ es, s e.1 = true ∧ s e.2 = true := by
  obtain ⟨cs,hcs,ne,_⟩ := h
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ ne
  have t := List.mem_filter.mp (hcs.subset he)
  exact ⟨e,t.1,(Bool.and_eq_true _ _).mp t.2⟩

private theorem nontrivial (conn : Connected es) {s : Fin v → Bool}
    (left : HasCycle (interior es s)) (right : HasCycle (interior es (fun i => !s i))) :
    cut es s ≠ [] := by
  intro h
  obtain ⟨e,_,a,_⟩ := has_edge left
  obtain ⟨e',_,b,_⟩ := has_edge right
  rw [conn s h _ e'.1] at a
  simp [a] at b

private def allowed (es : List (Edge v)) (xs : List (Edge v)) :=
  (List.finRange v).any fun i => (cut es (atVertex i)).reverse == xs

private theorem near_constant (conn : Connected es) {s : Fin v → Bool} {i : Fin v}
    (h : cut es (atVertex i) = cut es s) : ∃ b, ∀ j, j ≠ i → s j = b := by
  let t j := s j ^^ atVertex i j
  have empty : cut es t = [] := by
    refine List.filter_eq_nil_iff.mpr (fun e he => ?_)
    have same (u : Fin v → Bool) : e ∈ cut es u ↔ crossing u e = true := by
      simp [cut,he]
    have eq := Bool.eq_iff_iff.mpr ((same (atVertex i)).symm.trans (h ▸ same s))
    change ¬ (t e.1 ^^ t e.2) = true
    have add (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    unfold t
    rw [add]
    change ¬ (crossing s e ^^ crossing (atVertex i) e) = true
    simp [eq]
  exact ⟨t i,fun j ne => by simpa [t,atVertex,ne] using conn t empty j i⟩

private theorem outside (simple : (es.all fun e => e.1 != e.2) = true)
    (i : Fin v) (s : Fin v → Bool) (h : HasCycle (interior es s)) :
    ∃ j, j ≠ i ∧ s j = true := by
  obtain ⟨e,he,a,b⟩ := has_edge h
  have ne := bne_iff_ne.mp (List.all_eq_true.mp simple _ he)
  by_cases eq : e.1 = i
  · exact ⟨_,fun h => ne (eq.trans h.symm),b⟩
  exact ⟨_,eq,a⟩

private theorem four_connected (conn : Connected es)
    (simple : (es.all fun e => e.1 != e.2) = true)
    (test : balanced es f = true) (small : search f (allowed es) es 3 [] 0 = true) :
    CyclicallyFourConnected es := by
  intro s left right
  apply Nat.le_of_not_gt
  intro lt
  have size : (cut es s).length ≤ 3 := Nat.le_of_lt_succ lt
  have valid := search_sound small List.filter_sublist (nontrivial conn left right)
    size (cut_zero test s)
  simp only [List.append_nil,allowed,List.any_eq_true,beq_iff_eq] at valid
  obtain ⟨i,_,eq⟩ := valid
  obtain ⟨b,h⟩ := near_constant conn (List.reverse_inj.mp eq)
  obtain ⟨j,ne,a⟩ := outside simple i _ left
  obtain ⟨k,nk,c⟩ := outside simple i _ right
  rw [h _ ne] at a
  simp [h _ nk,a] at c

def CyclicConnectivity (es : List (Edge v)) (k : Nat) :=
  (∃ s, HasCycle (interior es s) ∧ HasCycle (interior es (fun i => !s i)) ∧ cutSize es s = k) ∧
  ∀ s, HasCycle (interior es s) → HasCycle (interior es (fun i => !s i)) → k ≤ cutSize es s

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option Elab.async false

private def doubleLabels : List (BitVec 11) :=
  [1,2,4,8,16,19,31,32,38,54,
    63,3,6,12,64,128,256,512,1365,1429,
    1685,1771,1899,574,126,192,384,768,62,62]

private def doubleLabel (e : Edge 20) := doubleLabels[doubleGraph.idxOf e]!

theorem double_connected : Connected doubleGraph :=
  tree_sound 0 [4,3,2,1,5,7,9,6,8,10,14,13,12,11,15,17,19,16,18] (by decide +kernel)

private theorem double_balance : balanced doubleGraph doubleLabel = true := by decide +kernel

theorem double_bridgeless : Bridgeless doubleGraph :=
  no_bridges double_balance (by decide +kernel)

private def hogLabels : List (BitVec 11) :=
  [1,2,4,7,3,8,16,24,32,23,
    10,55,61,64,33,128,125,253,132,220,
    256,512,1681,1425,768,280,1557,576,1357,1805]

private def hogLabel (e : Edge 20) := hogLabels[hogGraph.idxOf e]!

theorem hog_connected : Connected hogGraph :=
  tree_sound 0 [4,2,5,1,3,7,6,8,9,11,10,12,13,14,15,16,17,18,19] (by decide +kernel)

private theorem hog_balance : balanced hogGraph hogLabel = true := by decide +kernel

theorem hog_bridgeless : Bridgeless hogGraph :=
  no_bridges hog_balance (by decide +kernel)

theorem hog_cyclic : CyclicallyFourConnected hogGraph :=
  four_connected hog_connected (by decide +kernel) hog_balance (by decide +kernel)

theorem double_cyclic : CyclicConnectivity doubleGraph 2 := by
  constructor
  · let s (i : Fin 20) := decide (i.val < 10)
    refine ⟨s,cycle_in_small_shore double_cubic _ ?_ ?_,
      cycle_in_small_shore double_cubic _ ?_ ?_,?_⟩ <;> decide +kernel
  intro s left right
  have ne : cutSize doubleGraph s ≠ 0 :=
    fun eq => nontrivial double_connected left right (List.eq_nil_of_length_eq_zero eq)
  have one := double_bridgeless s
  omega

theorem double_not_colorable : ¬ TaitColorable doublePetersen := by
  obtain ⟨L,sf⟩ := double_rank_one.2.1
  intro h
  exact (sumFree_iff_kernel_avoids L).mp sf 0
    ((tait_colourable_iff_zero_forbidden _ (by unfold DistinctStars; decide +kernel)).mp h)
    L.read_zero

theorem hog_not_colorable : ¬ TaitColorable hog20 := by
  obtain ⟨L,sf⟩ := hog20_rank.2.1
  intro h
  exact (sumFree_iff_kernel_avoids L).mp sf 0
    ((tait_colourable_iff_zero_forbidden _ (by unfold DistinctStars; decide +kernel)).mp h)
    L.read_zero

end HomologicalSnark.NamedExamples
