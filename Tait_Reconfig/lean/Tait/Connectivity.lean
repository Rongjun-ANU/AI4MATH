import Tait.Cyclic

namespace Tait.Cyclic

private def total (xs : List α) (f : α → Nat) := (xs.map f).sum
private theorem total_perm {xs ys : List α} (h : xs.Perm ys) (f : α → Nat) :
    total xs f = total ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [total] at ih ⊢; omega
  | swap => simp [total,Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

private theorem total_flat (xs : List α) (f : α → List β) (g : β → Nat) :
    total (xs.flatMap f) g = total xs (fun a => total (f a) g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total,List.map_append,List.sum_append] at ih ⊢; omega

private theorem total_congr (xs : List α) (f g : α → Nat) (h : ∀ a ∈ xs, f a = g a) :
    total xs f = total xs g := by
  exact congrArg List.sum (List.map_congr_left h)

private theorem total_le (xs : List α) (f g : α → Nat) (h : ∀ a ∈ xs, f a ≤ g a) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have hr := ih (by intro v hv; exact h _ (by simp [hv]))
    have ha := h a (by simp)
    simp [total] at hr ⊢; omega

private theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun a => f a + g a) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total] at ih ⊢; omega

private theorem total_zero_iff (xs : List α) (f : α → Nat) :
    total xs f = 0 ↔ ∀ a ∈ xs, f a = 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change f x + total xs f = 0 ↔ _
    simp [ih]

private theorem sum_ports (g : Net V) (f : Dart V → Nat) :
    total g.es (fun e => f e.1 + f e.2) = total g.vs (fun v => f (v,0) + f (v,1) + f (v,2)) := by
  have h := total_perm g.once f
  rw [total_flat,total_flat] at h
  simpa [total,ports,Nat.add_assoc] using h

def majority (s : Dart V → Bool) (v : V) :=
  (s (v,0) && s (v,1)) || (s (v,1) && s (v,2)) || (s (v,0) && s (v,2))

private def dissent (s : Dart V → Bool) (d : Dart V) := crosses (s d) (majority s d.1)
private def splits (s : Dart V → Bool) (v : V) := dissent s (v,0) + dissent s (v,1) + dissent s (v,2)
private def ext (g : Net V) (s : Dart V → Bool) := total g.es (fun e => crosses (s e.1) (s e.2))
private def splitCount (g : Net V) (s : Dart V → Bool) := total g.vs (splits s)

private theorem rim_cost (s : Dart V → Bool) (v : V) :
    total (ports.map (rim v)) (fun e => crosses (s e.1.1) (s e.2.1)) = 2 * splits s v := by
  change crosses (s (v,0)) (s (v,1)) + (crosses (s (v,1)) (s (v,2)) + (crosses (s (v,2)) (s (v,0)) + 0)) = _
  unfold splits dissent majority crosses
  cases s (v,0) <;> cases s (v,1) <;> cases s (v,2) <;> decide

theorem trunc_cut (g : Net V) (s : Dart V → Bool) :
    cut (truncEdges g) s = ext g s + 2 * splitCount g s := by
  unfold cut truncEdges
  rw [List.map_append,List.sum_append]
  congr 1
  · simp [ext,total,oldEdge,List.map_map,Function.comp_def]
  · change total (g.vs.flatMap _) _ = _
    rw [total_flat]
    rw [total_congr _ _ _ (fun v _ => rim_cost s v)]
    unfold splitCount
    induction g.vs with
    | nil => rfl
    | cons v vs ih => simp [total] at ih ⊢; omega

theorem majority_cut (g : Net V) (s : Dart V → Bool) :
    cut g.es (majority s) ≤ ext g s + splitCount g s := by
  have tr : ∀ a b c d : Bool, crosses a d ≤ crosses b c + (crosses b a + crosses c d) := by decide
  have bound := total_le g.es _ _ (fun e _ => tr (majority s e.1.1) (s e.1) (s e.2) (majority s e.2.1))
  rw [total_add] at bound
  have eq := sum_ports g (dissent s)
  exact Nat.le_trans (show cut g.es (majority s) ≤ ext g s + total g.es (fun e => dissent s e.1 + dissent s e.2) from bound) (Nat.le_of_eq (congrArg (ext g s + ·) eq))

theorem three_preserved (g : Net V) (old : threeCuts g.es) : threeCuts (truncEdges g) := by
  intro s ⟨x,y,ne⟩
  rw [trunc_cut]
  by_cases hm : ∃ x y, majority s x ≠ majority s y
  · have h := old _ hm; have b := majority_cut g s; omega
  · have const (v w) : majority s v = majority s w := by
      by_cases e : majority s v = majority s w
      · exact e
      · exact False.elim (hm ⟨v,w,e⟩)
    have nonzero : splitCount g s ≠ 0 := by
      intro z
      have alone (d : Dart V) : s d = majority s d.1 := by
        have h := (total_zero_iff _ _).mp z d.1 (g.complete _)
        rcases d with ⟨v,i⟩
        have all0 : ∀ i : Port, i=0 ∨ i=1 ∨ i=2 := by decide
        rcases all0 i with rfl | rfl | rfl <;> simp [splits,dissent,crosses] at h <;> simp_all
      exact ne ((alone x).trans ((const _ _).trans (alone y).symm))
    by_cases zero : ext g s = 0
    · have same (e) (h : e ∈ g.es) : s e.1 = s e.2 := by
        have eq := (total_zero_iff _ _).mp zero e h
        simpa [crosses] using eq
      have pairs : total g.es (fun e => dissent s e.1 + dissent s e.2) =
          total g.es (dissent s ·.1) + total g.es (dissent s ·.1) := by
        rw [← total_add]
        apply total_congr
        intro e he
        simp only [dissent,same e he,const e.1.1 e.2.1]
      rw [sum_ports g (dissent s)] at pairs
      change splitCount g s = _ at pairs
      omega
    · omega

theorem trunc_vertex_count (g : Net V) : (truncated g).vs.length = 3 * g.vs.length := by
  change (g.vs.flatMap (fun v => ports.map (v,·))).length = _
  induction g.vs with
  | nil => rfl
  | cons v vs ih => simp [ports] at ih ⊢; omega

def NoCrossAfter (es : List (Edge V)) (removed : List V) (s : V → Bool) :=
  ∀ e ∈ es, e.1.1 ∉ removed → e.2.1 ∉ removed → s e.1.1 = s e.2.1

/-- Cut characterization of connectedness after deleting up to two vertices. -/
def ThreeVertex (es : List (Edge V)) := ∀ (removed : List V), removed.length ≤ 2 →
  ∀ s, NoCrossAfter es removed s → ∀ a b, a ∉ removed → b ∉ removed → s a = s b

private theorem rim_mem (g : Net V) (v : V) (i : Port) : rim v i ∈ truncEdges g := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨v,g.complete _,List.mem_map.mpr ⟨i,(by decide : ∀ j, j ∈ ports) i,rfl⟩⟩

private theorem filtered_length (vs : List α) (p : α → Bool) :
    total vs (p · |>.toNat) = (vs.filter p).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => cases h : p v <;> simp [total,h] at ih ⊢ <;> omega

theorem trunc_three_vertex [DecidableEq V] (g : Net V) (old : threeCuts g.es) :
    ThreeVertex (truncEdges g) := by
  intro removed small s no a b freeA freeB
  have pickExists (v : V) : ∃ i : Port, (v,i) ∉ removed := by
    by_cases h : ∀ i : Port, (v,i) ∈ removed
    · have nd : ([(v,(0:Port)),(v,1),(v,2)] : List (Dart V)).Nodup := by simp
      have inc : [(v,(0:Port)),(v,1),(v,2)] ⊆ removed := by
        intro d hd; simp at hd; rcases hd with rfl|rfl|rfl <;> exact h _
      have := nd.length_le_of_subset inc; simp at this; omega
    · exact Classical.not_forall.mp h
  let pick := fun v => Classical.choose (pickExists v)
  have free (v : V) : (v,pick v) ∉ removed := Classical.choose_spec (pickExists v)
  have agree (v : V) (i j : Port) (hi : (v,i) ∉ removed) (hj : (v,j) ∉ removed) :
      s (v,i) = s (v,j) := by
    have rule : ∀ i j : Port, i=j ∨ j=next i ∨ i=next j := by decide
    rcases rule i j with rfl | rfl | rfl
    · rfl
    · exact no (rim v i) (rim_mem _ _ _) hi hj
    · exact (no (rim v j) (rim_mem _ _ _) hj hi).symm
  let maj := fun v => s (v,pick v)
  have eqFree (d : Dart V) (hf : d ∉ removed) : s d = maj d.1 := agree _ _ _ hf (free _)
  by_cases eq : s a = s b
  · exact eq
  exfalso
  have nt : ∃ x y, maj x ≠ maj y := ⟨a.1,b.1,fun h => eq ((eqFree _ freeA).trans (h.trans (eqFree _ freeB).symm))⟩
  let lost (d : Dart V) := (decide (d ∈ removed)).toNat
  have bound := total_le g.es (fun e => crosses (maj e.1.1) (maj e.2.1))
    (fun e => lost e.1 + lost e.2) (by
      intro e he
      by_cases h1 : e.1 ∈ removed <;> by_cases h2 : e.2 ∈ removed
      all_goals first | (simp [lost,h1,h2,crosses]; cases maj e.1.1 <;> cases maj e.2.1 <;> decide) | skip
      have h := no (oldEdge e) (List.mem_append_left _ (List.mem_map.mpr ⟨e,he,rfl⟩)) h1 h2
      have hh : maj e.1.1 = maj e.2.1 := (eqFree _ h1).symm.trans (h.trans (eqFree _ h2))
      simp [hh,crosses,lost,h1,h2])
  have hs := sum_ports g lost
  have eqTotal : total (truncated g).vs lost = total g.vs (fun v => lost (v,0) + lost (v,1) + lost (v,2)) := by
    change total (g.vs.flatMap _) _ = _; rw [total_flat]; simp [total,ports,Nat.add_assoc]
  rw [hs,← eqTotal] at bound
  change cut g.es maj ≤ total (truncated g).vs (fun d => (decide (d ∈ removed)).toNat) at bound
  rw [filtered_length] at bound
  have nd := (truncated g).nodup.filter (fun d => decide (d ∈ removed))
  have lim := List.Nodup.length_le_of_subset nd (l₂ := removed) (by intro x h; exact of_decide_eq_true (List.mem_filter.mp h).2)
  have := old maj nt; omega

private theorem one_vertex [DecidableEq V] (vs : List V) (v : V) (nd : vs.Nodup) :
    total vs (fun w => (decide (w=v)).toNat) = if v ∈ vs then 1 else 0 := by
  induction vs with
  | nil => simp [total]
  | cons w ws ih =>
    have p := List.nodup_cons.mp nd
    by_cases e : w=v
    · subst w; simp [total] at ih ⊢; simp [ih p.2,p.1]
    · simp [total] at ih ⊢; simp [e,Ne.symm e,ih p.2]

/-- The cut around any one new triangle has exactly three edges. Each other original
vertex supplies another intact triangle on its opposite side. -/
theorem triangle_cut [DecidableEq V] (g : Net V) (v : V) :
    cut (truncEdges g) (fun d => decide (d.1=v)) = 3 := by
  let s : Dart V → Bool := fun d => decide (d.1=v)
  have rimZero (w : V) : splits s w = 0 := by
    unfold splits dissent majority crosses s
    cases decide (w = v) <;> decide
  have emptySplit : splitCount g s = 0 := (total_zero_iff ..).2 (fun a _ => rimZero a)
  have bothEnds (e : Edge V) (he : e ∈ g.es) : crosses (s e.1) (s e.2) = (s e.1).toNat + (s e.2).toNat := by
    have h := g.loopless e he
    by_cases a : e.1.1 = v <;> by_cases b : e.2.1 = v <;> simp_all [s,crosses]
  have h := total_congr g.es _ _ bothEnds
  rw [sum_ports g (fun d => (s d).toNat)] at h
  have triple (x : V) : (s (x,0)).toNat + (s (x,1)).toNat + (s (x,2)).toNat =
      (s (x,0)).toNat + ((s (x,0)).toNat + (s (x,0)).toNat) := by simp [s,Nat.add_assoc]
  rw [total_congr _ _ _ (fun x _ => triple x),total_add,total_add] at h
  have cnt := one_vertex g.vs v g.nodup
  rw [ite_eq_left (g.complete v)] at cnt
  change total g.vs (fun x => (s (x,0)).toNat) = 1 at cnt
  rw [cnt] at h
  change cut (truncEdges g) s = 3
  rw [trunc_cut,emptySplit]
  exact (by simpa [ext] using h)

end Tait.Cyclic
