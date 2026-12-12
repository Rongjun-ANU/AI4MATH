import HomologicalSnark.BoundarySpan

/-! Cut counts entering the fractional matching argument in Theorem 3.1.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.CubicCuts
open BinarySubspaces

abbrev Edge (v : Nat) := Fin v × Fin v
def ends (es : List (Edge v)) := es.flatMap (fun e => [e.1,e.2])
def Cubic (es : List (Edge v)) :=
  (ends es).Perm ((List.finRange v).flatMap (fun i => [i,i,i]))
def order (s : Fin v → Bool) := ((List.finRange v).filter s).length
def interior (es : List (Edge v)) (s : Fin v → Bool) :=
  es.filter (fun e => s e.1 && s e.2)
def cutSize (es : List (Edge v)) (s : Fin v → Bool) :=
  (es.filter (fun e => s e.1 ^^ s e.2)).length

private theorem count_ends (es : List (Edge v)) (s : Fin v → Bool) :
    ((ends es).filter s).length = 2*(interior es s).length + cutSize es s := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases l : s e.1 <;> cases r : s e.2 <;>
      simp [ends,interior,cutSize,l,r] at ih ⊢ <;> omega

private theorem count_three (vs : List α) (s : α → Bool) :
    (((vs.flatMap fun i => [i,i,i]).filter s).length) = 3*(vs.filter s).length := by
  induction vs with
  | nil => rfl
  | cons i vs ih => cases h : s i <;> simp [h] at ih ⊢ <;> omega

theorem cubic_cut_identity {es : List (Edge v)} (h : Cubic es) (s : Fin v → Bool) :
    3*order s = 2*(interior es s).length + cutSize es s :=
  (count_three _ _).symm.trans (((h.filter s).length_eq).symm.trans (count_ends es s))

/-- Every one-edge cut in an undirected graph is a bridge cut. This formulation uses
the edge cut of the vertex bipartition and also covers the empty and full shore. -/
def Bridgeless (es : List (Edge v)) := ∀ s, cutSize es s ≠ 1

theorem odd_cut_inequality {es : List (Edge v)} (cubic : Cubic es) (bridges : Bridgeless es)
    (s : Fin v → Bool) (odd : order s % 2 = 1) : 3 ≤ cutSize es s := by
  have eq := cubic_cut_identity cubic s
  have ne := bridges s
  omega

theorem small_cut_internal_edges {es : List (Edge v)} (cubic : Cubic es) (s : Fin v → Bool)
    (nontrivial : 2 ≤ order s) (small : cutSize es s ≤ 3) :
    order s ≤ (interior es s).length := by
  have eq := cubic_cut_identity cubic s
  omega

/-- Boundary of an edge over the two-element field. Equal endpoints cancel. -/
def column (e : Edge v) := Star.bit e.1 ^^^ Star.bit e.2

def edgeBoundary (es : List (Edge v)) := (es.map column).foldr (· ^^^ ·) 0
def HasCycle (es : List (Edge v)) := ∃ cs : List (Edge v), cs.Sublist es ∧ cs ≠ [] ∧ edgeBoundary cs = 0

private theorem generator_mem {vs : List (BitVec m)} {x} (hx : x ∈ vs) : x ∈ sums vs := by
  induction vs with
  | nil => simp at hx
  | cons a vs ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨0,zero_sum_mem _,by simp⟩)
    · exact List.mem_append_left _ (ih h)

private theorem span_monotone {us vs : List (BitVec m)} (contained : ∀ a ∈ us, a ∈ sums vs) :
    sums us ⊆ sums vs := by
  induction us with
  | nil => intro x hx; simp [sums] at hx; exact hx ▸ zero_sum_mem _
  | cons a us ih =>
    intro z hz
    have tail := ih (fun x hx => contained x (List.mem_cons_of_mem _ hx))
    rcases List.mem_append.mp hz with h|h
    · exact tail h
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      exact span_closed _ (contained a (by simp)) (tail hb)

private theorem combinations (vs : List (BitVec m)) : (sums vs).length = 2^vs.length := by
  induction vs with
  | nil => rfl
  | cons a vs ih => simp only [sums,List.length_append,List.length_map,List.length_cons,ih,Nat.pow_succ]; omega

private theorem distinct_sums {vs : List (BitVec m)} (h : Independent vs) : (sums vs).Nodup := by
  induction vs with
  | nil => simp [sums]
  | cons a vs ih =>
    have nd := ih h.2
    rw [sums,List.nodup_append]
    refine ⟨nd,List.pairwise_map.mpr (nd.imp (fun ne eq => ne ((BitVec.xor_right_inj a).mp eq))),?_⟩
    intro x hx y hy eq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    apply h.1
    have e : x ^^^ z = a := by rw [eq,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
    exact e ▸ span_closed vs hx hz

private theorem sum_sublist {es : List (Edge v)} {x} (h : x ∈ sums (es.map column)) :
    ∃ cs, cs.Sublist es ∧ edgeBoundary cs = x := by
  induction es generalizing x with
  | nil => obtain rfl := List.mem_singleton.mp h; exact ⟨[],.slnil,rfl⟩
  | cons e es ih =>
    rcases List.mem_append.mp h with h|h
    · obtain ⟨cs,hc,eq⟩ := ih h; exact ⟨cs,.cons _ hc,eq⟩
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      obtain ⟨cs,hc,eq⟩ := ih hz
      exact ⟨e::cs,.cons_cons _ hc,congrArg (column e ^^^ ·) eq⟩

private theorem cycle_of_dependent {es : List (Edge v)} (h : ¬ Independent (es.map column)) : HasCycle es := by
  classical
  induction es with
  | nil => exact False.elim (h trivial)
  | cons e es ih =>
    by_cases tail : Independent (es.map column)
    · have mem : column e ∈ sums (es.map column) := Classical.byContradiction (fun no => h ⟨no,tail⟩)
      obtain ⟨cs,hc,eq⟩ := sum_sublist mem
      exact ⟨e::cs,.cons_cons _ hc,by simp,by
        change column e ^^^ edgeBoundary cs = 0
        rw [eq,BitVec.xor_self]; exact BitVec.eq_of_toNat_eq (by simp)⟩
    · obtain ⟨cs,hc,nz,z⟩ := ih tail
      exact ⟨cs,.cons _ hc,nz,z⟩

theorem cycle_in_small_shore {es : List (Edge v)} (cubic : Cubic es) (s : Fin v → Bool)
    (nontrivial : 2 ≤ order s) (small : cutSize es s ≤ 3) : HasCycle (interior es s) := by
  apply cycle_of_dependent
  intro ind
  have enough := small_cut_internal_edges cubic s nontrivial small
  let vs := (List.finRange v).filter s
  change 2 ≤ vs.length at nontrivial
  change vs.length ≤ (interior es s).length at enough
  cases shape : vs with
  | nil => simp [shape] at nontrivial
  | cons root rest =>
    let basis := rest.map (fun i => Star.bit i ^^^ Star.bit root)
    have unit (i) (hi : s i = true) : Star.bit i ^^^ Star.bit root ∈ sums basis := by
      have hv : i ∈ vs := List.mem_filter.mpr ⟨List.mem_finRange _,hi⟩
      rw [shape] at hv
      rcases List.mem_cons.mp hv with rfl|mem
      · rw [BitVec.xor_self,show (0#v) = (0 : BitVec v) from BitVec.eq_of_toNat_eq (by simp)]
        exact zero_sum_mem basis
      · exact generator_mem (List.mem_map.mpr ⟨i,mem,rfl⟩)
    have inside (e) (he : e ∈ interior es s) : column e ∈ sums basis := by
      obtain ⟨a,b⟩ := e
      obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp he).2
      have eq : (Star.bit a ^^^ Star.bit root) ^^^ (Star.bit b ^^^ Star.bit root) = column (a,b) := by
        calc _ = (Star.bit a ^^^ Star.bit b) ^^^ (Star.bit root ^^^ Star.bit root) := by ac_rfl
             _ = _ := by simp [column]
      exact eq ▸ span_closed basis (unit a ha) (unit b hb)
    have sub := span_monotone (vs := basis) (us := (interior es s).map column)
      (fun _ ht => by obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht; exact inside e he)
    have bound := (distinct_sums ind).length_le_of_subset sub
    rw [combinations,combinations,List.length_map] at bound
    have short : basis.length < (interior es s).length := by
      rw [shape,List.length_cons] at enough
      simp only [basis,List.length_map]; omega
    exact (Nat.not_lt_of_ge bound) (Nat.pow_lt_pow_right (by decide) short)

def CyclicallyFourConnected (es : List (Edge v)) := ∀ s : Fin v → Bool,
    HasCycle (interior es s) → HasCycle (interior es (fun i => !s i)) → 4 ≤ cutSize es s

theorem no_nontrivial_small_cut {es : List (Edge v)} (cubic : Cubic es)
    (conn : CyclicallyFourConnected es) (s : Fin v → Bool) (left : 2 ≤ order s)
    (right : 2 ≤ order fun i => !s i) : 4 ≤ cutSize es s := by
  by_cases large : 4 ≤ cutSize es s
  · exact large
  have same : cutSize es (fun i => !s i) = cutSize es s := by
    have xor : ∀ a b : Bool, ((!a) ^^ (!b)) = (a ^^ b) := by decide
    simp only [cutSize,xor]
  exact conn s (cycle_in_small_shore cubic s left (by omega))
    (cycle_in_small_shore cubic _ right (by omega))

end HomologicalSnark.CubicCuts
