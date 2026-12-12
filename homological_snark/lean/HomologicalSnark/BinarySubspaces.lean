import HomologicalSnark.LowRank

/-! Enumeration of binary subspaces by adding independent generators.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.BinarySubspaces

set_option maxRecDepth 12000

abbrev V := BitVec 9
abbrev Code := BitVec 512

/-- All linear combinations of a list of binary vectors. -/
def sums {m : Nat} : List (BitVec m) → List (BitVec m)
  | [] => [0]
  | v :: vs => let s := sums vs; s ++ s.map (v ^^^ ·)

def Independent {m : Nat} : List (BitVec m) → Prop
  | [] => True
  | v :: vs => v ∉ sums vs ∧ Independent vs

private theorem zero_mem (vs : List (BitVec m)) : 0 ∈ sums vs := by
  induction vs with
  | nil => simp [sums]
  | cons a vs ih => exact List.mem_append_left _ ih

private theorem head_mem (a : BitVec m) (vs : List (BitVec m)) : a ∈ sums (a :: vs) := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨0, zero_mem _, by simp⟩

def has (s : Code) (a : V) := s.getLsbD a.toNat

def mask : List V → Code
  | [] => 0
  | a :: xs => BitVec.twoPow 512 a.toNat ||| mask xs

theorem has_mask (xs : List V) (a : V) : has (mask xs) a = true ↔ a ∈ xs := by
  induction xs with
  | nil => simp [mask, has]
  | cons b xs ih =>
    have bound : b.toNat < 512 := b.isLt
    simp only [mask, has, BitVec.getLsbD_or, BitVec.getLsbD_twoPow, bound, decide_true,
      Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    exact or_congr ⟨fun h => (BitVec.eq_of_toNat_eq h).symm, fun h => congrArg BitVec.toNat h.symm⟩ ih

private theorem code_ext {s t : Code} (h : ∀ a : V, has s a = true ↔ has t a = true) : s = t := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact Bool.eq_iff_iff.mpr (h (BitVec.ofFin ⟨i,hi⟩))

def points (pool : Code) := (vectors 9).filter (has pool)

private theorem mem_points (pool : Code) (a : V) : a ∈ points pool ↔ has pool a = true := by
  simp [points, mem_vectors]

def members (pool s : Code) := (points pool).filter (has s)

private theorem mem_members (pool s : Code) (a : V) :
    a ∈ members pool s ↔ has pool a = true ∧ has s a = true := by
  simp [members, mem_points]

/-- A child contains the old subspace and its translate by one new generator. -/
def children (pool s : Code) : List Code :=
  let xs := members pool s
  (points pool).filterMap fun a =>
    if !has s a && xs.all (fun x => has pool (a ^^^ x)) then
      some (s ||| mask (xs.map (a ^^^ ·))) else none

def layer (pool : Code) : Nat → List Code
  | 0 => [mask [0]]
  | d+1 => ((layer pool d).flatMap (children pool)).eraseDups

/-- Binary characteristic vectors are canonical names for subspaces.
Dimension d means there is an independent generating list of length d. -/
def IsSubspaceOfDim (pool s : Code) (d : Nat) : Prop :=
  ∃ vs : List V, vs.length = d ∧ Independent vs ∧
    (∀ x ∈ sums vs, has pool x = true) ∧ s = mask (sums vs)

private theorem child_mask (pool : Code) (a : V) (vs : List V)
    (ok : ∀ x ∈ sums vs, has pool x = true) :
    mask (sums vs) ||| mask ((members pool (mask (sums vs))).map (a ^^^ ·)) =
      mask (sums (a :: vs)) := by
  apply code_ext
  intro x
  have hx : ∀ z, z ∈ members pool (mask (sums vs)) ↔ z ∈ sums vs := by
    intro z
    rw [mem_members, has_mask]
    exact ⟨And.right, fun h => ⟨ok _ h, h⟩⟩
  rw [has, BitVec.getLsbD_or, Bool.or_eq_true]
  change (has (mask (sums vs)) x = true ∨ has (mask _) x = true) ↔ _
  simp only [has_mask, sums, List.mem_append, List.mem_map, hx]

theorem mem_layer (pool : Code) (zero : has pool 0 = true) (d : Nat) (s : Code) :
    s ∈ layer pool d ↔ IsSubspaceOfDim pool s d := by
  induction d generalizing s with
  | zero =>
    constructor
    · intro h
      have hs : s = mask [0] := List.mem_singleton.mp h
      exact ⟨[],rfl, trivial, fun x hx => (List.mem_singleton.mp hx) ▸ zero, hs⟩
    · rintro ⟨vs,len,_,_,rfl⟩
      have := List.length_eq_zero_iff.mp len
      subst vs
      simp [layer, sums]
  | succ d ih =>
    simp only [layer, List.mem_eraseDups, List.mem_flatMap, children, List.mem_filterMap]
    constructor
    · rintro ⟨old,hold,a,ha,hchild⟩
      obtain ⟨vs,len,ind,ok,rfl⟩ := (ih old).mp hold
      split at hchild
      next h =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨unseen,all⟩ := h
        have indep : a ∉ sums vs := fun mem => by
          have := (has_mask (sums vs) a).mpr mem
          simp [this] at unseen
        have allok : ∀ x ∈ sums (a :: vs), has pool x = true := by
          intro x hx
          rcases List.mem_append.mp hx with old | added
          · exact ok _ old
          · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp added
            exact List.all_eq_true.mp all v ((mem_members _ _ _).mpr ⟨ok _ hv, (has_mask _ _).mpr hv⟩)
        exact ⟨a :: vs, by simp [len], ⟨indep,ind⟩, allok,
          (Option.some.inj hchild).symm.trans (child_mask _ _ _ ok)⟩
      next => contradiction
    · rintro ⟨vs,len,ind,ok,rfl⟩
      cases vs with
      | nil => simp at len
      | cons a vs =>
        have tail : ∀ x ∈ sums vs, has pool x = true := fun x hx => ok x (List.mem_append_left _ hx)
        refine ⟨mask (sums vs), (ih _).mpr ⟨vs, by simpa using len, ind.2, tail, rfl⟩,
          a, (mem_points _ _).mpr (ok a (head_mem a vs)), ?_⟩
        have unseen : has (mask (sums vs)) a = false :=
          Bool.eq_false_iff.mpr (fun h => ind.1 ((has_mask _ _).mp h))
        have all : (members pool (mask (sums vs))).all (fun x => has pool (a ^^^ x)) = true := by
          apply List.all_eq_true.mpr
          intro v hv
          have mem := (has_mask _ _).mp ((mem_members _ _ _).mp hv).2
          exact ok _ (List.mem_append_right _ (List.mem_map.mpr ⟨v,mem,rfl⟩))
        simp [unseen, all, child_mask pool a vs tail]

end HomologicalSnark.BinarySubspaces
