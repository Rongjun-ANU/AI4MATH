import Std
/-! Dense forbidden sets for the exact census.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/
namespace SnarkRank.Dense

/-- Enumerate each pair sum once, allowing repeated summands. -/
def pairs (xs : List Nat) : List Nat :=
  (Std.HashSet.ofList (xs.flatMap fun x => xs.map (x ^^^ ·))).toList

theorem mem_pairs (xs : List Nat) (p : Nat) :
    p ∈ pairs xs ↔ ∃ a ∈ xs, ∃ b ∈ xs, a ^^^ b = p := by
  simp only [pairs, Std.HashSet.mem_toList, Std.HashSet.mem_ofList,
    List.contains_iff_mem, List.mem_flatMap, List.mem_map]

/-- Mark each p XOR c directly in the accumulator, without storing the triples. -/
def marks (d : Nat) (xs : List Nat) : Array Bool :=
  (pairs xs).foldl (fun acc p =>
    xs.foldl (fun a c => a.setIfInBounds (p ^^^ c) true) acc) (Array.replicate (2^d) false)

private def markAll (a : Array Bool) (zs : List Nat) :=
  zs.foldl (fun t z => t.setIfInBounds z true) a

private theorem flatten (d : Nat) (xs : List Nat) :
    marks d xs = markAll (Array.replicate (2^d) false)
      ((pairs xs).flatMap fun p => xs.map (p ^^^ ·)) := by
  simp only [marks, markAll, List.foldl_flatMap, List.foldl_map]

private theorem size_all (a : Array Bool) (zs : List Nat) :
    (markAll a zs).size = a.size := by
  induction zs generalizing a with
  | nil => rfl
  | cons z zs ih =>
    exact (ih (a.setIfInBounds z true)).trans Array.size_setIfInBounds

@[simp] theorem size_marks (d : Nat) (xs : List Nat) : (marks d xs).size = 2^d := by
  rw [flatten, size_all, Array.size_replicate]

private theorem marked (a : Array Bool) (zs : List Nat) (i : Nat) (hi : i < a.size) :
    (markAll a zs)[i]! = true ↔ a[i]! = true ∨ i ∈ zs := by
  induction zs generalizing a with
  | nil => simp [markAll]
  | cons z zs ih =>
    change (markAll (a.setIfInBounds z true) zs)[i]! = true ↔ _
    have h : i < (a.setIfInBounds z true).size := by simpa using hi
    rw [ih _ h, getElem!_pos (a.setIfInBounds z true) i h, getElem!_pos a i hi,
      Array.getElem_setIfInBounds hi]
    by_cases eq : z = i
    · simp [eq]
    · simp [eq, Ne.symm eq]

/-- With bounded input the table contains every triple sum. -/
theorem markSome_iff (d : Nat) (xs : List Nat) (bounds : ∀ x ∈ xs, x < 2^d) (z : Nat) :
    (marks d xs)[z]? = some true ↔ ∃ a ∈ xs, ∃ b ∈ xs, ∃ c ∈ xs, a ^^^ b ^^^ c = z := by
  by_cases hz : z < 2^d
  case neg =>
    rw [Array.getElem?_eq_none (by simpa using Nat.le_of_not_gt hz)]
    refine ⟨by simp, ?_⟩
    rintro ⟨a,ha,b,hb,c,hc,rfl⟩
    exact (hz (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (bounds a ha) (bounds b hb))
      (bounds c hc))).elim
  have hm : z < (marks d xs).size := by simpa using hz
  have h : z < (Array.replicate (2^d) false).size := by simpa using hz
  rw [getElem?_pos (marks d xs) z hm, Option.some.injEq, ← getElem!_pos (marks d xs) z hm,
    flatten, marked _ _ _ h, getElem!_pos (Array.replicate (2^d) false) z h,
    Array.getElem_replicate]
  simp only [Bool.false_eq_true, false_or, List.mem_flatMap, List.mem_map, mem_pairs]
  constructor
  · rintro ⟨p,⟨a,ha,b,hb,rfl⟩,c,hc,he⟩
    exact ⟨a,ha,b,hb,c,hc,he⟩
  · rintro ⟨a,ha,b,hb,c,hc,he⟩
    exact ⟨_,⟨a,ha,b,hb,rfl⟩,c,hc,he⟩

theorem mark_iff (d : Nat) (xs : List Nat) (bounds : ∀ x ∈ xs, x < 2^d)
    (z : Nat) (hz : z < 2^d) :
    (marks d xs)[z]! = true ↔ ∃ a ∈ xs, ∃ b ∈ xs, ∃ c ∈ xs, a ^^^ b ^^^ c = z := by
  have h : z < (marks d xs).size := by simpa using hz
  rw [← markSome_iff d xs bounds z, getElem?_pos (marks d xs) z h,
    getElem!_pos (marks d xs) z h, Option.some.injEq]

end SnarkRank.Dense
