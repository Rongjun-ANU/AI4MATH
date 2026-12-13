import SnarkRank.Ledger
/-! The original executable census and the checked dense array.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search.Legacy
set_option maxHeartbeats 3000000

private abbrev Table := Array Nat × Array Bool

private def note (p : Table) (z : Nat) : Table :=
  if !p.2[z]! then (p.1.push z, p.2.set! z true) else p

private def sums (xs : List Nat) := xs.flatMap fun a => xs.map (a ^^^ ·)

private def collect (n : Nat) (xs : List Nat) : Table :=
  (sums xs).foldl note (#[], Array.replicate n false)

private def stamp (a : Array Bool) (zs : List Nat) :=
  zs.foldl (fun t z => t.set! z true) a

private theorem loops (n : Nat) (xs : List Nat) :
    Census.forbidden n xs = stamp (Array.replicate n false)
      ((collect n xs).1.toList.flatMap fun t => xs.map (t ^^^ ·)) := by
  simp only [Census.forbidden, List.forIn_pure_yield_eq_foldl, Array.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure, ← apply_ite, stamp, collect, sums, note, List.foldl_flatMap,
    List.foldl_map, Array.foldl_toList]

private def Valid (n : Nat) (p : Table) : Prop :=
  p.2.size = n ∧ ∀ i < n, p.2[i]! = true ↔ i ∈ p.1.toList

private theorem get_set (a : Array Bool) (i j : Nat) (hi : i < a.size) :
    (a.set! j true)[i]! = true ↔ a[i]! = true ∨ i = j := by
  rw [Array.set!_eq_setIfInBounds]
  have h : i < (a.setIfInBounds j true).size := by simpa using hi
  rw [getElem!_pos _ i h, getElem!_pos _ i hi, Array.getElem_setIfInBounds hi]
  by_cases eq : j = i
  · simp [eq]
  · simp [eq, Ne.symm eq]

private theorem note_valid {n : Nat} {p : Table} {z : Nat}
    (hp : Valid n p) (hz : z < n) :
    Valid n (note p z) ∧
      ∀ i, i ∈ (note p z).1.toList ↔ i ∈ p.1.toList ∨ i = z := by
  unfold note
  split
  · constructor
    · refine ⟨by simp [Array.set!_eq_setIfInBounds, hp.1], ?_⟩
      intro i hi
      have h : i < p.2.size := hp.1 ▸ hi
      simpa [hp.2 i hi] using get_set p.2 i z h
    · intro i
      simp
  · next he =>
    refine ⟨hp, fun i => ?_⟩
    have seen : p.2[z]! = true := by simpa using he
    exact ⟨Or.inl, by rintro (h | rfl); exact h; exact (hp.2 _ hz).mp seen⟩

private theorem note_fold {n : Nat} (zs : List Nat)
    (small : ∀ z ∈ zs, z < n) (p : Table) (hp : Valid n p) :
    ∀ i, i ∈ (zs.foldl note p).1.toList ↔ i ∈ p.1.toList ∨ i ∈ zs := by
  induction zs generalizing p with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨hv,he⟩ := note_valid hp (small z List.mem_cons_self)
    intro i
    rw [List.foldl_cons, ih (fun y hy => small y (List.mem_cons_of_mem _ hy)) _ hv,
      he, List.mem_cons, or_assoc]

private theorem collect_mem (d : Nat) (xs : List Nat) (small : ∀ x ∈ xs, x < 2^d) (t : Nat) :
    t ∈ (collect (2^d) xs).1.toList ↔ ∃ a ∈ xs, ∃ b ∈ xs, a ^^^ b = t := by
  have sm : ∀ z ∈ sums xs, z < 2^d := by
    simp only [sums, List.mem_flatMap, List.mem_map]
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact Nat.xor_lt_two_pow (small a ha) (small b hb)
  have empty : Valid (2^d) (#[], Array.replicate (2^d) false) := by
    refine ⟨Array.size_replicate, ?_⟩
    intro i hi
    have h : i < (Array.replicate (2^d) false).size := by simpa using hi
    simp [getElem!_pos (Array.replicate (2^d) false) i h]
  unfold collect
  rw [note_fold _ sm _ empty]
  simp [sums]

private theorem stamp_size (a : Array Bool) (zs : List Nat) :
    (stamp a zs).size = a.size := by
  induction zs generalizing a with
  | nil => rfl
  | cons z zs ih =>
    exact (ih (a.set! z true)).trans Array.size_setIfInBounds

private theorem stamp_get (a : Array Bool) (zs : List Nat) (i : Nat) (hi : i < a.size) :
    (stamp a zs)[i]! = true ↔ a[i]! = true ∨ i ∈ zs := by
  induction zs generalizing a with
  | nil => simp [stamp]
  | cons z zs ih =>
    change (stamp (a.set! z true) zs)[i]! = true ↔ _
    have h : i < (a.set! z true).size := by simpa [Array.set!_eq_setIfInBounds] using hi
    rw [ih _ h, get_set _ _ _ hi, List.mem_cons, or_assoc]

theorem size_forbidden (n : Nat) (xs : List Nat) :
    (Census.forbidden n xs).size = n := by
  rw [loops, stamp_size, Array.size_replicate]

theorem forbidden_iff (d : Nat) (xs : List Nat) (small : ∀ x ∈ xs, x < 2^d)
    (i : Nat) (hi : i < 2^d) :
    (Census.forbidden (2^d) xs)[i]! = true ↔
      ∃ a ∈ xs, ∃ b ∈ xs, ∃ c ∈ xs, a ^^^ b ^^^ c = i := by
  have h : i < (Array.replicate (2^d) false).size := by simpa using hi
  rw [loops, stamp_get _ _ _ h, getElem!_pos (Array.replicate (2^d) false) i h, Array.getElem_replicate]
  simp only [Bool.false_eq_true, false_or, List.mem_flatMap, List.mem_map, collect_mem d xs small]
  constructor
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,c,hc,e⟩
    exact ⟨a,ha,b,hb,c,hc,e⟩
  · rintro ⟨a,ha,b,hb,c,hc,e⟩
    exact ⟨_,⟨a,ha,b,hb,rfl⟩,c,hc,e⟩

theorem forbidden_eq_marks (d : Nat) (xs : List Nat) (small : ∀ x ∈ xs, x < 2^d) :
    Census.forbidden (2^d) xs = Dense.marks d xs := by
  apply Array.ext ((size_forbidden _ xs).trans (Dense.size_marks d xs).symm)
  intro i hi hj
  have h : i < 2^d := by simpa using hj
  rw [← getElem!_pos (Census.forbidden (2^d) xs) i hi, ← getElem!_pos (Dense.marks d xs) i hj, Bool.eq_iff_iff,
    forbidden_iff d xs small i h, Dense.mark_iff d xs small i h]

theorem forbidden_size (d : Nat) (xs : List Nat) (small : ∀ x ∈ xs, x < 2^d) :
    (Census.forbidden (2^d) xs).size = 2^d := by
  rw [forbidden_eq_marks d xs small, Dense.size_marks]

private theorem fold_count (xs : List Bool) (j : Nat) :
    xs.foldl (fun i b => if b then i else i+1) j = j + (xs.filter (!·)).length := by
  induction xs generalizing j with
  | nil => simp
  | cons b xs ih =>
    cases b <;> simp [ih, Nat.add_comm, Nat.add_left_comm]

theorem false_count (d : Nat) (bad : Array Bool) (size : bad.size = 2^d)
    (zero : bad[0]! = false) :
    bad.foldl (fun i b => if b then i else i+1) 0 - 1 = (available d bad).length := by
  have indexed : bad.toList = (List.range (2^d)).map (fun i => bad[i]!) := by
    apply List.ext_getElem
    · simp [size]
    intro i hi hj
    have h : i < bad.size := by simpa using hi
    simp [getElem!_pos bad i h]
  rw [← Array.foldl_toList, indexed, fold_count, Nat.zero_add, List.filter_map, List.length_map]
  unfold available
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos d))
  rw [eq, List.range_succ_eq_map]
  simp [zero, Function.comp_def, List.filter_map]

theorem forbidden_count (d : Nat) (xs : List Nat) (small : ∀ x ∈ xs, x < 2^d)
    (zero : (Dense.marks d xs)[0]! = false) :
    (Census.forbidden (2^d) xs).foldl (fun i b => if b then i else i+1) 0 - 1 =
      (available d (Dense.marks d xs)).length := by
  rw [forbidden_eq_marks d xs small]
  exact false_count d _ (Dense.size_marks d xs) zero

end SnarkRank.Search.Legacy
