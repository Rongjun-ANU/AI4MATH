import SnarkRank.Engine
/-! Linear columns and decomposition by the next high bit.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search

theorem xorZero {a b : Nat} : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have e := congrArg (fun x => x ^^^ b) h
    simpa [Nat.xor_assoc] using e
  · rintro rfl; simp

theorem cancel (a b c : Nat) : (a ^^^ b) ^^^ (a ^^^ c) = b ^^^ c := by
  rw [show a ^^^ b ^^^ (a ^^^ c) = a ^^^ a ^^^ (b ^^^ c) by ac_rfl]
  simp

theorem Linear.zero {g} (lin : Linear g) : g 0 = 0 := by
  simpa using lin 0 0

theorem linearAct (cs : Code) : Linear (act cs) := by
  intro a b
  induction cs with
  | nil => simp [act]
  | cons p cs ih =>
    rcases p with ⟨i,x⟩
    simp only [act,Nat.testBit_xor,ih]
    cases a.testBit i <;> cases b.testBit i <;> simp
    all_goals first | ac_rfl | exact (cancel _ _ _).symm

theorem boundedAct {cs : Code} {r} (ok : ∀ p ∈ cs, p.2 < 2^r) :
    Bounded (act cs) r := by
  intro x
  induction cs with
  | nil => exact Nat.two_pow_pos _
  | cons p cs ih =>
    rcases p with ⟨i,v⟩
    rw [act]
    apply Nat.xor_lt_two_pow _ (ih (fun q h => ok q (List.mem_cons_of_mem _ h)))
    split
    · exact ok (i,v) (by simp)
    · exact Nat.two_pow_pos _

theorem low_succ {x i : Nat} (hx : x < 2^i) : x < 2^(i+1) := by
  rw [Nat.pow_succ]; omega

theorem nextPower (i : Nat) : 2^i < 2^(i+1) := by
  have := Nat.two_pow_pos i
  rw [Nat.pow_succ]; omega

theorem splitBit {x i : Nat} (hx : x < 2^(i+1)) :
    x < 2^i ∨ ∃ y, y < 2^i ∧ x = 2^i ^^^ y := by
  by_cases lt : x < 2^i
  · exact .inl lt
  have t := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt lt) hx
  refine .inr ⟨2^i ^^^ x,?_,by simp [← Nat.xor_assoc]⟩
  apply Nat.lt_of_not_ge
  intro h
  have e := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h
    (Nat.xor_lt_two_pow (nextPower i) hx)
  simp [Nat.testBit_two_pow_self,t] at e

theorem onPowers {f g : Nat → Nat} (lf : Linear f) (lg : Linear g)
    (n : Nat) (same : ∀ i, i < n → f (2^i) = g (2^i)) :
    ∀ x, x < 2^n → f x = g x := by
  induction n with
  | zero =>
    intro x hx
    rw [show x = 0 by simp at hx; omega,lf.zero,lg.zero]
  | succ n ih =>
    have h := ih (fun j hj => same j (by omega))
    intro x hx
    rcases splitBit hx with e|⟨y,hy,rfl⟩
    · exact h _ e
    · rw [lf,lg,same n (by omega),h _ hy]

theorem comparison {d g f} (hg : Linear g) (hf : Linear f) (h : Same d g f)
    {x y} (hx : x < 2^d) (hy : y < 2^d) :
    g x = g y ↔ f x = f y := by
  simpa only [hg x y,hf x y,xorZero] using h _ (Nat.xor_lt_two_pow hx hy)

theorem transferBound {d n g f} (hg : Linear g) (hf : Linear f)
    (h : Same d g f) (xs : List Nat) (small : ∀ x ∈ xs, x < 2^d)
    (nd : (xs.map f).Nodup) (b : ∀ x, x < 2^d → g x < n) :
    xs.length ≤ n := by
  have nd' : (xs.map g).Nodup := by
    apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp nd).imp_of_mem
    intro x y hx hy ne eq
    exact ne ((comparison hg hf h (small x hx) (small y hy)).mp eq)
  have sub : xs.map g ⊆ List.range n := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact List.mem_range.mpr (b _ (small _ hx))
  simpa using nd'.length_le_of_subset sub

theorem sizeBound {d r g f} (hg : Linear g) (hf : Linear f)
    (h : Same d g f) (xs : List Nat) (small : ∀ x ∈ xs, x < 2^d)
    (b : ∀ x, x < 2^d → g x < 2^r) :
    (images xs f).length ≤ 2^r := by
  classical
  let ys := images xs f
  have nd : ys.Nodup := by
    unfold ys images unique
    exact List.Pairwise.imp (fun h => beq_eq_false_iff_ne.mp h) Std.HashSet.distinct_toList
  have ex (y : Nat) (hy : y ∈ ys) : ∃ x ∈ xs, f x = y := by
    simpa only [ys,images,unique,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,
      List.contains_iff_mem,List.mem_map] using hy
  let choose := fun y => if hy : y ∈ ys then Classical.choose (ex y hy) else 0
  have good (y) (hy : y ∈ ys) : choose y ∈ xs ∧ f (choose y) = y := by
    unfold choose
    rw [dite_eq_left hy]
    exact Classical.choose_spec (ex y hy)
  have ns : ((ys.map choose).map f).Nodup := by
    rw [List.map_map,show ys.map (f ∘ choose) = ys from
      (List.map_congr_left (g:=id) (fun y hy => (good y hy).2)).trans (List.map_id _)]
    exact nd
  have hs : ∀ x ∈ ys.map choose, x < 2^d := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact small _ (good _ hy).1
  simpa using transferBound hg hf h (ys.map choose) hs ns b

end SnarkRank.Search
