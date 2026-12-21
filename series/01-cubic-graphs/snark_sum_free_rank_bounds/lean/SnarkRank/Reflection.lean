import SnarkRank.Chain
/-! Lemma 3.2. The local substitution works at each position and
adds an even number of selected edges on every cycle.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Bl

def expand (p : Port) : Nat → List Cell → List Cell
  | _, [] => []
  | 0, x::xs => x :: reflect p x :: x :: xs
  | j+1, x::xs => x :: expand (out x) j xs

theorem expanded {p q b xs j} (h : trail b p xs q) (hj : j < xs.length) :
    trail b p (expand p j xs) q ∧ (expand p j xs).length = xs.length+2 := by
  induction xs generalizing p j with
  | nil => simp at hj
  | cons x xs ih =>
    simp only [trail,Bool.and_eq_true] at h
    cases j with
    | zero => simp [expand,trail,h.1,h.2,(reflect_ok _ _ _ h.1).1,(reflect_ok _ _ _ h.1).2]
    | succ i =>
      obtain ⟨t,l⟩ := ih h.2 (by simpa using hj)
      simp [expand,trail,h.1,t,l]

theorem expand_add {xs ys : List Cell} (p q : Port) (j : Nat) (h : xs.length = ys.length) :
    expand (p ^^^ q) j (List.zipWith (· ^^^ ·) xs ys) =
      List.zipWith (· ^^^ ·) (expand p j xs) (expand q j ys) := by
  induction xs generalizing j p q ys with
  | nil => simp [expand]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      cases j with
      | zero => simp [expand,reflect_xor]
      | succ i => simp [expand,out_xor,ih _ _ _ (by simpa using h : xs.length = ys.length)]

def weight (xs : List Cell) := (xs.map fun x => x.cpop.toNat).sum

theorem added_even (p : Port) (x : Cell) (h : block false p x) :
    (x.cpop.toNat + (reflect p x).cpop.toNat)%2 = 0 := by
  decide +revert +kernel

theorem weight_preserved {p q xs j} (h : trail false p xs q) (hj : j < xs.length) :
    weight (expand p j xs) % 2 = weight xs % 2 := by
  induction xs generalizing p j with
  | nil => simp at hj
  | cons x xs ih =>
    simp only [trail,Bool.and_eq_true] at h
    cases j with
    | zero =>
      have e := added_even _ _ h.1
      simp only [weight,expand,List.map_cons,List.sum_cons]
      omega
    | succ i =>
      have e := ih h.2 (by simpa using hj : i < xs.length)
      simp only [weight,expand,List.map_cons,List.sum_cons] at e ⊢
      omega

/-- The terminal copy is represented separately in Vec. The two new
cells preceding it are exactly those appended by lift. -/
theorem end_weight {s n x} (h : check s false n x) :
    weight (lift x).2 % 2 = weight x.2 % 2 := by
  simp only [check,valid,Bool.and_eq_true] at h
  have e := added_even _ _ h.1.2.2
  simp only [weight,lift,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
    List.map_nil,List.sum_nil]
  omega
end SnarkRank.Bl
