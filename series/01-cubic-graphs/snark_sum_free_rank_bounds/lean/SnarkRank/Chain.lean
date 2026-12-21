import SnarkRank.Blocks
/-! Edge coordinates for a chain of Petersen links with an 18-vertex end.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Bl
abbrev Vec := Pole × List Cell

def trail (b : Bool) (p : Port) : List Cell → Port → Bool
  | [], q => p == q
  | x :: xs, q => block b p x && trail b (out x) xs q

def check (s b : Bool) (n : Nat) (x : Vec) : Bool :=
  x.2.length == n && valid s b x.1 && trail b (L x.1) x.2 (M x.1)

def plus (x y : Vec) : Vec :=
  (x.1 ^^^ y.1, List.zipWith (· ^^^ ·) x.2 y.2)

/-- Here n=k-2. The outgoing coordinates are shared across each
interface by the recursion. For k=2 the terminal test identifies L=M. -/
def graph (s : Bool) (n : Nat) : Model Vec :=
  ⟨plus,fun x => check s false n x, fun x => check s true n x⟩

theorem trail_weak {xs p q} (h : trail true p xs q) : trail false p xs q := by
  induction xs generalizing p with
  | nil => exact h
  | cons a xs ih =>
    simp only [trail,Bool.and_eq_true] at *
    exact ⟨blockWeak _ _ h.1,ih h.2⟩

theorem trail_closed {xs ys : List Cell} {p q u v}
    (len : xs.length = ys.length) (h : trail false p xs u) (g : trail false q ys v) :
    trail false (p ^^^ q) (List.zipWith (· ^^^ ·) xs ys) (u ^^^ v) := by
  induction xs generalizing ys p q with
  | nil => cases ys <;> simp_all [trail]
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      simp only [trail,Bool.and_eq_true,List.zipWith_cons_cons,out_xor] at h g ⊢
      exact ⟨blockClosed _ _ _ _ h.1 g.1,ih (by simpa using len) h.2 g.2⟩

theorem graphRegular (s n) : (graph s n).Regular := by
  constructor
  · change ∀ x, check s true n x → check s false n x
    intro x h
    simp only [check,Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1,(regular s).1 _ h.1.2⟩, trail_weak h.2⟩
  · change ∀ x y, check s false n x → check s false n y → check s false n (plus x y)
    intro x y h g
    simp only [check,Bool.and_eq_true,beq_iff_eq,plus,L_xor,M_xor] at h g ⊢
    exact ⟨⟨by simp [h.1.1,g.1.1],(regular s).2 x.1 y.1 h.1.2 g.1.2⟩,
      trail_closed (h.1.1.trans g.1.1.symm) h.2 g.2⟩

theorem localBound {s n r} : (localModel s).Admits r → (graph s n).Admits r := by
  apply Model.pull _ _ Prod.fst _ _ (by intros; rfl)
  · intro x h
    change check s false n x at h
    simp only [check,Bool.and_eq_true] at h
    exact h.1.2
  · intro x h
    change check s true n x at h
    simp only [check,Bool.and_eq_true] at h
    exact h.1.2

/-- Replace the last B by B, rho B, B. The original last copy remains
in the end vector, the two additional copies terminate the open chain. -/
def lift (x : Vec) : Vec :=
  (x.1,x.2 ++ [lastB x.1,reflect (M x.1) (lastB x.1)])

theorem extend {b p xs q v} (h : trail b p xs q) (g : block b q v) :
    trail b p (xs ++ [v,reflect q v]) q := by
  induction xs generalizing p with
  | nil =>
    have eq : p = q := by simpa [trail] using h
    simp [trail,eq,g,(reflect_ok _ _ _ g).1,(reflect_ok _ _ _ g).2]
  | cons x xs ih =>
    simp only [List.cons_append,trail,Bool.and_eq_true] at h ⊢
    exact ⟨h.1,ih h.2⟩

theorem lift_ok {s b n x} (h : check s b n x) : check s b (n+2) (lift x) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,lift] at h ⊢
  have last := h.1.2
  simp only [valid,Bool.and_eq_true] at last
  exact ⟨⟨by simp [h.1.1],h.1.2⟩,extend h.2 last.2⟩

theorem lift_add {x y : Vec} (len : x.2.length = y.2.length) :
    lift (plus x y) = plus (lift x) (lift y) := by
  simp only [lift,plus,List.zipWith_append len,List.zipWith_cons_cons,List.zipWith_nil_left,
    last_xor,M_xor,reflect_xor]

/-- Lemma 3.2, for every n and either anchor. -/
theorem reflected {s n r} : (graph s (n+2)).Admits r → (graph s n).Admits r := by
  apply Model.pull _ _ lift (fun _ h => lift_ok (s:=s) (b:=false) (n:=n) h)
    (fun _ h => lift_ok (s:=s) (b:=true) (n:=n) h)
  intro x y hx hy
  change check s false n x at hx
  change check s false n y at hy
  simp only [check,Bool.and_eq_true,beq_iff_eq] at hx hy
  exact lift_add (hx.1.1.trans hy.1.1.symm)

theorem propagate (s r) (pos : 0 < r) (up : (localModel s).Admits r)
    (base1 : ∀ t, (graph s 1).Admits t → r ≤ t)
    (base2 : ∀ t, (graph s 2).Admits t → r ≤ t) (n : Nat) (hn : 0 < n) :
    (graph s n).HasRank r := by
  refine ⟨pos, localBound up, ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => exact base1
    | 2 => exact base2
    | n+3 => exact fun t h => ih (n+1) (by omega) (by omega) t (reflected h)
end SnarkRank.Bl
