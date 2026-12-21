-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import SnarkCovers.Core

/-!
The number of unrealised masks has order k times the kth Fibonacci number.
We determinise the seven pair types, keeping exactly the set of types that a
given prefix can reach. Each input letter allows a stay or a jump. The table
is checked against Four.branch and the count is related directly to Four.count.
-/
namespace SnarkCovers.Deficit
open Four Q

inductive State where
  | s0 | s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8 | s9 | s10 | s11 | s12 | s13 | s14 | s15 | s16 | s17 | s18 | s19 | s20 | s21 | s22 | s23
  deriving DecidableEq
open State

def types : State → List Q
  | s0 => [ab]
  | s1 => [ca]
  | s2 => [bc]
  | s3 => [bc, cc]
  | s4 => [ab, ac]
  | s5 => [ab, cb]
  | s6 => [ca, cc]
  | s7 => [ab, ac, bc, cb]
  | s8 => [ca, cb, cc]
  | s9 => [ba, ca]
  | s10 => [bc, cb, cc]
  | s11 => [ac, ca, cc]
  | s12 => [ba, bc]
  | s13 => [ac, bc, cc]
  | s14 => [ab, ac, ca, cb]
  | s15 => [ab, ac, ba, ca, cb, cc]
  | s16 => [ba, bc, ca, cb, cc]
  | s17 => [ab, ac, ba, bc, ca, cb]
  | s18 => [ab, ac, bc, cb, cc]
  | s19 => [ac, ba, bc, ca, cc]
  | s20 => [ab, ac, ca, cb, cc]
  | s21 => [ab, ac, ba, bc, cb, cc]
  | s22 => [ac, ba, bc, ca, cb, cc]
  | s23 => [ab, ac, ba, bc, ca, cb, cc]

def jump : State → Bool → State
  | s0 => fun d => if d then s1 else s2
  | s1 => fun d => if d then s3 else s4
  | s2 => fun d => if d then s5 else s6
  | s3 => fun d => if d then s7 else s8
  | s4 => fun d => if d then s9 else s10
  | s5 => fun d => if d then s11 else s12
  | s6 => fun d => if d then s13 else s14
  | s7 => fun d => if d then s15 else s16
  | s8 => fun d => if d then s13 else s17
  | s9 => fun d => if d then s10 else s4
  | s10 => fun d => if d then s18 else s16
  | s11 => fun d => if d then s19 else s20
  | s12 => fun d => if d then s5 else s11
  | s13 => fun d => if d then s17 else s8
  | s14 => fun d => if d then s19 else s21
  | s15 => fun d => if d then s22 else s23
  | s16 => fun d => if d then s18 else s23
  | s17 => fun d => if d then s23 else s23
  | s18 => fun d => if d then s23 else s16
  | s19 => fun d => if d then s23 else s20
  | s20 => fun d => if d then s19 else s23
  | s21 => fun d => if d then s23 else s22
  | s22 => fun d => if d then s23 else s23
  | s23 => fun d => if d then s23 else s23

private def pair (d : Bool) (q : Q) := [(branch q d).1, (branch q d).2]

set_option maxHeartbeats 2000000 in
private theorem transitions : ∀ (s : State) (d : Bool) (q : Q),
    q ∈ types (jump s d) ↔ q ∈ (types s).flatMap (pair d) := by
  intro s d q
  cases s <;> cases d <;> cases q <;> decide +kernel

def rejects (s : State) (w m : List Bool) : Bool :=
  !((types s).any fun q => accepts q w m)

theorem active (s : State) (d : Bool) (w m : List Bool) :
    rejects s (d :: w) (true :: m) = rejects (jump s d) w m := by
  have eq : ((types (jump s d)).any fun q => accepts q w m) =
      (((types s).flatMap (pair d)).any fun q => accepts q w m) := by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    simp only [transitions s d]
  unfold rejects
  rw [eq, List.any_flatMap]
  simp [pair, accepts]

theorem inactive (s : State) (d : Bool) (w m : List Bool) :
    rejects s (d :: w) (false :: m) = rejects s w m := by
  simp [rejects, accepts]

private def miss (s : State) (w : List Bool) :=
  (masks w.length).countP (rejects s w)

private theorem step (s : State) (d : Bool) (w : List Bool) :
    miss s (d :: w) = miss s w + miss (jump s d) w := by
  simp only [miss, List.length_cons, masks, List.countP_append, List.countP_map,
    Function.comp_def, active, inactive]

private theorem initial (w : List Bool) :
    miss s0 w = 2^w.length - Four.count .ab w := by
  have len (n : Nat) : (masks n).length = 2^n := by
    induction n with
    | zero => rfl
    | succ m ih => simp [masks, ih, Nat.pow_succ, Nat.mul_two]
  have e := List.length_eq_countP_add_countP (accepts ab w) (l := masks w.length)
  rw [len] at e
  have eq : rejects s0 w = fun a => !(accepts ab w a) := by
    funext a
    simp [rejects, types]
  simp [miss, eq, Four.count, e]

/-- Ordinary Fibonacci numbers, starting at zero. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib n + fib (n+1)

private theorem fib_step (n : Nat) : fib (n+2) = fib n + fib (n+1) := by rw [fib]

private theorem fib_inc (n : Nat) : fib n ≤ fib (n+1) := by
  cases n with
  | zero => decide
  | succ m =>
    change fib (m+1) ≤ fib (m+2)
    rw [fib_step]
    omega

private theorem dead (w : List Bool) :
    miss s15 w = 0 ∧ miss s17 w = 0 ∧ miss s21 w = 0 ∧
    miss s22 w = 0 ∧ miss s23 w = 0 := by
  induction w with
  | nil => decide +kernel
  | cons d w ih =>
    obtain ⟨a,b,c,e,f⟩ := ih
    cases d <;> simp [step, jump, a,b,c,e,f]

-- A pair of states with one internal arrow per letter. At most one
-- coordinate grows, so we control both the maximum and the sum.
private def Small (n x y : Nat) :=
  x ≤ fib (n+2) ∧ y ≤ fib (n+2) ∧ x + y ≤ fib (n+3)

private theorem small_step {n x y : Nat} (h : Small n x y) :
    Small (n+1) (x+y) y ∧ Small (n+1) x (y+x) := by
  unfold Small at *
  have i := fib_step (n+1)
  have j := fib_step (n+2)
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

private theorem bottom (w : List Bool) :
    Small w.length (miss s8 w) (miss s13 w) ∧
    Small w.length (miss s16 w) (miss s18 w) ∧
    Small w.length (miss s19 w) (miss s20 w) := by
  induction w with
  | nil => unfold Small; decide +kernel
  | cons d w ih =>
    obtain ⟨a,b,c⟩ := ih
    obtain ⟨_,u,_,_,v⟩ := dead w
    cases d <;> simp only [List.length_cons, step, jump, Bool.false_eq_true,
      ↓reduceIte, u,v, Nat.add_zero]
    · exact ⟨(small_step a).2, (small_step b).2, (small_step c).1⟩
    · exact ⟨(small_step a).1, (small_step b).1, (small_step c).2⟩

private theorem middle (w : List Bool) :
    miss s7 w ≤ fib (w.length+3) ∧ miss s14 w ≤ fib (w.length+3) ∧
    miss s10 w ≤ fib (w.length+3) ∧ miss s11 w ≤ fib (w.length+3) ∧
    miss s3 w ≤ fib (w.length+4) ∧ miss s6 w ≤ fib (w.length+4) := by
  induction w with
  | nil => decide +kernel
  | cons d w ih =>
    have b := bottom w
    unfold Small at b
    have z := dead w
    have h := fib_step (w.length+2)
    have i := fib_step (w.length+3)
    have j := fib_inc (w.length+2)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    cases d <;> simp only [List.length_cons, step, jump, Bool.false_eq_true, ↓reduceIte,
      Nat.add_assoc, Nat.reduceAdd] <;>
      omega

-- A second such pair can escape into a state already bounded in 'middle'.
-- The additive term at each step costs one extra factor of the length.
private def Large (n x y : Nat) :=
  x ≤ (n+1)*fib (n+2) ∧ y ≤ (n+1)*fib (n+2) ∧ x+y ≤ (n+1)*fib (n+3)

private theorem large_step {n x y c : Nat} (a : Large n x y) (b : c ≤ fib (n+3)) :
    Large (n+1) (x+y) (y+c) ∧ Large (n+1) (x+c) (y+x) := by
  unfold Large at *
  have i : (n+2)*fib (n+3) = (n+1)*fib (n+3) + fib (n+3) := by
    rw [Nat.succ_mul]
  have j : (n+2)*fib (n+4) =
      (n+1)*fib (n+2) + (n+1)*fib (n+3) + fib (n+4) := by
    rw [Nat.succ_mul, fib_step (n+2), Nat.mul_add]
  have k := Nat.mul_le_mul_left (n+1) (fib_inc (n+2))
  have p := fib_inc (n+3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

private theorem top (w : List Bool) :
    Large w.length (miss s4 w) (miss s9 w) ∧
    Large w.length (miss s5 w) (miss s12 w) := by
  induction w with
  | nil => unfold Large; decide +kernel
  | cons d w ih =>
    obtain ⟨_,_,a,b,_,_⟩ := middle w
    cases d <;> simp only [List.length_cons, step, jump, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨(large_step ih.1 a).2, (large_step ih.2 b).1⟩
    · exact ⟨(large_step ih.1 a).1, (large_step ih.2 b).2⟩

private theorem advance {m n x y : Nat}
    (a : x ≤ (m+1)*fib (n+1)) (b : y ≤ (m+1)*fib n) :
    x+y ≤ (m+2)*fib (n+2) := by
  rw [fib_step, Nat.succ_mul, Nat.mul_add]
  omega

private theorem before (w : List Bool) :
    miss s1 w ≤ (w.length+1)*fib (w.length+5) ∧
    miss s2 w ≤ (w.length+1)*fib (w.length+5) := by
  induction w with
  | nil => decide +kernel
  | cons d w ih =>
    have a := top w
    unfold Large at a
    have b := middle w
    have i := Nat.mul_le_mul_left (w.length+1) (fib_inc (w.length+2))
    have j := Nat.mul_le_mul_left (w.length+1) (fib_inc (w.length+3))
    have l : fib (w.length+4) ≤ (w.length+1)*fib (w.length+4) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos w.length)
    simp only [Nat.add_assoc, Nat.reduceAdd] at i j
    rw [List.length_cons, step, step]
    exact ⟨advance (n := w.length+4) ih.1 (by cases d <;> simp [jump] <;> omega),
           advance (n := w.length+4) ih.2 (by cases d <;> simp [jump] <;> omega)⟩

theorem upper (w : List Bool) :
    2^w.length - Four.count .ab w ≤ (w.length+1)*fib (w.length+6) := by
  rw [← initial]
  induction w with
  | nil => decide +kernel
  | cons d w ih =>
    rw [List.length_cons, step]
    apply advance (n := w.length+5) ih
    cases d
    · exact (before w).2
    · exact (before w).1

theorem upper_fib (w : List Bool) :
    2^w.length - Four.count .ab w ≤ 13*(w.length+1)*fib (w.length+1) := by
  have shift (n : Nat) : fib (n+6) ≤ 13 * fib (n+1) := by
    have a := fib_inc n
    have b := fib_step n
    have c := fib_step (n+1)
    have d := fib_step (n+2)
    have e := fib_step (n+3)
    have f := fib_step (n+4)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega
  rw [Nat.mul_comm 13, Nat.mul_assoc]
  exact Nat.le_trans (upper w) (Nat.mul_le_mul_left _ (shift w.length))

/-- Alternating signs starting with the positive sign. -/
def alt : Nat → List Bool
  | 0 => []
  | 1 => [true]
  | n+2 => true :: false :: alt n

theorem alt_length (n : Nat) : (alt n).length = n := by
  induction n using alt.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 n ih => rw [alt, List.length_cons, List.length_cons, ih]

-- In a pair of alternating steps, states 16 and 18 propagate two
-- consecutive Fibonacci numbers. State 10 contributes their sum to
-- the earlier block (states 4 and 9), once per pair of steps.
private theorem gain {n p x y z u v : Nat}
    (a : p * fib (n+2) ≤ 2*x) (b : p * fib (n+1) ≤ 2*y)
    (c : fib (n+3) ≤ z) (d : fib (n+2) ≤ u) (e : fib (n+1) ≤ v) :
    (p+1)*fib (n+4) ≤ 2*(x+z+(y+x)) ∧
    (p+1)*fib (n+3) ≤ 2*(y+x+(z+u)) ∧
    fib (n+5) ≤ z+u+(v+u) ∧ fib (n+4) ≤ u+(v+u) ∧ fib (n+3) ≤ v+u := by
  have i : fib (n+3) = fib (n+1) + fib (n+2) := fib_step (n+1)
  have j : fib (n+4) = fib (n+2) + fib (n+3) := fib_step (n+2)
  have k : fib (n+5) = fib (n+3) + fib (n+4) := fib_step (n+3)
  simp only [Nat.succ_mul p, k, j, i, Nat.mul_add p]
  omega

private theorem alternating (m : Nat) :
    let w := alt (2*m+1)
    (m+1)*fib (2*m+2) ≤ 2*miss s4 w ∧
    (m+1)*fib (2*m+1) ≤ 2*miss s9 w ∧
    fib (2*m+3) ≤ miss s10 w ∧ fib (2*m+2) ≤ miss s16 w ∧
    fib (2*m+1) ≤ miss s18 w := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    obtain ⟨a,b,c,d,e⟩ := ih
    have g := gain (n := 2*m) a b c d e
    have z := (dead (alt (2*m+1))).2.2.2.2
    dsimp only
    rw [show 2*(m+1)+1 = 2*m+1+2 by omega, alt]
    simp only [step, jump, Bool.false_eq_true, ↓reduceIte, z, Nat.add_zero]
    exact g

private theorem start_le (w : List Bool) :
    miss s4 w ≤ miss s0 (true :: false :: w) := by
  simp only [step, jump, Bool.false_eq_true, ↓reduceIte]
  omega

private theorem scale (m : Nat) :
    (2*m+3)*fib (2*m+4) ≤ 9*((m+1)*fib (2*m+2)) := by
  have a : 2*m+3 ≤ 3*(m+1) := by omega
  have b : fib (2*m+4) ≤ 3*fib (2*m+2) := by
    have i : fib (2*m+4) = fib (2*m+2) + fib (2*m+3) := fib_step (2*m+2)
    have j : fib (2*m+3) = fib (2*m+1) + fib (2*m+2) := fib_step (2*m+1)
    have k : fib (2*m+1) ≤ fib (2*m+2) := fib_inc (2*m+1)
    omega
  have c := Nat.mul_le_mul a b
  rw [Nat.mul_mul_mul_comm] at c
  exact c

theorem lower (n : Nat) (hn : n % 2 = 1) (hk : 5 ≤ n) :
    n * fib (n+1) ≤ 18 * (2^n - Four.count .ab (alt n)) := by
  have eq : 2^n - Four.count .ab (alt n) = miss s0 (alt n) := by
    rw [initial, alt_length]
  rw [eq]
  obtain ⟨m, rfl⟩ : ∃ m, n = 2*m+3 := ⟨n/2-1, by omega⟩
  have a := (alternating m).1
  have b := start_le (alt (2*m+1))
  have c := scale m
  change (2*m+3)*fib (2*m+4) ≤ 18*miss s0 (alt (2*m+3))
  rw [show alt (2*m+3) = true :: false :: alt (2*m+1) by rw [alt]]
  omega

end SnarkCovers.Deficit
