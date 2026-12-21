import SnarkRank.Coordinates
/-! An elementary binary character sum. A list of homogeneous equations
with exactly two dependencies has 2^(variables+1-equations) solutions.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.BinarySystem
variable {α β : Type} {m : Nat}
set_option maxHeartbeats 2000000

def total (xs : List α) (f : α → Int) := (xs.map f).sum

theorem splitSum (xs : List α) (f g : α → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem interchange (xs : List α) (ys : List β) (f : α → β → Int) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => 0)
    induction ys with
    | nil => rfl
    | cons _ ys ih => simpa [total] using ih
  | cons a xs ih =>
    change total ys (f a) + total xs (fun x => total ys (f x)) =
      total ys (fun y => f a y + total xs (fun x => f x y))
    rw [splitSum,ih]

theorem sumInd (xs : List α) (p : α → Bool) (w : Nat) :
    total xs (fun x => if p x then (w : Int) else 0) = ↑(xs.countP p * w) := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    simp only [total,List.map_cons,List.sum_cons,List.countP_cons] at ih ⊢
    split <;> simp [ih,Nat.add_mul] <;> omega

theorem sumPerm {xs ys : List α} (p : xs.Perm ys) (f : α → Int) :
    total xs f = total ys f := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp only [total,List.map_cons,List.sum_cons] at *; omega
  | swap a b xs => simp only [total,List.map_cons,List.sum_cons]; omega
  | trans _ _ l r => exact l.trans r

def vectors (m : Nat) := (List.finRange (2^m)).map BitVec.ofFin

theorem memVectors (x : BitVec m) : x ∈ vectors m :=
  List.mem_map.mpr ⟨x.toFin,List.mem_finRange _,rfl⟩

theorem distinctVectors (m : Nat) : (vectors m).Nodup := by
  apply List.pairwise_map.mpr
  apply (List.nodup_finRange _).imp
  exact fun ne he => ne (congrArg BitVec.toFin he)

theorem translate (v : BitVec m) : ((vectors m).map (v ^^^ ·)).Perm (vectors m) := by
  refine (List.perm_ext_iff_of_nodup ?_ (distinctVectors _)).mpr ?_
  · apply List.pairwise_map.mpr
    apply (distinctVectors _).imp
    intro x y ne h
    exact ne (by simpa [← BitVec.xor_assoc] using congrArg (v ^^^ ·) h)
  · intro x
    exact iff_of_true (List.mem_map.mpr ⟨v ^^^ x,memVectors _,by simp [← BitVec.xor_assoc]⟩)
      (memVectors x)

abbrev Form (m : Nat) := BitVec m → Bool
def Additive (f : Form m) := ∀ x y, f (x ^^^ y) = (f x ^^ f y)
def sign (b : Bool) : Int := if b then -1 else 1

theorem cancel (f : Form m) (h : Additive f) (v : BitVec m) (hv : f v = true) :
    total (vectors m) (fun x => sign (f x)) = 0 := by
  have e := sumPerm (translate v) (fun x => sign (f x))
  have pair (xs : List (BitVec m)) :
      total (xs.map (v ^^^ ·)) (fun x => sign (f x)) +
        total xs (fun x => sign (f x)) = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [total,List.map_cons,List.sum_cons,h v,hv] at ih ⊢
      have opp : ∀ b, sign (true ^^ b) = -sign b := by decide
      rw [opp]; omega
  have := pair (vectors m)
  omega

def choices : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (choices n).map (false :: ·) ++ (choices n).map (true :: ·)

theorem uniform (b : Bool) (n : Nat) : List.replicate n b ∈ choices n := by
  induction n with
  | zero => exact List.mem_cons_self
  | succ n ih => cases b <;> simp [choices,List.replicate_succ,ih]

theorem choicesND (n : Nat) : (choices n).Nodup := by
  induction n with
  | zero => simp [choices]
  | succ n ih =>
    rw [choices,List.nodup_append]
    refine ⟨List.pairwise_map.mpr (ih.imp (fun ne e => ne (List.cons.inj e).2)),
      List.pairwise_map.mpr (ih.imp (fun ne e => ne (List.cons.inj e).2)),?_⟩
    intro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    simp

def combine : List (Form m) → List Bool → Form m
  | a :: as, b :: bs, x => (b && a x) ^^ combine as bs x
  | _, _, _ => false

theorem combination (as : List (Form m)) (h : ∀ a ∈ as, Additive a) (u : List Bool) :
    Additive (combine as u) := by
  intro x y
  induction as generalizing u with
  | nil => rfl
  | cons a as ih =>
    cases u with
    | nil => rfl
    | cons b bs =>
      simp only [combine,h a List.mem_cons_self x y,ih (fun z hz => h _ (List.mem_cons_of_mem _ hz)) bs]
      cases b <;> cases a x <;> cases a y <;> cases combine as bs x <;>
        cases combine as bs y <;> rfl

def solves (as : List (Form m)) (x : BitVec m) := as.all (fun a => !a x)

theorem sumChoices (as : List (Form m)) (x : BitVec m) :
    total (choices as.length) (fun u => sign (combine as u x)) =
      if solves as x then ↑(2^as.length : Nat) else 0 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [total,List.length_cons,choices,List.map_append,List.map_map,
      Function.comp_def,List.sum_append,combine,Bool.false_and,Bool.false_xor,Bool.true_and]
    change total (choices as.length) (fun u => sign (combine as u x)) +
        total (choices as.length) (fun u => sign (a x ^^ combine as u x)) = _
    have e : solves (a::as) x = (!a x && solves as x) := rfl
    rw [e]
    cases a x with
    | false =>
      simp only [Bool.false_xor,ih,Bool.not_false,Bool.true_and,Nat.pow_succ,Nat.mul_two,
        Int.natCast_add]
      split <;> omega
    | true =>
      rw [← splitSum]
      simp only [Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false]
      generalize choices as.length = ys
      induction ys with
      | nil => rfl
      | cons u us h =>
        simp only [total,List.map_cons,List.sum_cons] at h ⊢
        rw [h]
        cases combine as u x <;> rfl

theorem solutionCount (as : List (Form m)) (h : ∀ a ∈ as, Additive a)
    {u v : List Bool} (hu : u ∈ choices as.length) (hv : v ∈ choices as.length)
    (ne : u ≠ v)
    (deps : ∀ w ∈ choices as.length, (∀ x, combine as w x = false) ↔ w = u ∨ w = v) :
    (vectors m).countP (solves as) * 2^as.length = 2^(m+1) := by
  classical
  have single (t : List Bool) (ht : t ∈ choices as.length) :
      total (choices as.length) (fun w => if w == t then ↑(2^m : Nat) else 0) = ↑(2^m : Nat) := by
    rw [sumInd,← List.count_eq_countP,(choicesND _).count]
    simp [ht]
  have row (w) (hw : w ∈ choices as.length) :
      total (vectors m) (fun x => sign (combine as w x)) =
      (if w == u then ↑(2^m : Nat) else 0) + (if w == v then ↑(2^m : Nat) else 0) := by
    by_cases z : ∀ x, combine as w x = false
    · have t : total (vectors m) (fun x => sign (combine as w x)) = ↑(2^m : Nat) := by
        simp only [z,show sign false = 1 from rfl]
        have e := sumInd (vectors m) (fun _ => true) 1
        simpa [vectors] using e
      rw [t]
      rcases (deps w hw).mp z with rfl|rfl <;> simp [ne,Ne.symm ne]
    · have nz : ∃ x, combine as w x = true := by
        apply Classical.byContradiction
        intro no
        exact z (fun x => Bool.eq_false_iff.mpr (fun e => no ⟨x,e⟩))
      obtain ⟨x,hx⟩ := nz
      rw [cancel _ (combination as h w) x hx]
      have notEq := mt (deps w hw).mpr z
      simp only [not_or] at notEq
      simp [notEq.1,notEq.2]
  have eq := interchange (vectors m) (choices as.length) (fun x w => sign (combine as w x))
  simp only [sumChoices] at eq
  rw [sumInd] at eq
  have t := List.map_congr_left row
  have eq' := eq.trans (congrArg List.sum t)
  change _ = total (choices as.length) (fun w =>
    (if w == u then ↑(2^m : Nat) else 0) + (if w == v then ↑(2^m : Nat) else 0)) at eq'
  rw [splitSum,single u hu,single v hv] at eq'
  rw [Nat.pow_succ,Nat.mul_two]
  omega
end SnarkRank.BinarySystem
