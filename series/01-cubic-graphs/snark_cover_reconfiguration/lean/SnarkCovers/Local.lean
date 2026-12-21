-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import SnarkCovers.Graph

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical
variable {k n : Nat}

def needs (n m : Nat) : Prop := if n = 4 then 1 ≤ m else m = 2
def freq (x : Row n) (a : C) := ∑ j, if x j = a then 1 else 0
def good (x : Row n) := ∀ a, needs n (freq x a)
def spoke (x y : Row n) : Row n := fun j => third (x j) (y j)
def step (x y : Row n) := good x ∧ good y ∧ (∀ j, x j ≠ y j) ∧ good (spoke x y)
instance decGood (x : Row n) : Decidable (good x) := by unfold good needs; infer_instance
instance decStep (x y : Row n) : Decidable (step x y) := by unfold step; infer_instance
def tally (x y : Row n) (a b : C) := ∑ j, if x j = a ∧ y j = b then 1 else 0
def stats (x y : Row n) : Turns :=
  ⟨tally x y 0 1, tally x y 1 2, tally x y 2 0, tally x y 0 2, tally x y 1 0, tally x y 2 1⟩
def sign4 (x y : Row 4) := decide (3 ≤ (stats x y).pos)
def kind6 (x y : Row 6) : C := if (stats x y).pos = 0 then 2 else if (stats x y).pos = 3 then 0 else 1
def legalWalk (w : Walk k n) :=
  w (Fin.last k) = mirror (w 0) ∧ ∀ i : Fin k, ∀ j, w i.castSucc j ≠ w i.succ j
def cover (w : Walk k n) :=
  w (Fin.last k) = mirror (w 0) ∧ (∀ i, good (w i)) ∧
    ∀ i : Fin k, (∀ j, w i.castSucc j ≠ w i.succ j) ∧ good (spoke (w i.castSucc) (w i.succ))
def atStep {α : Type} (f : Row n → Row n → α) (w : Walk k n) (i : Fin k) :=
  f (w i.castSucc) (w i.succ)
def col (w : Walk k n) (j : Fin n) : Line k := fun i => w i j

theorem cover_step {w : Walk k n} (h : cover w) (i : Fin k) :
    step (w i.castSucc) (w i.succ) :=
  ⟨h.2.1 _,h.2.1 _,h.2.2 i⟩

theorem cover_legal {w : Walk k n} (h : cover w) (j : Fin n) :
    legal (col w j) := ⟨congrFun h.1 j, fun i => (h.2.2 i).1 j⟩

def relabel (p : Equiv.Perm (Fin n)) (x : Row n) : Row n := x ∘ p
def rename (w : Walk k n) (p : Equiv.Perm (Fin n)) : Walk k n := fun i => relabel p (w i)
def shift (a : C) (x : Row n) : Row n := fun j => x j + a
def reflRow (a : C) (x : Row n) := shift a (mirror x)

theorem freq_relabel (p : Equiv.Perm (Fin n)) (x : Row n) (a : C) :
    freq (relabel p x) a = freq x a :=
  Equiv.sum_comp p (fun j => if x j = a then 1 else 0)

theorem tally_relabel (p : Equiv.Perm (Fin n)) (x y : Row n) (a b : C) :
    tally (relabel p x) (relabel p y) a b = tally x y a b :=
  Equiv.sum_comp p (fun j => if x j = a ∧ y j = b then 1 else 0)

@[simp] theorem stats_relabel (p : Equiv.Perm (Fin n)) (x y : Row n) :
    stats (relabel p x) (relabel p y) = stats x y := by simp [stats,tally_relabel]

@[simp] theorem good_relabel (p : Equiv.Perm (Fin n)) (x : Row n) :
    good (relabel p x) ↔ good x := by simp [good,freq_relabel]

@[simp] theorem step_relabel (p : Equiv.Perm (Fin n)) (x y : Row n) :
    step (relabel p x) (relabel p y) ↔ step x y := by
  have hh : spoke (relabel p x) (relabel p y) = relabel p (spoke x y) := rfl
  simp only [step, hh, good_relabel]
  have hp := p.surjective.forall (p := fun i => x i ≠ y i)
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr hp.symm Iff.rfl

theorem freq_shift (x : Row n) (a b : C) : freq (shift a x) (b+a) = freq x b := by
  simp [freq,shift]

@[simp] theorem good_shift (x : Row n) (a : C) : good (shift a x) ↔ good x := by
  have f : Function.Surjective (fun b : C => b+a) := fun y => ⟨y-a,sub_add_cancel _ _⟩
  unfold good
  rw [f.forall (p := fun b => needs n (freq (shift a x) b))]
  simp only [freq_shift]

@[simp] theorem step_shift (x y : Row n) (a : C) :
    step (shift a x) (shift a y) ↔ step x y := by
  have h : spoke (shift a x) (shift a y) = shift a (spoke x y) := by
    have z : ∀ i j b : C, third (i+b) (j+b) = third i j + b := by decide +kernel
    funext i; exact z _ _ _
  simp only [step,h,good_shift]
  simp [shift]

def hits (x y : Row n) (j : Fin n) := if y j = x j + 1 then 1 else 0

theorem pos_count (x y : Row n) : (stats x y).pos = ∑ j, hits x y j := by
  simp only [stats,Turns.pos,tally,← Finset.sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h : ∀ a b : C, (if a=0 ∧ b=1 then 1 else 0) + (if a=1 ∧ b=2 then 1 else 0)
      + (if a=2 ∧ b=0 then 1 else 0) = if b = a+1 then 1 else 0 := by decide +kernel
  exact h _ _

theorem pos_shift (x y : Row n) (a : C) : (stats (shift a x) (shift a y)).pos = (stats x y).pos := by
  rw [pos_count,pos_count]
  refine sum_congr rfl fun j _ => ?_
  unfold hits shift
  simp only [add_right_comm (x j) a 1, add_left_inj]

@[simp] theorem sign_shift (x y : Row 4) (a : C) :
    sign4 (shift a x) (shift a y) = sign4 x y := by simp [sign4,pos_shift]
@[simp] theorem kind_shift (x y : Row 6) (a : C) :
    kind6 (shift a x) (shift a y) = kind6 x y := by simp [kind6,pos_shift]

-- For each of the three families of incident edges, the other two
-- coordinates distinguish exactly two possible turns.
theorem margin (x y z : Row n) (a b c d e : C)
    (h : ∀ j, z j = a ↔ (x j = b ∧ y j = c) ∨ (x j = d ∧ y j = e)) (ne : b ≠ d ∨ c ≠ e) :
    tally x y b c + tally x y d e = freq z a := by
  unfold tally freq
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [h]
  split_ifs <;> grind

theorem rows (x y : Row n) (h : ∀ j, x j ≠ y j) :
    (stats x y).x + (stats x y).a = freq x 0 ∧
    (stats x y).y + (stats x y).b = freq x 1 ∧
    (stats x y).z + (stats x y).c = freq x 2 ∧
    (stats x y).z + (stats x y).b = freq y 0 ∧
    (stats x y).x + (stats x y).c = freq y 1 ∧
    (stats x y).y + (stats x y).a = freq y 2 ∧
    (stats x y).y + (stats x y).c = freq (spoke x y) 0 ∧
    (stats x y).z + (stats x y).a = freq (spoke x y) 1 ∧
    (stats x y).x + (stats x y).b = freq (spoke x y) 2 := by
  simp only [stats]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    refine margin _ _ _ _ _ _ _ _ (by
      intro j
      try simp only [spoke]
      generalize hx : x j = a
      generalize hy : y j = b
      have hn := h j
      rw [hx,hy] at hn
      fin_cases a <;> fin_cases b <;> first | contradiction | decide) (by decide)

theorem four_local {x y : Row 4} (h : step x y) : (stats x y).four := by
  have r := rows x y h.2.2.1
  have f : ∀ z : Row 4, good z → (1 ≤ freq z 0 ∧ 1 ≤ freq z 1 ∧ 1 ≤ freq z 2) :=
    fun _ hz => ⟨hz 0,hz 1,hz 2⟩
  have a := f x h.1
  have b := f y h.2.1
  have c := f _ h.2.2.2
  have t : freq x 0 + freq x 1 + freq x 2 = 4 := by
    unfold freq
    rw [← sum_add_distrib, ← sum_add_distrib]
    calc
      _ = ∑ _ : Fin 4, (1:Nat) := by
        refine sum_congr rfl fun j _ => ?_
        generalize x j = v
        fin_cases v <;> decide
      _ = 4 := by simp
  unfold Turns.four Turns.pos
  omega

theorem six_local {x y : Row 6} (h : step x y) : (stats x y).six := by
  have r := rows x y h.2.2.1
  have f : ∀ z : Row 6, good z → (freq z 0 = 2 ∧ freq z 1 = 2 ∧ freq z 2 = 2) :=
    fun _ hz => ⟨hz 0,hz 1,hz 2⟩
  have a := f x h.1
  have b := f y h.2.1
  unfold Turns.six
  omega

theorem perm_of_freq (x y : Row n) (h : ∀ a, freq x a = freq y a) :
    ∃ p : Equiv.Perm (Fin n), x = relabel p y := by
  have sub (a : C) : Fintype.card {j // x j=a} = Fintype.card {j // y j=a} := by
    rw [Fintype.card_subtype,Fintype.card_subtype,Finset.card_filter,Finset.card_filter]
    exact h a
  let e a := Fintype.equivOfCardEq (sub a)
  let p (j : Fin n) := (e (x j) ⟨j,rfl⟩).val
  have eq (a : C) (j : Fin n) (hj : x j = a) : p j = (e a ⟨j,hj⟩).val := by subst a; rfl
  have sur : Function.Surjective p := by
    intro i
    let j := (e (y i)).symm ⟨i,rfl⟩
    refine ⟨j.val,(eq _ _ j.property).trans ?_⟩
    exact congrArg Subtype.val ((e (y i)).apply_symm_apply ⟨i,rfl⟩)
  exact ⟨Equiv.ofBijective p (Finite.surjective_iff_bijective.mp sur),
    funext fun j => (e (x j) ⟨j,rfl⟩).property.symm⟩
