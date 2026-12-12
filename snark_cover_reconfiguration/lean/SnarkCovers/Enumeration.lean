-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import SnarkCovers.PairFacts
import SnarkCovers.DeficitPhi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! ## Paths -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical
variable {k n : Nat}

abbrev Rule (k n : Nat) := Fin k → Row n → Row n → Prop
def follows (r : Rule k n) (w : Walk k n) := ∀ i, atStep (r i) w i
def pathsTo (r : Rule k n) (x : Row n) (t : Row n → Prop) : Nat :=
  ∑ w : Walk k n, if w 0 = x ∧ follows r w ∧ t (w (Fin.last k)) then 1 else 0
def tailRule (r : Rule (k+1) n) : Rule k n := fun i => r i.succ

theorem path_exists (r : Rule k n) (x : Row n) (t : Row n → Prop) :
    0 < pathsTo r x t ↔ ∃ w, w 0 = x ∧ follows r w ∧ t (w (Fin.last k)) := by
  simp only [pathsTo,← card_filter,card_pos,Finset.Nonempty,mem_filter,mem_univ,true_and]

theorem paths_zero (r : Rule 0 n) (x : Row n) (t : Row n → Prop) :
    pathsTo r x t = if t x then 1 else 0 := by
  unfold pathsTo
  rw [sum_eq_single (fun _ => x)]
  · simp [follows]
  · intro w _ h
    have ne : w 0 ≠ x := fun e => h (by funext i; fin_cases i; exact e)
    simp [ne]
  · simp

theorem paths_succ (r : Rule (k+1) n) (x : Row n) (t : Row n → Prop) :
    pathsTo r x t = ∑ y, if r 0 x y then pathsTo (tailRule r) y t else 0 := by
  unfold pathsTo
  rw [← (Fin.consEquiv (fun _ : Fin (k+2) => Row n)).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply,Fin.cons_zero,← Fin.succ_last,Fin.cons_succ,follows,
    atStep,Fin.forall_fin_succ (n:=k), Fin.castSucc_zero,← Fin.succ_castSucc,tailRule]
  rw [sum_eq_single x]
  · simp only [ite_sum_zero]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_eq_single (w 0)]
    · simp [and_assoc,ite_and]
    · intro y _ hy; simp [Ne.symm hy]
    · simp
  · intro y _ hy; simp [hy]
  · simp

def closed (r : Rule k n) (w : Walk k n) :=
  w (Fin.last k) = mirror (w 0) ∧ good (w 0) ∧ follows r w

theorem cover_iff (w : Walk k n) : cover w ↔ closed (fun _ => step) w := by
  refine ⟨fun h => ⟨h.1,h.2.1 _,cover_step h⟩,fun h => ⟨h.1,?_,fun i => (h.2.2 i).2.2⟩⟩
  intro i
  cases i using Fin.cases with
  | zero => exact h.2.1
  | succ j => exact (h.2.2 j).2.1

structure Sound (r : Rule k n) : Prop where
  valid : ∀ i x y, r i x y → step x y
  perm : ∀ i p x y, r i (relabel p x) (relabel p y) ↔ r i x y
  rotate : ∀ i a x y, good x → good y → (r i (shift a x) (shift a y) ↔ r i x y)

theorem Sound.shifted {r : Rule k n} (sr : Sound r) (i) (a) (x y) :
    r i (shift a x) (shift a y) ↔ r i x y := by
  by_cases h : good x ∧ good y
  · exact sr.rotate i a x y h.1 h.2
  constructor
  · intro p
    have q := (step_shift x y a).mp (sr.valid _ _ _ p)
    exact (h ⟨q.1,q.2.1⟩).elim
  · intro p
    have q := sr.valid _ _ _ p
    exact (h ⟨q.1,q.2.1⟩).elim

theorem plain (k n : Nat) : Sound (k := k) (n := n) (fun _ => step) :=
  ⟨fun _ _ _ => id,fun _ => step_relabel,fun _ a x y _ _ => step_shift x y a⟩

end
end SnarkCovers.Flower

/-! ## Normalize -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical
variable {k n : Nat}

def terminalAt (x y : Row n) := ∃ a, y = reflRow a x
def ways (r : Rule k n) (x : Row n) := pathsTo r x (terminalAt x)
def labelled (r : Rule k n) := (univ.filter (closed r)).card
def starts (n : Nat) := (univ.filter (@good n)).card

def move (p : Equiv.Perm (Fin n)) (a : C) : Equiv.Perm (Walk k n) where
  toFun w := fun i => shift a (relabel p (w i))
  invFun w := fun i => shift (-a) (relabel p.symm (w i))
  left_inv w := by funext i j; simp [shift,relabel]
  right_inv w := by funext i j; simp [shift,relabel]

theorem refl_move (p : Equiv.Perm (Fin n)) (a b : C) (x y : Row n) :
    shift a (relabel p y) = reflRow (b+a+a) (shift a (relabel p x)) ↔ y = reflRow b x := by
  simp only [funext_iff,shift,reflRow,mirror,relabel,Function.comp_apply]
  have e : ∀ i j a b : C, j+a = -(i+a)+(b+a+a) ↔ j = -i+b := by decide +kernel
  simp only [e]
  exact (p.surjective.forall (p := fun j => y j = -x j+b)).symm

theorem agree {P Q : Prop} {d : Decidable P} {e : Decidable Q} {u v : Nat} (h : P ↔ Q) :
    @ite Nat P d u v = @ite Nat Q e u v := @ite_congr _ _ _ _ _ _ _ _ _ (propext h) (fun _ => rfl) (fun _ => rfl)

theorem ways_same {r : Rule k n} (hr : Sound r) (p : Equiv.Perm (Fin n)) (a) (x : Row n) :
    ways r (shift a (relabel p x)) = ways r x := by
  have tt (y) : terminalAt (shift a (relabel p x)) (shift a (relabel p y)) ↔ terminalAt x y := by
    constructor
    · rintro ⟨b,h⟩
      exact ⟨b-a-a,(refl_move p a (b-a-a) x y).mp (by simpa using h)⟩
    · rintro ⟨b,h⟩
      exact ⟨_,(refl_move p a b x y).mpr h⟩
  have eq (y) : shift a (relabel p y) = shift a (relabel p x) ↔ y = x := by
    simp only [funext_iff,shift,relabel,Function.comp_apply,add_left_inj]
    exact (p.surjective.forall (p := fun j => y j = x j)).symm
  unfold ways pathsTo
  rw [← Equiv.sum_comp (move (k:=k) p a)]
  refine sum_congr rfl fun w _ => ?_
  simp only [move,Equiv.coe_fn_mk,eq,tt,follows,atStep,hr.shifted,hr.perm]; apply agree Iff.rfl

def normalized (x : Row n) :=
  good x ∧ ∀ y, good y → ∃ p a, y = shift a (relabel p x)

theorem normal4 : normalized start4 := by
  refine ⟨start4_good,fun y h => ?_⟩
  have z := (good_shift y (-dup y)).mpr h
  obtain ⟨p,hp⟩ := perm_of_freq (shift (-dup y) y) start4 (fun a => by
    rw [profile z,profile start4_good,dup_shift _ _ h,add_neg_cancel,show dup start4 = 0 by rfl])
  exact ⟨p,dup y,by rw [← hp]; funext j; simp [shift]⟩

theorem normalization {r : Rule k n} (hr : Sound r) (hn : 0 < n) {x : Row n}
    (hx : normalized x) : starts n * ways r x = 3 * labelled r := by
  let P (w : Walk k n) (a : C) := w (Fin.last k) = reflRow a (w 0) ∧ good (w 0) ∧ follows r w
  have one (a : C) : (∑ w, if P w a then 1 else 0) = labelled r := by
    rw [← Equiv.sum_comp (move (k:=k) (n:=n) (Equiv.refl _) (-a)),labelled,card_filter]
    refine sum_congr rfl fun w _ => ?_
    have e := refl_move (Equiv.refl _) (-a) 0 (w 0) (w (Fin.last k))
    rw [show (0:C)+ -a+ -a = a from (show ∀ c : C, (0:C)+ -c + -c = c by decide +kernel) a] at e
    have f (x : Row n) : reflRow 0 x = mirror x := by funext j; simp [reflRow,shift]
    rw [f] at e
    simp only [P,move,Equiv.coe_fn_mk,e,closed,good_shift,good_relabel,follows,atStep,
      hr.shifted,hr.perm]; apply agree Iff.rfl
  have unique (w : Walk k n) :
      (if good (w 0) ∧ follows r w ∧ terminalAt (w 0) (w (Fin.last k)) then 1 else 0) =
        ∑ a, if P w a then 1 else 0 := by
    by_cases h : good (w 0) ∧ follows r w ∧ terminalAt (w 0) (w (Fin.last k))
    · rw [ite_eq_left h]
      obtain ⟨a,ha⟩ := h.2.2
      rw [sum_eq_single a]
      · simp [P,ha,h.1,h.2.1]
      · intro b _ hb
        have ne : w (Fin.last k) ≠ reflRow b (w 0) := by
          intro e
          have eq := congrFun (e.symm.trans ha) ⟨0,hn⟩
          exact hb (add_left_cancel eq)
        simp [P,ne]
      · simp
    · rw [ite_eq_right h,eq_comm]
      exact sum_eq_zero fun a _ => ite_eq_right fun p => h ⟨p.2.1,p.2.2,_,p.1⟩
  calc
    _ = ∑ y : Row n, if good y then ways r y else 0 := by
      rw [← sum_filter,starts,← smul_eq_mul,← sum_const]
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨p,a,rfl⟩ := hx.2 y (mem_filter.mp hy).2
      exact (ways_same hr p a _).symm
    _ = ∑ w : Walk k n, ∑ a, if P w a then 1 else 0 := by
      simp only [ways,pathsTo,ite_sum_zero]
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [sum_eq_single (w 0),← unique]
      · simp [ite_and]
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    _ = _ := by rw [sum_comm]; simp [one,C]

end
end SnarkCovers.Flower

/-! ## Starts -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical
variable {k n : Nat}


def tri : (m : Nat) → (Row m → Nat) → Nat
  | 0, f => f (fun _ => 0)
  | m+1, f => tri m (fun x => f (Fin.cons 0 x)) +
    tri m (fun x => f (Fin.cons 1 x)) + tri m (fun x => f (Fin.cons 2 x))

theorem tri_sum (f : Row n → Nat) : (∑ x, f x) = tri n f := by
  induction n with
  | zero =>
    rw [sum_eq_single (fun _ => 0)]
    · rfl
    · exact fun y _ h => (h (Subsingleton.elim _ _)).elim
    · exact fun h => (h (mem_univ _)).elim
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => C)).sum_comp,Fintype.sum_prod_type]
    simp only [C,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
      Fin.consEquiv_apply,ih,tri,←add_assoc]
    rfl

theorem starts4 : starts 4 = 36 := by
  rw [starts,card_filter,tri_sum]
  decide +kernel
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8000 in
theorem starts6 : starts 6 = 90 := by
  rw [starts,card_filter,tri_sum]
  decide +kernel

open Transfer
theorem dp4 (k) (x : Row 4) (h : good x) :
    pathsTo (k:=k) (fun _ => step) x (terminalAt start4) = Four.value (paths step4 k) (class4 x) := by
  induction k generalizing x with
  | zero =>
    rw [paths_zero,paths]
    have t : terminalAt start4 x ↔ class4 x = .ba := (four_terminal x h).symm
    simp only [t]; cases class4 x <;> rfl
  | succ k ih =>
    rw [paths_succ,paths,← four_sum x h]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : step x y
    · simp [hy]; exact ih y hy.2.1
    · simp [hy]

end
end SnarkCovers.Flower

/-! ## Orbits -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical
variable {k n : Nat}


theorem intersect (l m : Line k) (h : legal l) (g : legal m)
    (h1 : ∀ i, l i ≠ m i)
    (h2 : ∀ i : Fin k, third (l i.castSucc) (l i.succ) ≠ third (m i.castSucc) (m i.succ)) :
    False := by
  have e : ∀ a b c d : C, a ≠ b → c ≠ d → a ≠ c → b ≠ d →
      third a b ≠ third c d → b-d = a-c := by decide +kernel
  have f (i : Fin (k+1)) : l i - m i = l 0 - m 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (e _ _ _ _ (h.2 i) (g.2 i) (h1 _) (h1 _) (h2 i)).trans ih
  have t := f (Fin.last k)
  rw [h.1,g.1] at t
  exact h1 0 ((show ∀ a b : C, -a - -b = a-b → a = b by decide +kernel) _ _ t)

theorem at_most_two {x : Row n} (hx : good x) (a) : freq x a ≤ 2 := by
  by_cases e : n = 4
  · subst n; rw [profile hx]; split <;> decide
  · have h := hx a; simp [needs,e] at h; omega

theorem no_three {x : Row n} (hx : good x) {i j l : Fin n} (a : i ≠ j) (b : i ≠ l)
    (c : j ≠ l) (d : x i = x j) : x i ≠ x l := by
  intro h
  have s : ({i,j,l} : Finset (Fin n)) ⊆ univ.filter (fun r => x r = x i) := by
    intro r hr
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp at hr
    rcases hr with e|e|e
    · rw [e]
    · rw [e,d]
    · rw [e,h]
  have q := card_le_card s
  rw [card_filter] at q
  have qe : ({i,j,l} : Finset (Fin n)).card = 3 := by simp [a,b,c]
  rw [qe] at q
  exact (by decide : ¬ (3:Nat) ≤ 2) (q.trans (at_most_two hx _))

theorem distinct {w : Walk k n} (hw : cover w) (hn : 3 ≤ n) :
    Function.Injective (col w) := by
  intro i j hij
  by_contra ne
  have ex : ∃ l, i ≠ l ∧ j ≠ l := by
    by_contra! h
    have e : (univ : Finset (Fin n)) ⊆ {i,j} := fun r _ => by
      by_cases he : i = r
      · simp [he]
      · simp [h r he]
    have f := card_le_card e
    simp [ne] at f
    omega
  obtain ⟨l,b,c⟩ := ex
  exact intersect (col w i) (col w l) (cover_legal hw i) (cover_legal hw l)
    (fun r => no_three (hw.2.1 r) ne b c (congrFun hij r))
    (fun r => no_three (hw.2.2 r).2 ne b c (congrArg₂ third
      (congrFun hij r.castSucc) (congrFun hij r.succ)))

def orbit (w : Walk k n) := univ.image (rename w)
def states (P : Walk k n → Prop) := (univ.filter P).image orbit

theorem orbit_eq (w : Walk k n) (p : Equiv.Perm (Fin n)) :
    orbit (rename w p) = orbit w := by
  ext v
  simp only [orbit,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨q,rfl⟩; exact ⟨q.trans p,rfl⟩
  · rintro ⟨q,rfl⟩
    exact ⟨q.trans p.symm,by funext i j; simp [rename,relabel]⟩

theorem orbit_self (w : Walk k n) : w ∈ orbit w := mem_image.mpr ⟨Equiv.refl _,mem_univ _,rfl⟩

theorem closed_cover {r : Rule k n} (hr : Sound r) {w} (h : closed r w) : cover w :=
  (cover_iff w).mpr ⟨h.1,h.2.1,fun i => hr.valid i _ _ (h.2.2 i)⟩

theorem closed_perm {r : Rule k n} (hr : Sound r) {w} (h : closed r w) (p) :
    closed r (rename w p) :=
  ⟨congrArg (relabel p) h.1,(good_relabel _ _).mpr h.2.1,
    fun i => (hr.perm i p _ _).mpr (h.2.2 i)⟩

theorem unlabel {r : Rule k n} (hr : Sound r) (hn : 3 ≤ n) :
    labelled r = (states (closed r)).card * n.factorial := by
  rw [labelled,card_eq_sum_card_image orbit,states,← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hs
  have h := (mem_filter.mp hw).2
  have e : (univ.filter (closed r)).filter (fun v => orbit v = orbit w) = orbit w := by
    ext v
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨_,he⟩; rw [← he]; exact orbit_self v
    · intro hv
      obtain ⟨p,_,rfl⟩ := mem_image.mp hv
      exact ⟨closed_perm hr h p,orbit_eq _ _⟩
  have inj : Function.Injective (rename w) := by
    intro p q he
    exact Equiv.ext fun j => distinct (closed_cover hr h) hn
      (funext fun i => congrFun (congrFun he i) j)
  rw [e,orbit,card_image_of_injective _ inj,card_univ,Fintype.card_perm,Fintype.card_fin]

theorem four_count (hk : 1 ≤ k) :
    24 * ((states (k:=k) (n:=4) cover).card : Int) = 6^k - 3*4^k + 3*2^k := by
  have a := normalization (plain k 4) (by decide) normal4
  rw [starts4,ways,dp4 k _ start4_good,unlabel (plain k 4) (by decide),
    show Nat.factorial 4 = 24 by decide] at a
  have b := Transfer.four_count k hk
  have c : ∀ v, Four.value v (class4 start4) = v.e := fun v => rfl
  rw [c] at a
  rw [show (@cover k 4) = closed (fun _ => step) from funext fun w => propext (cover_iff w)]
  omega

end
end SnarkCovers.Flower

/-! ## Matching -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical
variable {k n : Nat}


def rolls (d : Word k) : Line k :=
  Fin.induction 0 (fun i a => turn a (d i))
def realize (d : Word k) : Line k := fun i => rolls d i + rolls d (Fin.last k)
def signs (l : Line k) : Word k := fun i => plus (l i.castSucc) (l i.succ)

theorem realize_step (d : Word k) (i : Fin k) :
    realize d i.succ = turn (realize d i.castSucc) (d i) := by
  have t : ∀ a b : C, ∀ s, turn a s + b = turn (a+b) s := by decide +kernel
  simp only [realize,rolls,Fin.induction_succ,t]

theorem realize_legal (d : Word k) : legal (realize d) := by
  constructor
  · have h : rolls d 0 = 0 := by simp [rolls]
    simp only [realize,h,zero_add]
    exact (show ∀ a : C, a+a = -a by decide +kernel) _
  · intro i
    rw [realize_step]
    exact (show ∀ a : C, ∀ b, a ≠ turn a b by decide +kernel) _ _

@[simp] theorem signs_realize (d : Word k) : signs (realize d) = d := by
  funext i
  rw [signs,realize_step]
  exact (show ∀ a : C, ∀ b, plus a (turn a b) = b by decide +kernel) _ _

theorem signs_unique {l m : Line k} (h : legal l) (g : legal m) (e : signs l = signs m) : l = m := by
  have same : ∀ a b c d : C, a ≠ b → c ≠ d → plus a b = plus c d → b-d = a-c := by
    decide +kernel
  have f (i : Fin (k+1)) : l i - m i = l 0 - m 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (same _ _ _ _ (h.2 i) (g.2 i) (congrFun e i)).trans ih
  have t := f (Fin.last k)
  rw [h.1,g.1] at t
  have u := (show ∀ a b : C, -a - -b = a-b → a = b by decide +kernel) _ _ t
  exact funext fun i => sub_eq_zero.mp ((f i).trans (sub_eq_zero.mpr u))

def matchingWords (k) (hk : k % 2 = 1) : {m : Selection k // Perfect m} ≃ Word k :=
  (graph_matching k hk).trans
    ⟨fun l => signs l.val,fun d => ⟨realize d,realize_legal d⟩,
      fun l => Subtype.ext (signs_unique (realize_legal _) l.property (signs_realize _)),signs_realize⟩

theorem word_card (k) : Fintype.card (Word k) = 2^k := by simp [Word]

theorem matching_card (k) (hk : k % 2 = 1) :
    letI := Fintype.ofEquiv (Word k) (matchingWords k hk).symm
    Fintype.card {m : Selection k // Perfect m} = 2^k := by
  let _ := Fintype.ofEquiv (Word k) (matchingWords k hk).symm
  exact (Fintype.card_congr (matchingWords k hk)).trans (word_card k)

def doubled (w : Walk k 4) : Line k := fun i => dup (w i)
theorem doubled_legal {w : Walk k 4} (h : cover w) : legal (doubled w) := by
  constructor
  · simp only [doubled,h.1,dup_mirror _ (h.2.1 _)]
  · exact fun i => (double_step (cover_step h i)).1

def layers (w : Walk k n) (j : Fin n) := edges (col w j)
def linkMultiplicity (m : Fin n → Selection k) (i : Fin (k+1)) (a : C) :=
  ∑ j, ((m j).link i a).toNat
def spokeMultiplicity (m : Fin n → Selection k) (i : Fin k) (a : C) :=
  ∑ j, ((m j).spoke i a).toNat
def graphCover (m : Fin n → Selection k) :=
  (∀ j, Perfect (m j)) ∧ (∀ i a, needs n (linkMultiplicity m i a)) ∧
    ∀ i a, needs n (spokeMultiplicity m i a)

theorem link_freq (w : Walk k n) (i a) : linkMultiplicity (layers w) i a = freq (w i) a := by
  unfold linkMultiplicity freq
  refine sum_congr rfl fun j _ => ?_
  by_cases e : w i j = a
  · simp [layers,edges,col,pulse,e]
  · simp [layers,edges,col,pulse,e,Ne.symm e]
theorem spoke_freq (w : Walk k n) (i a) :
    spokeMultiplicity (layers w) i a = freq (spoke (w i.castSucc) (w i.succ)) a := by
  unfold spokeMultiplicity freq
  refine sum_congr rfl fun j _ => ?_
  by_cases e : third (w i.castSucc j) (w i.succ j) = a
  · simp [layers,edges,col,pulse,e,spoke]
  · simp [layers,edges,col,pulse,e,spoke,Ne.symm e]

theorem graph_iff (hk : k % 2 = 1) (m : Fin n → Selection k) :
    graphCover m ↔ ∃ w, cover w ∧ layers w = m := by
  constructor
  · rintro ⟨p,h,g⟩
    let w : Walk k n := fun i j => ports (m j) i
    have e : layers w = m := funext fun j => (decode (m j) hk (p j)).2
    refine ⟨w,⟨funext fun j => (decode (m j) hk (p j)).1.1,fun i a => ?_,
      fun i => ⟨fun j => (decode (m j) hk (p j)).1.2 i,fun a => ?_⟩⟩,e⟩
    · rw [← link_freq,e]; exact h i a
    · rw [← spoke_freq,e]; exact g i a
  · rintro ⟨w,h,rfl⟩
    refine ⟨fun j => encode _ (cover_legal h j),fun i a => ?_,fun i a => ?_⟩
    · rw [link_freq]; exact h.2.1 i a
    · rw [spoke_freq]; exact (h.2.2 i).2 a

theorem doubled_edges {w : Walk k 4} (h : cover w) :
    Perfect (edges (doubled w)) ∧
    (∀ i a, (edges (doubled w)).link i a = true ↔ linkMultiplicity (layers w) i a = 2) ∧
    (∀ i a, (edges (doubled w)).spoke i a = true ↔ spokeMultiplicity (layers w) i a = 2) := by
  refine ⟨encode _ (doubled_legal h),fun i a => ?_,fun i a => ?_⟩
  · rw [link_freq,profile (h.2.1 i)]
    simp [edges,pulse,doubled]
  · rw [spoke_freq,profile (h.2.2 i).2,(double_step (cover_step h i)).2]
    simp [edges,pulse,doubled]

end
end SnarkCovers.Flower

/-! ## Closure -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical
variable {k n : Nat}


open Four
def fixed (d s : Word k) : Rule k 4 :=
  fun i x y => step x y ∧ dir x y = d i ∧ sign4 x y = s i
def occurs (d s : Word k) :=
  ∃ w : Walk k 4, cover w ∧ signs (doubled w) = d ∧ atStep sign4 w = s

theorem fixed_sound (d s : Word k) : Sound (fixed d s) := by
  refine ⟨fun _ _ _ h => h.1,?_,?_⟩
  · intro i p x y; simp [fixed,dir,sign4]
  · intro i a x y hx hy
    have e : ∀ i j a : C, plus (i+a) (j+a) = plus i j := by decide +kernel
    simp [fixed,dir,dup_shift _ _ hx,dup_shift _ _ hy,e]

theorem occurs_iff (d s : Word k) : occurs d s ↔ 0 < ways (fixed d s) start4 := by
  have a := normalization (fixed_sound d s) (by decide) normal4
  rw [starts4] at a
  have h : 0 < ways (fixed d s) start4 ↔ 0 < labelled (fixed d s) := by omega
  rw [h,labelled,card_pos]
  constructor
  · rintro ⟨w,g,rfl,rfl⟩
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,g.1,g.2.1 _,fun i => ⟨cover_step g i,rfl,rfl⟩⟩⟩
  · rintro ⟨w,hw⟩
    have f := (mem_filter.mp hw).2
    exact ⟨w,closed_cover (fixed_sound d s) f,funext fun i => (f.2.2 i).2.1,
      funext fun i => (f.2.2 i).2.2⟩

theorem targets_iff (x : Row 4) (hx : good x) (d s : Bool) (f : Q → Prop) :
    (∃ y, (step x y ∧ dir x y = d ∧ sign4 x y = s) ∧ f (class4 y)) ↔
      ∃ q, (d,s,q) ∈ targets (class4 x) ∧ f q := by
  have t := (checked4 x hx).1
  constructor
  · rintro ⟨y,⟨h,rfl,rfl⟩,g⟩
    exact ⟨_,t.mem_iff.mp (List.mem_map.mpr ⟨y,(step_kids _ _).mpr h,rfl⟩),g⟩
  · rintro ⟨q,h,g⟩
    obtain ⟨y,hy,e⟩ := List.mem_map.mp (t.mem_iff.mpr h)
    simp only [frame,Prod.mk.injEq] at e
    exact ⟨y,⟨(step_kids _ _).mp hy,e.1,e.2.1⟩,e.2.2.symm ▸ g⟩

theorem accepted_step (d s : Bool) (u v : List Bool) (q : Q) :
    (∃ p, (d,s,p) ∈ targets q ∧ accepts p u v = true) ↔
      accepts q (d::u) (xor d s :: v) = true := by
  cases d <;> cases s <;> simp [targets,accepts,or_and_right,exists_or]

theorem accepts_paths (d s : Word k) (x) (hx : good x) :
    0 < pathsTo (fixed d s) x (terminalAt start4) ↔
      accepts (class4 x) (List.ofFn d) (List.ofFn fun i => xor (d i) (s i)) = true := by
  induction k generalizing x with
  | zero =>
    rw [paths_zero]
    have h : terminalAt start4 x ↔ class4 x = .ba := (four_terminal x hx).symm
    simp [h,accepts]; split <;> simp_all
  | succ k ih =>
    rw [paths_succ,List.ofFn_succ,List.ofFn_succ,← accepted_step,← targets_iff x hx]
    simp only [Nat.pos_iff_ne_zero,ne_eq,sum_eq_zero_iff,mem_univ,forall_const,
      not_forall,ite_eq_right_iff]
    refine exists_congr fun y => ?_
    constructor
    · rintro ⟨h,g⟩
      exact ⟨h,(ih (fun i => d i.succ) (fun i => s i.succ) y h.1.2.1).mp (Nat.pos_of_ne_zero g)⟩
    · rintro ⟨h,g⟩
      exact ⟨h,ne_of_gt ((ih (fun i => d i.succ) (fun i => s i.succ) y h.1.2.1).mpr g)⟩

theorem closure (d s : Word k) : occurs d s ↔
    accepts .ab (List.ofFn d) (List.ofFn fun i => xor (d i) (s i)) = true :=
  (occurs_iff d s).trans (accepts_paths _ _ start4 start4_good)

end
end SnarkCovers.Flower

/-! ## Words -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical
variable {k n : Nat}


open Four
theorem dual (q : Q) (d s : Word k) :
    accepts q (List.ofFn d) (List.ofFn fun i => xor (d i) (s i)) =
    accepts q (List.ofFn fun i => !(s i)) (List.ofFn fun i => xor (s i) (d i)) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    simp only [List.ofFn_succ,accepts]
    cases d 0 <;> cases s 0 <;> simp only [Bool.xor_false,Bool.xor_true,Bool.not_true,
      Bool.not_false,Bool.false_eq_true,↓reduceIte] <;>
      simp only [ih _ (fun i => d i.succ) (fun i => s i.succ)]

theorem in_masks (m : List Bool) (k : Nat) : m ∈ masks k ↔ m.length = k := by
  induction k generalizing m with
  | zero => simp [masks]
  | succ k ih =>
    cases m with
    | nil => simp [masks]
    | cons b bs => cases b <;> simp [masks,ih]

theorem binary_list {m : List Bool} (h : m.length = k) :
    ∃ x : Word k, List.ofFn x = m := by
  subst k; exact ⟨m.get,List.ofFn_get _⟩

theorem mask_total (d w : Word k) :
    (univ.filter (fun y : Word k =>
      accepts .ab (List.ofFn w) (List.ofFn fun i => xor (d i) (y i)) = true)).card =
        count .ab (List.ofFn w) := by
  rw [count,List.length_ofFn,List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((masks_nodup k).filter _)]
  refine card_bij (fun y _ => List.ofFn fun i => xor (d i) (y i)) ?_ ?_ ?_
  · intro y hy
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨(in_masks _ _).mpr (List.length_ofFn), (mem_filter.mp hy).2⟩)
  · intro a _ b _ h
    funext i
    have g := congrFun (List.ofFn_injective h) i
    exact (show ∀ x y z : Bool, xor x y = xor x z → y = z by decide) _ _ _ g
  · intro m hm
    obtain ⟨h,g⟩ := List.mem_filter.mp (List.mem_toFinset.mp hm)
    obtain ⟨x,rfl⟩ := binary_list ((in_masks _ _).mp h)
    let y := fun i => xor (d i) (x i)
    have e : (fun i => xor (d i) (y i)) = x := by
      funext i; simp [y]
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,by rw [e];exact g⟩,by rw [e]⟩

def choicesFor (left : Bool) (x : Word k) :=
  univ.filter fun y => if left then occurs x y else occurs y x

def control (left : Bool) (x : Word k) : Word k := if left then x else fun i => !(x i)

theorem choices_card (left) (x : Word k) :
    (choicesFor left x).card = count .ab (List.ofFn (control left x)) := by
  rw [← mask_total x]
  congr 1
  ext y
  cases left
  · simp [choicesFor,control,closure]; rw [dual _ y x]
  · simp [choicesFor,control,closure]

theorem many (h : k ≥ 5) (left) (x : Word k) :
    5 * 2^(k-5) ≤ (choicesFor left x).card := by
  rw [choices_card]
  simpa using lower (List.ofFn (control left x)) (by simpa) .ab

theorem every (h : k ≥ 5) (left) (x : Word k) :
    ∃ y, if left then occurs x y else occurs y x := by
  have t := many h left x
  have g : 0 < (choicesFor left x).card := lt_of_lt_of_le
    (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) t
  simpa [choicesFor,Finset.Nonempty] using card_pos.mp g

end
end SnarkCovers.Flower

/-! ## Binomial -/
/-! Distribution of mixed positions in ternary direction words. -/
set_option autoImplicit false
namespace SnarkCovers.Flower
open Finset

variable {k : Nat}

def zeros (s : Fin k → C) := (univ.filter (fun i => s i = 0)).card

theorem zeros_succ (s : Fin (k+1) → C) :
    zeros s = (if s 0 = 0 then 1 else 0) + zeros (fun i : Fin k => s i.succ) := by
  simp only [zeros, card_filter]
  exact Fin.sum_univ_succ _

theorem zeros_le (s : Fin k → C) : zeros s ≤ k := by
  exact (card_filter_le _ _).trans (by simp)

private def slice (k r : Nat) :=
  (univ.filter (fun s : Fin k → C => zeros s = r)).card

private theorem split_slice (k r : Nat) :
    slice (k+1) r =
      (∑ t : Fin k → C, if 1 + zeros t = r then 1 else 0) + slice k r + slice k r := by
  have three (f : C → Nat) : (∑ a, f a) = f 0 + f 1 + f 2 := by
    simp only [C, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      ← add_assoc]
    rfl
  simp only [slice, card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => C)).sum_comp, Fintype.sum_prod_type, three]
  simp only [Fin.consEquiv_apply, zeros_succ, Fin.cons_zero, Fin.cons_succ,
    show (1:C) ≠ 0 by decide, show (2:C) ≠ 0 by decide, ↓reduceIte, zero_add]

/-- Choose the mixed positions and assign signs freely to the rest. -/
theorem zeros_count (k r : Nat) :
    (univ.filter (fun s : Fin k → C => zeros s = r)).card = k.choose r * 2^(k-r) := by
  change slice k r = _
  induction k generalizing r with
  | zero =>
    cases r with
    | zero => simp [slice, zeros]
    | succ r => simp [slice, zeros, Nat.choose_eq_zero_of_lt (Nat.succ_pos r)]
  | succ k ih =>
    rw [split_slice, ih]
    cases r with
    | zero =>
      simp [pow_succ, Nat.mul_two]
    | succ r =>
      have one : (∑ t : Fin k → C, if 1 + zeros t = r+1 then 1 else 0) = slice k r := by
        rw [slice, card_filter]
        simp only [Nat.add_comm 1, Nat.add_right_cancel_iff]
      rw [one, ih, Nat.choose_succ_succ, Nat.succ_sub_succ]
      by_cases h : r < k
      · rw [show k-r = k-(r+1)+1 by omega, pow_succ]
        ring
      · rw [Nat.choose_eq_zero_of_lt (show k < r+1 by omega)]
        simp

theorem eligible (k : Nat) :
    (univ.filter (fun s : Fin k → C => 3 ≤ zeros s)).card =
      ∑ r ∈ Finset.Icc 3 k, k.choose r * 2^(k-r) := by
  have byWord (s : Fin k → C) : (if 3 ≤ zeros s then 1 else 0) =
      ∑ r ∈ Finset.Icc 3 k, if zeros s = r then 1 else 0 := by
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_Icc, zeros_le s]
  rw [card_filter]
  simp only [byWord]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← card_filter]
  exact zeros_count k r

end SnarkCovers.Flower

/-! ## Contact -/
/-!
A bridge between the concrete link positions and the optional switches.
At any prefix keep the possible pair types and the subsequence progress
for each of the three possible endpoints. The finite table below checks
closure of these records under the four sign choices. The induction is
over words of arbitrary length.
-/
set_option autoImplicit false
namespace SnarkCovers.Flower
open List Rails Rails.Rail
variable {k : Nat}

/-- Start at r, visit the current residue before each step, and return
the list of visits together with the endpoint (not a second seam visit). -/
def trail (r : C) : List Bool → List Bool → List C × C
  | d :: ds, s :: ss =>
    let z := trail (turn r d - turn 0 s) ds ss
    (r :: z.1, z.2)
  | _, _ => ([],r)

/-- Relative to the fixed point -t, name the two other residues a and b. -/
def rail (t u : C) : Rail :=
  if u+t = 0 then c else if u+t = 1 then a else b

theorem rail_reflect : ∀ t u : C, some (rail t (t-u)) = reflect (some (rail t u)) := by
  decide +kernel

def visits (d s : Word k) : List Rail :=
  let z := trail 0 (List.ofFn d) (List.ofFn s)
  z.1.map (rail z.2)

def contactCondition (d s : Word k) :=
  [a,b,a] <+ visits d s ∨ [b,a,b] <+ visits d s

private inductive Progress where
  | noneYet | seenA | seenB | seenAB | seenBA | won
  deriving DecidableEq

open Progress

private def push : Progress → Rail → Progress
  | noneYet, a => seenA
  | noneYet, b => seenB
  | seenA, b => seenAB
  | seenB, a => seenBA
  | seenAB, a | seenBA, b => won
  | p, _ => p

private def finish : Progress → List Rail → Prop
  | noneYet, l => [a,b,a] <+ l ∨ [b,a,b] <+ l
  | seenA, l => [b,a] <+ l
  | seenB, l => [a,b] <+ l
  | seenAB, l => a ∈ l
  | seenBA, l => b ∈ l
  | won, _ => True

private theorem finish_step (p : Progress) (u : Rail) (l : List Rail) :
    finish p (u :: l) ↔ finish (push p u) l := by
  have i (h : [a,b,a] <+ l) : [a,b] <+ l :=
    (show [a,b] <+ [a,b,a] by decide).trans h
  have j (h : [b,a,b] <+ l) : [b,a] <+ l :=
    (show [b,a] <+ [b,a,b] by decide).trans h
  have h (t : [a,b,a] <+ l) : [b,a] <+ l :=
    (show [b,a] <+ [a,b,a] by decide).trans t
  have g (t : [b,a,b] <+ l) : [a,b] <+ l :=
    (show [a,b] <+ [b,a,b] by decide).trans t
  have v (t : [a,b] <+ l) : b ∈ l := t.subset (by simp)
  have w (t : [b,a] <+ l) : a ∈ l := t.subset (by simp)
  cases p <;> cases u <;> simp [finish, push, List.sublist_cons_iff] <;> grind

private theorem finish_nil (p : Progress) : finish p [] ↔ p = won := by
  cases p <;> simp [finish]

private structure Record where
  q : Deficit.State
  r : C
  zero : Progress
  one : Progress
  two : Progress
  deriving DecidableEq

private def getP (z : Record) (t : C) :=
  if t = 0 then z.zero else if t = 1 then z.one else z.two

private def advance (z : Record) (d s : Bool) : Record :=
  ⟨if xor d s then Deficit.jump z.q d else z.q, turn z.r d - turn 0 s,
   push z.zero (rail 0 z.r), push z.one (rail 1 z.r), push z.two (rail 2 z.r)⟩

private theorem advance_get (z : Record) (d s : Bool) (t : C) :
    getP (advance z d s) t = push (getP z t) (rail t z.r) := by
  fin_cases t <;> rfl

-- Each row stores the reachable label set, current residue, progress
-- for t = 0,1,2, and successors for (+,-), (-,+) and equal signs.
open Deficit.State
private def certificate (j : Fin 55) : Record × Fin 55 × Fin 55 × Fin 55 :=
  match j.val with
  | 0 => (⟨s0,0,noneYet,noneYet,noneYet⟩,1,2,3)
  | 1 => (⟨s1,2,noneYet,seenA,seenB⟩,4,5,6)
  | 2 => (⟨s2,1,noneYet,seenA,seenB⟩,7,8,9)
  | 3 => (⟨s0,0,noneYet,seenA,seenB⟩,1,2,3)
  | 4 => (⟨s3,1,seenB,seenA,seenBA⟩,10,11,12)
  | 5 => (⟨s4,0,seenB,seenA,seenBA⟩,13,14,15)
  | 6 => (⟨s1,2,seenB,seenA,seenBA⟩,4,5,6)
  | 7 => (⟨s5,0,seenA,seenAB,seenB⟩,16,17,18)
  | 8 => (⟨s6,2,seenA,seenAB,seenB⟩,19,20,21)
  | 9 => (⟨s2,1,seenA,seenAB,seenB⟩,7,8,9)
  | 10 => (⟨s7,0,seenBA,seenAB,seenBA⟩,22,23,24)
  | 11 => (⟨s8,2,seenBA,seenAB,seenBA⟩,25,26,27)
  | 12 => (⟨s3,1,seenBA,seenAB,seenBA⟩,10,11,12)
  | 13 => (⟨s9,2,seenB,seenA,won⟩,14,15,13)
  | 14 => (⟨s10,1,seenB,seenA,won⟩,28,29,30)
  | 15 => (⟨s4,0,seenB,seenA,won⟩,13,14,15)
  | 16 => (⟨s11,2,seenA,won,seenB⟩,31,32,33)
  | 17 => (⟨s12,1,seenA,won,seenB⟩,18,16,17)
  | 18 => (⟨s5,0,seenA,won,seenB⟩,16,17,18)
  | 19 => (⟨s13,1,seenAB,seenAB,seenBA⟩,26,27,25)
  | 20 => (⟨s14,0,seenAB,seenAB,seenBA⟩,34,35,36)
  | 21 => (⟨s6,2,seenAB,seenAB,seenBA⟩,19,20,21)
  | 22 => (⟨s15,2,seenBA,won,won⟩,37,38,39)
  | 23 => (⟨s16,1,seenBA,won,won⟩,40,41,23)
  | 24 => (⟨s7,0,seenBA,won,won⟩,22,23,24)
  | 25 => (⟨s13,1,won,seenAB,seenBA⟩,26,27,25)
  | 26 => (⟨s17,0,won,seenAB,seenBA⟩,42,43,44)
  | 27 => (⟨s8,2,won,seenAB,seenBA⟩,25,26,27)
  | 28 => (⟨s18,0,seenBA,seenAB,won⟩,41,23,40)
  | 29 => (⟨s16,2,seenBA,seenAB,won⟩,45,46,47)
  | 30 => (⟨s10,1,seenBA,seenAB,won⟩,28,29,30)
  | 31 => (⟨s19,1,seenAB,won,seenBA⟩,48,49,50)
  | 32 => (⟨s20,0,seenAB,won,seenBA⟩,34,51,52)
  | 33 => (⟨s11,2,seenAB,won,seenBA⟩,31,32,33)
  | 34 => (⟨s19,2,seenAB,won,won⟩,51,52,34)
  | 35 => (⟨s21,1,seenAB,won,won⟩,38,53,54)
  | 36 => (⟨s14,0,seenAB,won,won⟩,34,35,36)
  | 37 => (⟨s22,1,won,won,won⟩,38,42,37)
  | 38 => (⟨s23,0,won,won,won⟩,42,43,38)
  | 39 => (⟨s15,2,won,won,won⟩,37,38,39)
  | 40 => (⟨s18,0,seenBA,won,won⟩,41,23,40)
  | 41 => (⟨s23,2,seenBA,won,won⟩,43,38,42)
  | 42 => (⟨s23,2,won,won,won⟩,43,38,42)
  | 43 => (⟨s23,1,won,won,won⟩,38,42,43)
  | 44 => (⟨s17,0,won,won,won⟩,42,43,44)
  | 45 => (⟨s18,1,won,seenAB,won⟩,46,47,45)
  | 46 => (⟨s23,0,won,seenAB,won⟩,42,43,38)
  | 47 => (⟨s16,2,won,seenAB,won⟩,45,46,47)
  | 48 => (⟨s23,0,won,won,seenBA⟩,42,43,38)
  | 49 => (⟨s20,2,won,won,seenBA⟩,50,48,49)
  | 50 => (⟨s19,1,won,won,seenBA⟩,48,49,50)
  | 51 => (⟨s23,1,seenAB,won,won⟩,38,42,43)
  | 52 => (⟨s20,0,seenAB,won,won⟩,34,51,52)
  | 53 => (⟨s22,2,won,won,won⟩,43,38,53)
  | _ => (⟨s21,1,won,won,won⟩,38,53,54)

private def node (j : Fin 55) := (certificate j).1

private def follow (j : Fin 55) (d s : Bool) : Fin 55 :=
  let next := (certificate j).2
  if d = s then next.2.2 else if d then next.1 else next.2.1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem check :
    ∀ j : Fin 55, (Deficit.rejects (node j).q [] [] = false ↔ getP (node j) (node j).r = won) ∧
      ∀ d s : Bool, node (follow j d s) = advance (node j) d s := by
  decide +kernel

private theorem read (j : Fin 55) (ds ss : List Bool) (e : ds.length = ss.length) :
    Deficit.rejects (node j).q ds (List.zipWith xor ds ss) = false ↔
      let z := trail (node j).r ds ss
      finish (getP (node j) z.2) (z.1.map (rail z.2)) := by
  induction ds generalizing j ss with
  | nil =>
    have hs : ss = [] := by simpa using e.symm
    subst ss
    simp only [List.zipWith, trail, List.map_nil, finish_nil]
    exact (check j).1
  | cons d ds ih =>
    cases ss with
    | nil => simp at e
    | cons s ss =>
      have u := ih (follow j d s) ss (Nat.succ.inj e)
      rw [(check j).2 d s] at u
      simp only [advance_get] at u
      simp only [List.zipWith, trail, List.map_cons, finish_step]
      cases d <;> cases s <;>
        simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
          Deficit.active, Deficit.inactive] <;> exact u

theorem contact (d s : Word k) :
    Four.accepts .ab (List.ofFn d) (List.ofFn (fun i => xor (d i) (s i))) = true ↔
      contactCondition d s := by
  have z : List.zipWith xor (List.ofFn d) (List.ofFn s) =
      List.ofFn (fun i => xor (d i) (s i)) := by
    induction k with
    | zero => rfl
    | succ n ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons]
      exact congrArg (List.cons _) (ih _ _)
  have h := read 0 (List.ofFn d) (List.ofFn s) (by simp)
  have g : ∀ t, getP (node 0) t = noneYet := by decide +kernel
  simp only [z, g] at h
  change Deficit.rejects s0 _ _ = false ↔ contactCondition d s at h
  simpa [Deficit.rejects, Deficit.types] using h

theorem contact_closes (d s : Word k) :
    Four.accepts .ab (List.ofFn d) (List.ofFn (fun i => xor (d i) (s i))) = true ↔
      Rails.closes (visits d s) := (contact d s).trans (Rails.criterion _).symm

end SnarkCovers.Flower

/-! ## Mixed -/
/-! Mixed and pure transitions on six labelled links. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical

def sixClass (x : Row 6) := Six.classify (List.ofFn x)
def start6 : Row 6 := ![0,0,1,1,2,2]

private theorem asList (x : Row 6) :
    List.ofFn x = [x 0,x 1,x 2,x 3,x 4,x 5] := by
  simp only [List.ofFn_succ, List.ofFn_zero]
  rfl

private theorem freq_list {n : Nat} (x : Row n) (a : C) :
    (List.ofFn x).count a = freq x a := by
  induction n with
  | zero => simp [freq]
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, ih]
    unfold freq
    rw [Fin.sum_univ_succ (fun j => if x j = a then 1 else 0)]
    simp [Nat.add_comm]

private theorem balanced (x : Row 6) (hx : good x) :
    Six.balanced (List.ofFn x) = true := by
  have e : ∀ i, freq x i = 2 := hx
  simp only [Six.balanced, freq_list, e]
  decide

theorem six_terminal (x : Row 6) (hx : good x) :
    sixClass x = 0 ↔ ∃ a : C, x = reflRow a start6 := by
  have t : Six.test (List.ofFn x) = true := by rw [asList]; exact Six.check_rows _ _ _ _ _ _
  simp only [Six.test, balanced x hx, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    beq_iff_eq] at t
  have tt := Bool.eq_iff_iff.mp t.2
  simp only [beq_iff_eq, Bool.or_eq_true] at tt
  have e : sixClass x = 0 ↔
      List.ofFn x = List.ofFn (reflRow 0 start6) ∨
      List.ofFn x = List.ofFn (reflRow 1 start6) ∨
      List.ofFn x = List.ofFn (reflRow 2 start6) := by
    rw [or_assoc] at tt
    exact tt
  simp only [List.ofFn_injective.eq_iff] at e
  rw [e]
  constructor
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨a,h⟩
    fin_cases a
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

theorem six_shift (x : Row 6) (a : C) (_hx : good x) :
    sixClass (shift a x) = sixClass x := by
  have i : ∀ b c r : C, Six.code (b+r) (c+r) = Six.code b c + r := by decide +kernel
  have j : ∀ b c r : C, (b+r == c+r+2) = (b == c+2) := by decide +kernel
  have k : ∀ b c r : C, (b+r == c+r) = (b == c) := by decide +kernel
  simp only [sixClass, asList, shift, Six.classify, i,j,k,bne]

private theorem extreme (x y : Row 6) (h : step x y) :
    (stats x y).pos = 0 ∨ (stats x y).pos = 3 ∨ (stats x y).pos = 6 := by
  have e := Turns.six_form _ (six_local h)
  have r := six_local h
  unfold Turns.six at r
  omega

private theorem pure_shift (x : Row 6) (a : C) (hx : good x) (ha : a ≠ 0) :
    step x (shift a x) ∧ kind6 x (shift a x) = a := by
  have s : spoke x (shift a x) = shift (-a) x := by
    have u : ∀ b c : C, third b (b+c) = b+(-c) := by decide +kernel
    exact funext fun _ => u _ _
  refine ⟨⟨hx,(good_shift _ _).mpr hx,?_,s.symm ▸ (good_shift x (-a)).mpr hx⟩,?_⟩
  · intro j h
    exact ha (add_left_cancel (show x j + a = x j + 0 by rw [add_zero]; exact h.symm))
  · rw [kind6, pos_count]
    fin_cases a
    · exact (ha rfl).elim
    · simp [hits, shift]
    · simp [hits, shift]

theorem six_pure (x y : Row 6) (a : C) (hx : good x) (ha : a ≠ 0) :
    step x y ∧ kind6 x y = a ↔ y = shift a x := by
  constructor
  · rintro ⟨h,rfl⟩
    have e := extreme x y h
    rcases e with e|e|e
    · have z := e
      rw [pos_count, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at z
      funext j
      have g := z j (mem_univ j)
      have f : ∀ b c : C, b ≠ c → (if c=b+1 then 1 else 0) = 0 → c = b+2 := by
        decide +kernel
      simp only [shift, kind6, e, ↓reduceIte]
      exact f _ _ (h.2.2.1 j) g
    · simp [kind6, e] at ha
    · have z : ∑ j, hits x y j = ∑ _ : Fin 6, (1:Nat) := by
        rw [← pos_count, e]; simp
      rw [sum_eq_sum_iff_of_le (fun i _ => by unfold hits; split <;> omega)] at z
      funext j
      have g := z j (mem_univ j)
      simp [hits] at g
      simpa [shift, kind6, e] using g
  · rintro rfl
    exact pure_shift x a hx ha

-- A mixed step has one positive turn out of each source. Conversely,
-- these three margins force the other turns and every outgoing margin.
private theorem mixed (x y : Row 6) (hx : good x) :
    step x y ∧ kind6 x y = 0 ↔
      (∀ j, x j ≠ y j) ∧ (∀ a : C, tally x y a (a+1) = 1) := by
  have e : (∀ a : C, tally x y a (a+1) = 1) ↔
      (stats x y).x = 1 ∧ (stats x y).y = 1 ∧ (stats x y).z = 1 := by
    constructor
    · intro h; exact ⟨h 0,h 1,h 2⟩
    · rintro ⟨a,b,c⟩ i
      fin_cases i
      · exact a
      · exact b
      · exact c
  rw [e]
  constructor
  · rintro ⟨h,t⟩
    have q := Turns.six_form _ (six_local h)
    refine ⟨h.2.2.1,?_⟩
    unfold kind6 at t
    split_ifs at t <;> first | contradiction | omega
  · rintro ⟨h,t⟩
    have p := rows x y h
    have f : freq x 0 = 2 ∧ freq x 1 = 2 ∧ freq x 2 = 2 := ⟨hx 0,hx 1,hx 2⟩
    have g (z : Row 6) (a : freq z 0 = 2) (b : freq z 1 = 2) (c : freq z 2 = 2) :
        good z := by
      intro i
      change freq z i = 2
      fin_cases i
      · exact a
      · exact b
      · exact c
    refine ⟨⟨hx,g y (by omega) (by omega) (by omega),h,
      g _ (by omega) (by omega) (by omega)⟩,?_⟩
    simp [kind6, Turns.pos, t.1,t.2.1,t.2.2]

-- Generate exactly those target rows with the prescribed remaining
-- number of positive turns at each source.
private def spend (r : C → Nat) (a : C) (u : C) := if u = a then r u - 1 else r u

private def gen (r : C → Nat) : List C → List (List C)
  | [] => if r 0 = 0 ∧ r 1 = 0 ∧ r 2 = 0 then [[]] else []
  | a :: l => ((gen r l).map ((a+2) :: ·)) ++
      (if r a = 0 then [] else (gen (spend r a) l).map ((a+1) :: ·))

private theorem gen_cons (r : C → Nat) (a b : C) (x y : List C) :
    b :: y ∈ gen r (a :: x) ↔
      (b = a+2 ∧ y ∈ gen r x) ∨
      (b = a+1 ∧ r a ≠ 0 ∧ y ∈ gen (spend r a) x) := by
  by_cases h : r a = 0 <;> simp [gen,h,eq_comm,and_comm]

private theorem gen_mem {n : Nat} (r : C → Nat) (x y : Row n) :
    List.ofFn y ∈ gen r (List.ofFn x) ↔
      (∀ i, x i ≠ y i) ∧ (∀ u, tally x y u (u+1) = r u) := by
  induction n generalizing r with
  | zero =>
    simp only [List.ofFn_zero, gen]
    split
    · rename_i h
      refine iff_of_true (by simp) ⟨by simp,?_⟩
      intro u
      fin_cases u <;> simp [tally,h.1,h.2.1,h.2.2]
    · rename_i h
      refine iff_of_false (by simp) ?_
      rintro ⟨_,f⟩
      simp [tally] at f
      exact h ⟨(f 0).symm,(f 1).symm,(f 2).symm⟩
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, gen_cons, ih, ih,
      Fin.forall_fin_succ (P := fun i => x i ≠ y i)]
    let t (u : C) := tally (fun i : Fin n => x i.succ) (fun i => y i.succ) u (u+1)
    have a (u : C) : tally x y u (u+1) =
        (if x 0 = u ∧ y 0 = u+1 then 1 else 0) + t u :=
      Fin.sum_univ_succ _
    simp only [a]
    have d : ∀ v w : C, v ≠ w ↔ w = v+2 ∨ w = v+1 := by decide +kernel
    have f : x 0 + 2 ≠ x 0 + 1 := (show ∀ v : C, v+2 ≠ v+1 by decide +kernel) _
    rw [d (x 0)]
    constructor
    · rintro (⟨b,g,z⟩|⟨b,h,g,z⟩)
      · refine ⟨⟨.inl b,g⟩,fun u => ?_⟩
        have k : t u = r u := z u
        by_cases p : x 0 = u
        · subst u; simp [b,f,k]
        · simp [p,k]
      · refine ⟨⟨.inr b,g⟩,fun u => ?_⟩
        have k : t u = spend r (x 0) u := z u
        by_cases p : x 0 = u
        · subst u
          simp [b,k,spend]
          omega
        · simp [p,k,spend,Ne.symm p]
    · rintro ⟨⟨b|b,g⟩,z⟩
      · refine .inl ⟨b,g,fun u => ?_⟩
        change t u = r u
        by_cases p : x 0 = u
        · subst u; simpa [b,f] using z (x 0)
        · simpa [p] using z u
      · have p := z (x 0)
        simp [b] at p
        refine .inr ⟨b,by omega,g,fun u => ?_⟩
        change t u = spend r (x 0) u
        by_cases q : x 0 = u
        · subst u; simp [spend]; omega
        · simpa [q,spend,Ne.symm q] using z u

private theorem gen_length (r : C → Nat) (l k : List C) (h : k ∈ gen r l) :
    k.length = l.length := by
  induction l generalizing k r with
  | nil =>
    rw [gen] at h
    split at h
    · simp at h; simp [h]
    · simp at h
  | cons a l ih =>
    rw [gen, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨w,g,rfl⟩ := List.mem_map.mp h
      simp [ih _ _ g]
    · split at h
      · simp at h
      obtain ⟨w,g,rfl⟩ := List.mem_map.mp h
      simp [ih _ _ g]

private theorem gen_unique (r : C → Nat) (l : List C) : (gen r l).Nodup := by
  induction l generalizing r with
  | nil => rw [gen]; split <;> simp
  | cons a l ih =>
    have inj (u : C) : Function.Injective (fun z : List C => u :: z) := by
      intro z t h
      exact (List.cons.inj h).2
    rw [gen]
    split
    · rw [List.append_nil]; exact (ih r).map (inj _)
    · refine List.nodup_append.mpr ⟨(ih r).map (inj _), (ih _).map (inj _), ?_⟩
      intro z hz t ht
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
      intro eq
      exact (show ∀ x : C, x+2 ≠ x+1 by decide +kernel) a (List.cons.inj eq).1

private def mixedRows (l : List C) := gen (fun _ => 1) l

private def valid (x : List C) : Bool :=
  let classes := (mixedRows x).map Six.classify
  !Six.balanced x || (Six.histogram classes == Six.row (Six.classify x) &&
    classes.all (fun c => decide (c < 5)))

set_option maxHeartbeats 12000000 in
private theorem all_rows : ∀ a b c d e f : C, valid [a,b,c,d,e,f] = true := by
  decide +kernel

private theorem weighted (l : List Nat) (v : Transfer.V) (h : ∀ i ∈ l, i < 5) :
    (l.map (Six.atClass v)).sum = Six.dot (Six.histogram l) v := by
  induction l with
  | nil => simp [Six.dot, Six.histogram]
  | cons i l ih =>
    have g := h i (by simp)
    rw [List.map_cons, List.sum_cons, ih (by intro j hj; exact h j (by simp [hj]))]
    have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl <;>
      simp [Six.atClass, Six.dot, Six.histogram, Nat.add_mul] <;> omega

theorem six_mixed_sum (x : Row 6) (hx : good x) (v : Transfer.V) :
    (∑ y : Row 6, if step x y ∧ kind6 x y = 0 then Six.atClass v (sixClass y) else 0) =
      Six.atClass (Transfer.step6 0 v) (sixClass x) := by
  let l := mixedRows (List.ofFn x)
  have mem (y : Row 6) : List.ofFn y ∈ l ↔ step x y ∧ kind6 x y = 0 :=
    (gen_mem _ _ _).trans (mixed x y hx).symm
  have r : valid (List.ofFn x) = true := by rw [asList]; exact all_rows _ _ _ _ _ _
  simp only [valid, balanced x hx, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at r
  rw [← Finset.sum_filter]
  calc
    _ = ∑ z ∈ l.toFinset, Six.atClass v (Six.classify z) := by
      refine Finset.sum_bij (fun y _ => List.ofFn y) ?_ ?_ ?_ (by intros; rfl)
      · intro y h
        exact List.mem_toFinset.mpr ((mem y).mpr (mem_filter.mp h).2)
      · intro y _ t _ g; exact List.ofFn_injective g
      · intro z hz
        have h := List.mem_toFinset.mp hz
        have eq : z.length = 6 := (gen_length _ _ _ h).trans List.length_ofFn
        have ex : ∃ y : Row 6, List.ofFn y = z :=
          ⟨_, (List.ofFn_congr eq z.get).symm.trans (List.ofFn_get z)⟩
        obtain ⟨y,rfl⟩ := ex
        exact ⟨y, mem_filter.mpr ⟨mem_univ _,(mem y).mp h⟩,rfl⟩
    _ = ((l.map Six.classify).map (Six.atClass v)).sum := by
      have nd : l.Nodup := gen_unique _ _
      rw [List.sum_toFinset _ nd, List.map_map]
      rfl
    _ = _ := by
      rw [weighted _ v r.2]
      exact (congrArg (fun b => Six.dot b v) r.1).trans (Six.collapse _ _)

end
end SnarkCovers.Flower
