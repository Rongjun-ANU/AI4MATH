-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Components
namespace FiveCDC.J
open Graph
set_option maxHeartbeats 30000000
set_option maxRecDepth 10000

abbrev V := Fin 20
abbrev E := Fin 30
-- Number the four vertices at claw k by 4k,...,4k+3, centre 4k+1.
def ends (e : E) : V × V :=
  match e.val with
  | 0 => (1,0)
  | 1 => (1,2)
  | 2 => (1,3)
  | 3 => (0,4)
  | 4 => (2,6)
  | 5 => (3,7)
  | 6 => (5,4)
  | 7 => (5,6)
  | 8 => (5,7)
  | 9 => (4,8)
  | 10 => (6,10)
  | 11 => (7,11)
  | 12 => (9,8)
  | 13 => (9,10)
  | 14 => (9,11)
  | 15 => (8,12)
  | 16 => (10,14)
  | 17 => (11,15)
  | 18 => (13,12)
  | 19 => (13,14)
  | 20 => (13,15)
  | 21 => (12,16)
  | 22 => (14,18)
  | 23 => (15,19)
  | 24 => (17,16)
  | 25 => (17,18)
  | 26 => (17,19)
  | 27 => (16,0)
  | 28 => (18,3)
  | _ => (19,2)

def star (u : V) : Port → E :=
  match u.val with
  | 0 => fun a => if a = 0 then 0 else if a = 1 then 3 else 27
  | 1 => fun a => if a = 0 then 0 else if a = 1 then 1 else 2
  | 2 => fun a => if a = 0 then 1 else if a = 1 then 4 else 29
  | 3 => fun a => if a = 0 then 2 else if a = 1 then 5 else 28
  | 4 => fun a => if a = 0 then 3 else if a = 1 then 6 else 9
  | 5 => fun a => if a = 0 then 6 else if a = 1 then 7 else 8
  | 6 => fun a => if a = 0 then 4 else if a = 1 then 7 else 10
  | 7 => fun a => if a = 0 then 5 else if a = 1 then 8 else 11
  | 8 => fun a => if a = 0 then 9 else if a = 1 then 12 else 15
  | 9 => fun a => if a = 0 then 12 else if a = 1 then 13 else 14
  | 10 => fun a => if a = 0 then 10 else if a = 1 then 13 else 16
  | 11 => fun a => if a = 0 then 11 else if a = 1 then 14 else 17
  | 12 => fun a => if a = 0 then 15 else if a = 1 then 18 else 21
  | 13 => fun a => if a = 0 then 18 else if a = 1 then 19 else 20
  | 14 => fun a => if a = 0 then 16 else if a = 1 then 19 else 22
  | 15 => fun a => if a = 0 then 17 else if a = 1 then 20 else 23
  | 16 => fun a => if a = 0 then 21 else if a = 1 then 24 else 27
  | 17 => fun a => if a = 0 then 24 else if a = 1 then 25 else 26
  | 18 => fun a => if a = 0 then 22 else if a = 1 then 25 else 28
  | _ => fun a => if a = 0 then 23 else if a = 1 then 26 else 29
def meets (e f : E) := decide ((ends e).1 = (ends f).1 ∨ (ends e).1 = (ends f).2 ∨
  (ends e).2 = (ends f).1 ∨ (ends e).2 = (ends f).2)
theorem incidence : ∀ e : E, ∀ v : V, (∃ i, star v i = e) ↔
    v = (ends e).1 ∨ v = (ends e).2 := by decide +kernel

theorem common {e f : E} (h : meets e f = true) : ∃ v i j, star v i = e ∧ star v j = f := by
  have k : ∃ v, (v = (ends e).1 ∨ v = (ends e).2) ∧ (v = (ends f).1 ∨ v = (ends f).2) := by
    rcases of_decide_eq_true h with a|a|a|a
    · exact ⟨_,.inl rfl,.inl a⟩
    · exact ⟨_,.inl rfl,.inr a⟩
    · exact ⟨_,.inr rfl,.inl a⟩
    · exact ⟨_,.inr rfl,.inr a⟩
  obtain ⟨v,l,r⟩ := k
  obtain ⟨i,a⟩ := (incidence e v).mpr l
  obtain ⟨j,b⟩ := (incidence f v).mpr r
  exact ⟨v,i,j,a,b⟩

def chain : E → List E → Bool
  | _,[] => true
  | e,f::l => meets e f && chain f l

theorem constant {x y : Bits E} (h : Closed star x y) (e : E) (l : List E)
    (w : chain e l = true) (s : ∀ f ∈ e::l, x f = true) : ∀ f ∈ e::l, y f = y e := by
  induction l generalizing e with
  | nil => simp
  | cons a l ih =>
    obtain ⟨t,k⟩ := Bool.and_eq_true _ _ |>.mp w
    obtain ⟨v,i,j,r,b⟩ := common t
    subst e a
    have eq : y (star v j) = y (star v i) := Bool.eq_iff_iff.mpr
      ⟨fun p => h v j i p (s _ (by simp)),fun p => h v i j p (s _ (by simp))⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · rfl
    · exact (ih _ k (fun g hg => s g (List.mem_cons_of_mem _ hg)) f hf).trans eq

def cert (x : Bits E) (l : List E) : Prop :=
  (match l with | [] => false | e::r => chain e r) = true ∧ ∀ f, x f = true ↔ f ∈ l
instance (x : Bits E) (l : List E) : Decidable (cert x l) := by unfold cert; infer_instance

theorem sound {x : Bits E} {l : List E} (v : (code star).even x) (h : cert x l) :
    Circuit (code star) x := by
  cases l with
  | nil => exact False.elim (Bool.noConfusion h.1)
  | cons e l =>
    have s : ∀ f ∈ e::l, x f = true := fun f => (h.2 f).mpr
    have n := s e (by simp)
    refine ⟨v,fun z => by rw [z] at n; contradiction,?_⟩
    intro y ev sub nz
    have k := constant ((closed_iff v sub).mpr ev) e l h.1 s
    have a : y e = true := by
      by_contra t
      apply nz; funext i
      exact Bool.eq_false_iff.mpr fun b => t ((k i ((h.2 i).mp (sub _ b))).symm.trans b)
    funext i
    exact Bool.eq_iff_iff.mpr ⟨sub i,fun b => (k i ((h.2 i).mp b)).trans a⟩

def mask (s : Fin 4) (i : Col) : ℕ :=
  match s.val,i.val with
  | 0,0 => 886646
  | 0,1 => 94551424
  | 0,2 => 410476549
  | 0,3 => 735576280
  | 0,4 => 905992747
  | 1,0 => 1477366
  | 1,1 => 56745344
  | 1,2 => 500695400
  | 1,3 => 682582019
  | 1,4 => 905983517
  | 2,0 => 1784365
  | 2,1 => 114656960
  | 2,2 => 409731507
  | 2,3 => 755002712
  | 2,4 => 866308102
  | 3,0 => 1791515
  | 3,1 => 114199360
  | 3,2 => 453012712
  | 3,3 => 682885557
  | 3,4 => 895594502
  | _,_ => 0
def A (s : Fin 4) : Lab E := fun i e => (mask s i).testBit e.val

-- i = j lists a face. For i < j this lists the symmetric difference.
def trail (s : Fin 4) (i j : Col) : List E :=
  match s.val,i.val,j.val with
  | 0,0,0 => [1,4,10,16,19,18,15,9,6,8,5,2]
  | 0,0,1 => [1,4,7,6,9,12,13,16,19,18,21,24,26,23,17,11,5,2]
  | 0,0,2 => [0,27,21,15,9,6,8,5,28,22,19,20,17,14,13,10,4,1]
  | 0,0,3 => [1,29,23,20,18,15,9,3,27,24,25,22,16,10,7,8,5,2]
  | 0,0,4 => [0,3,6,8,11,14,12,15,18,19,16,10,4,29,26,25,28,2]
  | 0,1,1 => [7,10,13,12,15,21,24,26,23,17,11,8]
  | 0,1,2 => [0,27,24,26,23,20,18,15,12,14,11,8,7,10,16,22,28,2]
  | 0,1,3 => [3,6,8,11,17,20,19,22,25,26,29,4,10,13,12,15,21,27]
  | 0,1,4 => [0,3,9,15,21,24,25,28,5,8,7,10,13,14,17,23,29,1]
  | 0,2,2 => [0,27,21,18,20,17,14,13,16,22,28,2]
  | 0,2,3 => [0,3,6,7,4,29,23,17,14,13,16,19,18,21,24,25,28,2]
  | 0,2,4 => [1,29,26,25,22,16,13,12,9,3,27,21,18,20,17,11,5,2]
  | 0,3,3 => [3,6,7,4,29,23,20,19,22,25,24,27]
  | 0,3,4 => [0,27,24,26,23,20,19,22,28,5,11,14,12,9,6,7,4,1]
  | 0,4,4 => [0,3,9,12,14,11,5,28,25,26,29,1]
  | 1,0,0 => [1,4,7,6,9,15,18,20,17,11,5,2]
  | 1,0,1 => [1,4,10,16,22,25,24,21,18,20,17,14,12,9,6,8,5,2]
  | 1,0,2 => [1,4,7,8,11,17,23,26,24,27,3,9,15,18,19,22,28,2]
  | 1,0,3 => [0,27,21,15,9,6,7,4,29,23,20,19,16,13,14,11,5,2]
  | 1,0,4 => [0,3,6,7,10,13,12,15,18,20,17,11,5,28,25,26,29,1]
  | 1,1,1 => [7,10,16,22,25,24,21,15,12,14,11,8]
  | 1,1,2 => [3,6,7,10,16,19,20,23,26,25,28,5,11,14,12,15,21,27]
  | 1,1,3 => [0,27,24,25,22,19,18,15,12,13,10,7,8,11,17,23,29,1]
  | 1,1,4 => [0,3,9,15,21,24,26,29,4,7,8,11,14,13,16,22,28,2]
  | 1,2,2 => [3,6,8,5,28,22,19,20,23,26,24,27]
  | 1,2,3 => [0,3,6,8,5,28,22,16,13,14,17,20,18,21,24,26,29,1]
  | 1,2,4 => [0,27,24,25,22,19,20,23,29,4,10,13,12,9,6,8,5,2]
  | 1,3,3 => [0,27,21,18,19,16,13,14,17,23,29,1]
  | 1,3,4 => [1,4,10,16,19,18,21,27,3,9,12,14,17,23,26,25,28,2]
  | 1,4,4 => [0,3,9,12,13,10,4,29,26,25,28,2]
  | 2,0,0 => [0,3,9,12,13,16,19,20,17,11,5,2]
  | 2,0,1 => [0,3,6,7,10,13,12,15,18,19,22,25,26,23,17,11,5,2]
  | 2,0,2 => [1,4,7,8,11,17,20,18,21,27,3,9,12,13,16,22,28,2]
  | 2,0,3 => [0,27,24,26,29,4,10,16,19,20,17,14,12,9,6,8,5,2]
  | 2,0,4 => [0,3,9,15,21,24,25,28,5,11,14,13,16,19,20,23,29,1]
  | 2,1,1 => [6,9,15,18,20,23,26,25,22,16,10,7]
  | 2,1,2 => [0,27,21,15,9,6,8,5,28,25,26,23,20,19,16,10,4,1]
  | 2,1,3 => [3,9,15,18,20,23,29,4,7,8,11,14,13,16,22,25,24,27]
  | 2,1,4 => [1,29,26,24,21,18,20,17,14,12,9,6,7,10,16,22,28,2]
  | 2,2,2 => [0,27,21,18,19,22,28,5,8,7,4,1]
  | 2,2,3 => [0,3,6,7,10,13,14,11,5,28,22,19,18,21,24,26,29,1]
  | 2,2,4 => [0,27,24,25,22,19,18,15,12,14,17,23,29,4,7,8,5,2]
  | 2,3,3 => [3,6,8,11,14,13,10,4,29,26,24,27]
  | 2,3,4 => [1,4,10,13,12,15,21,27,3,6,8,11,17,23,26,25,28,2]
  | 2,4,4 => [1,29,23,17,14,12,15,21,24,25,28,2]
  | 3,0,0 => [0,3,9,12,14,17,20,19,16,10,4,1]
  | 3,0,1 => [0,3,6,8,11,14,12,15,18,20,23,26,25,22,16,10,4,1]
  | 3,0,2 => [0,27,24,25,28,5,11,17,20,19,16,13,12,9,6,7,4,1]
  | 3,0,3 => [1,29,23,17,14,12,9,3,27,21,18,19,16,10,7,8,5,2]
  | 3,0,4 => [0,3,9,15,21,24,26,29,4,10,13,14,17,20,19,22,28,2]
  | 3,1,1 => [6,9,15,18,19,22,25,26,23,17,11,8]
  | 3,1,2 => [3,9,15,18,19,22,28,5,8,7,10,13,14,17,23,26,24,27]
  | 3,1,3 => [0,27,21,15,9,6,7,4,29,26,25,22,19,20,17,11,5,2]
  | 3,1,4 => [1,29,23,17,11,8,6,9,12,13,16,19,18,21,24,25,28,2]
  | 3,2,2 => [3,6,7,10,13,14,11,5,28,25,24,27]
  | 3,2,3 => [0,3,6,8,11,14,13,10,4,29,23,20,18,21,24,25,28,2]
  | 3,2,4 => [1,29,26,25,22,16,10,7,6,3,27,21,15,12,14,11,5,2]
  | 3,3,3 => [0,27,21,18,20,23,29,4,7,8,5,2]
  | 3,3,4 => [0,27,24,26,23,20,18,15,12,13,16,22,28,5,8,7,4,1]
  | 3,4,4 => [1,29,26,24,21,15,12,13,16,22,28,2]
  | _,_,_ => []

theorem good (s : Fin 4) : Valid (code star) (A s) := by
  have k : ∀ r i v, (A r i (star v 0) ^^ A r i (star v 1) ^^ A r i (star v 2)) = false := by decide +kernel
  have t : ∀ r e, weight5 (fun i => A r i e) = 2 := by decide +kernel
  exact ⟨k s, fun e => two_eq.mpr (t s e)⟩

theorem faces : ∀ s i, cert (A s i) (trail s i i) ∧
    ((List.finRange 30).filter (A s i)).length = 12 := by decide +kernel
theorem diffs : ∀ s i j, i < j → cert (diff (A s) i j) (trail s i j) := by decide +kernel

theorem twelve (s : Fin 4) (i : Col) : Circuit (code star) (A s i) ∧
    ((List.finRange 30).filter (A s i)).length = 12 :=
  ⟨sound ((good s).1 i) (faces s i).1,(faces s i).2⟩
theorem frozen (s : Fin 4) : Frozen (code star) (A s) := by
  apply (frozen_iff (good s)).mpr
  have m (i j : Col) (h : i < j) : Circuit (code star) (diff (A s) i j) :=
    sound ((code star).plus ((good s).1 i) ((good s).1 j)) (diffs s i j h)
  intro i j
  rcases lt_trichotomy i j with h|h|h
  · exact .inr (m i j h)
  · subst j; left; funext e; simp [diff,addB,zeroB]
  · right; rw [show diff (A s) i j = diff (A s) j i by funext e; simp [diff,addB,Bool.xor_comm]]
    exact m j i h

def point (s : Fin 4) := state (G := code star) ⟨A s,good s⟩
theorem distinct : Function.Injective point := by
  have d : ∀ s t, s ≠ t → ∀ i, ∃ e, A s i e ≠ A t 0 e := by decide +kernel
  intro s t h
  obtain ⟨σ,q⟩ := state_eq.mp h
  by_contra n
  obtain ⟨e,g⟩ := d s t n (σ 0)
  exact g (congrFun (q 0).symm e)
theorem four_isolated : Function.Injective point ∧ ∀ s y, ¬Adj (point s) y :=
  ⟨distinct, fun s => (isolated_iff (good s)).mpr (frozen s)⟩
end FiveCDC.J
