import SnarkRank.Ring
import SnarkRank.Examples
/-! An explicit 5+13 circuit cover on each fragment makes the ring
inequalities statements about attained minima for every m ≥ 2.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank
open Bl Colour
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 256

theorem least {P : Nat → Prop} (n : Nat) (h : P n) :
    ∃ r, P r ∧ ∀ t, P t → r ≤ t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases less : ∃ t, t < n ∧ P t
    · obtain ⟨t,lt,ht⟩ := less
      exact ih t lt ht
    · exact ⟨n,h,fun t ht => Nat.le_of_not_gt fun lt => less ⟨t,lt,ht⟩⟩

namespace Colour.Cover

def mask (C : Cover m) : BitVec m :=
  (BitVec.ofBoolListLE (List.ofFn fun i => (C.loc i).isSome)).cast (by simp)

theorem mask_bit (C : Cover m) (i : Fin m) :
    C.mask.getLsbD i.val = (C.loc i).isSome := by
  simp only [mask,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]

theorem factor (C : Cover m) {ss} (h : C.valid ss) : (ambient ss).factor C.mask := by
  have t (a b c) (g : C.corner a b c) :
      (C.loc a).isSome = true ∧ (C.loc b).isSome = true ∧ (C.loc c).isSome = false := by
    obtain ⟨hc,i,j,_,ha,hb⟩ := g
    simp [ha,hb,hc]
  intro s hs
  simp only [meets,mask_bit]
  rcases h.1 s hs with e|e|e|e|e|e <;>
    obtain ⟨a,b,c⟩ := t _ _ _ e <;> rw [a,b,c] <;> rfl
end Colour.Cover

theorem minima {m u} {ss : List (Star m)} (C : Cover m) (h : C.valid ss)
    (up : (ambient ss).Admits u) :
    ∃ r o d, Resistance ss r ∧ Oddness ss o ∧ (ambient ss).HasRank d ∧ d ≤ u := by
  obtain ⟨r,h1,h2⟩ := least _ (C.delete h)
  obtain ⟨o,h3,h4⟩ := least (P:=fun n => ∃ B : Cover m, B.valid ss ∧ B.oddCount = n)
    C.oddCount ⟨C,h,rfl⟩
  obtain ⟨d,h5,h6⟩ := least u up
  refine ⟨r,o,d,⟨h1,h2⟩,⟨h3,fun B hb => h4 _ ⟨B,hb,rfl⟩⟩,⟨?_,h5,h6⟩,h6 u up⟩
  cases d with
  | succ d => omega
  | zero =>
    obtain ⟨f,_,ok⟩ := h5
    have hf := C.factor h
    exact (ok _ _ _ hf hf hf (BitVec.eq_of_getLsbD_eq (by intros; omega))).elim

namespace Ring
def loc0 (i : Fin 29) : Option (Fin 2 × Nat) :=
  [none,some (0,0),some (1,0),none,some (1,12),
   none,some (1,1),some (0,3),some (0,1),some (0,2),
   some (0,4),some (1,11),none,some (1,7),some (1,9),
   some (1,3),some (1,6),none,some (1,4),some (1,8),
   none,none,some (1,5),some (1,2),some (1,10),
   none,none,none,none].getD i.val none

def len0 (c : Fin 2) := if c.val = 0 then 5 else 13
def edge0 (c : Fin 2) (j : Nat) : Fin 29 :=
  (if c.val = 0 then [1,8,9,7,10] else [2,6,23,15,18,22,16,13,19,14,24,11,4]).getD j 0

theorem inside (i : Fin 29) (h : 25 ≤ i.val) : loc0 i = none := by decide +revert

theorem step0 (c : Fin 2) (j : Nat) (h : j < len0 c) :
    loc0 (edge0 c j) = some (c,j) ∧
    ∃ s ∈ localStars false, edge0 c j ∈ Cover.edges s ∧
      edge0 c (if j+1 = len0 c then 0 else j+1) ∈ Cover.edges s := by
  have t : ∀ c : Fin 2, ∀ j : Fin 13, j.val < len0 c →
      loc0 (edge0 c j) = some (c,j.val) ∧
      ∃ s ∈ localStars false, edge0 c j ∈ Cover.edges s ∧
        edge0 c (if j.val+1 = len0 c then 0 else j.val+1) ∈ Cover.edges s := by decide +kernel
  exact t c ⟨j,by unfold len0 at h; split at h <;> omega⟩ h

theorem inv0 (i : Fin 29) {c j} (h : loc0 i = some (c,j)) :
    j < len0 c ∧ edge0 c j = i := by
  have t : ∀ i : Fin 29, (match loc0 i with
    | none => true
    | some (c,j) => decide (j < len0 c ∧ edge0 c j = i)) = true := by decide
  simpa [h] using t i

def join (i : Fin m) (c : Fin 2) : Fin (2*m) := ⟨2*i.val+c.val,by omega⟩
def base (i : Fin (2*m)) : Fin m := ⟨i.val/2,by omega⟩
def which (i : Fin (2*m)) : Fin 2 := ⟨i.val%2,by omega⟩
@[simp] theorem base_join (i : Fin m) (c) : base (join i c) = i := by
  apply Fin.ext; simp [base,join]; omega
@[simp] theorem which_join (i : Fin m) (c) : which (join i c) = c := by
  apply Fin.ext; simp [which,join]
@[simp] theorem rejoin (i : Fin (2*m)) : join (base i) (which i) = i := by
  apply Fin.ext; simp [base,which,join]; omega

def shift (i : Fin m) (p : Fin 2 × Nat) := (join i p.1,p.2)
def location (e : Fin (27*m)) : Option (Fin (2*m) × Nat) :=
  (loc0 ⟨e.val%27,by omega⟩).map (shift (m:=m) ⟨e.val/27,by omega⟩)

theorem located (i : Fin m) (e) :
    location (slot i e) = (loc0 e).map (shift i) := by
  unfold location slot
  split
  · congr 2 <;> apply Fin.ext <;> simp <;> omega
  · rw [inside e (by omega)]
    split <;> rw [inside _ (by simp; omega)] <;> rfl

def circuits (m : Nat) : Cover (27*m) where
  count := 2*m
  len i := len0 (which i)
  size _ := by unfold len0; split <;> decide
  edge i j := slot (base i) (edge0 (which i) j)
  loc := location
  index i j h := by simp [located,(step0 _ j h).1,shift]
  inverse e i j h := by
    let a : Fin 29 := ⟨e.val%27,by omega⟩
    let b : Fin m := ⟨e.val/27,by omega⟩
    change (loc0 a).map (shift b) = some (i,j) at h
    obtain ⟨⟨c,t⟩,hc,eq⟩ := Option.map_eq_some_iff.mp h
    change (join b c,t) = (i,j) at eq
    cases eq
    obtain ⟨ht,he⟩ := inv0 _ hc
    have ha : a.val < 25 := Nat.lt_of_not_ge fun h => by rw [inside _ h] at hc; contradiction
    simp only [base_join,which_join,ht,he,true_and,slot,dite_eq_left ha]
    apply Fin.ext
    simp [a,b]; omega

def corner0 (a b c : Fin 29) : Bool :=
  match loc0 a,loc0 b,loc0 c with
  | some (i,j),some (i',j'),none =>
    i == i' && j < len0 i && j' == (if j+1 = len0 i then 0 else j+1)
  | _,_,_ => false

theorem turn (k : Fin m) (a b c) (h : corner0 a b c) :
    (circuits m).corner (slot k a) (slot k b) (slot k c) := by
  unfold corner0 at h
  split at h
  · rename_i i j i' j' ha hb hc
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨rfl,hj⟩,rfl⟩ := h
    refine ⟨by simp [circuits,located,hc],join k i,j,by simp [circuits,hj],?_,?_⟩ <;>
      simp [circuits,located,ha,hb,shift]
  · contradiction

theorem validCircuits (m : Nat) : (circuits m).valid (stars m) := by
  constructor
  · have allTurns : ∀ s ∈ localStars false, let a := s.1; let b := s.2.1; let c := s.2.2
        corner0 a b c ∨ corner0 a c b ∨ corner0 b a c ∨
        corner0 b c a ∨ corner0 c a b ∨ corner0 c b a := by decide
    intro s hs
    obtain ⟨i,_,hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp hs
    rcases allTurns a h with t|t|t|t|t|t
    · left; exact turn i _ _ _ t
    · right; left; exact turn i _ _ _ t
    · right; right; left; exact turn i _ _ _ t
    · right; right; right; left; exact turn i _ _ _ t
    · right; right; right; right; left; exact turn i _ _ _ t
    · right; right; right; right; right; exact turn i _ _ _ t
  · intro i j h
    obtain ⟨s,hs,a,b⟩ := (step0 (which i) j h).2
    refine ⟨_,contains (base i) s hs,?_,?_⟩
    · exact List.mem_map_of_mem (f:=slot (base i)) a
    · exact List.mem_map_of_mem (f:=slot (base i)) b

theorem attained (hm : 2 ≤ m) :
    ∃ r o d, Resistance (stars m) r ∧ Oddness (stars m) o ∧ (ambient (stars m)).HasRank d ∧
      m ≤ r ∧ r ≤ o ∧ d ≤ 5 := by
  obtain ⟨r,o,d,hr,ho,hd,u⟩ := minima _ (validCircuits m) (rankBound hm)
  exact ⟨r,o,d,hr,ho,hd,resistanceLower hr.1,res_le_odd hr ho,u⟩
end Ring
end SnarkRank
