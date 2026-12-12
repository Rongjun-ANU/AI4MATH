-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Z4.Klein
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
namespace Cyclic
open Finset

noncomputable section

def opp (v : Bool × Bool) (i : P) : Bool × Bool :=
  corners (v.1,!v.2) (!v.1,v.2) (!v.1,!v.2) i
def four : Net (Bool × Bool) where
  link := fun d => (opp d.1 d.2,d.2)
  inv := by intro x; revert x; decide
  free := by decide

def box {X : Type} (a b c d : X) (v : Bool × Bool) : X :=
  if v.1 then (if v.2 then d else c) else (if v.2 then b else a)

theorem boxAll {X : Type} (f : Bool × Bool → X) :
    f = box (f (false,false)) (f (false,true)) (f (true,false)) (f (true,true)) := by
  funext ⟨u,v⟩; cases u <;> cases v <;> rfl

theorem uniqueFour : Unique four := by
  refine ⟨fun _ _ => rfl,?_⟩
  have test : ∀ a b c d : K, kv b 0 = kv a 0 → kv c 1 = kv a 1 →
      kv d 2 = kv a 2 → kv c 2 = kv b 2 → kv d 1 = kv b 1 → kv d 0 = kv c 0 →
      b = a ∧ c = a ∧ d = a := by decide
  intro f h
  have t := test (f (false,false)) (f (false,true)) (f (true,false)) (f (true,true))
    (h (false,false) 0) (h (false,false) 1) (h (false,false) 2)
    (h (false,true) 2) (h (false,true) 1) (h (true,false) 0)
  refine ⟨f (false,false),?_⟩
  funext ⟨x,y⟩
  cases x <;> cases y
  · rfl
  · exact t.1
  · exact t.2.1
  · exact t.2.2

def seed (x : Z) := box x (grow x 0) (grow x 1) (grow x 2)
def seedFlow (x : Z) := fun v => ((seed x v).1,if v = (false,false) then x.2 else !(seed x v).2)

theorem fourFlows (x : Z) : Valid four ZR (seedFlow x) := by
  have h : ∀ x : Z, ∀ v i, zv (seedFlow x (opp v i)) i = zr (zv (seedFlow x v) i) := by decide
  exact h x

theorem fromSeed {f : Bool × Bool → Z} (h : Valid four ZR f) :
    f = seedFlow (f (false,false)) := by
  have test : ∀ a b c d : Z, zv b 0 = zr (zv a 0) → zv c 1 = zr (zv a 1) →
      zv d 2 = zr (zv a 2) → zv c 2 = zr (zv b 2) → zv d 1 = zr (zv b 1) →
      zv d 0 = zr (zv c 0) → ∀ v, box a b c d v = seedFlow a v := by decide
  have t := test (f (false,false)) (f (false,true)) (f (true,false)) (f (true,true))
    (h (false,false) 0) (h (false,false) 1) (h (false,false) 2)
    (h (false,true) 2) (h (false,true) 1) (h (true,false) 0)
  exact (boxAll f).trans (funext t)

variable {V : Type} [Fintype V]
def Balanced (G : Net V) (r : Nat) : Prop :=
  Unique G ∧ Fintype.card V = 2*r ∧
  (∃ f g : V → Z, Valid G ZR f ∧ Valid G ZR g ∧ ∃ v, (f v).1 ≠ (g v).1) ∧
  ∀ f g : V → Z, Valid G ZR f → Valid G ZR g → (∃ v, (f v).1 ≠ (g v).1) →
    cost ZR f g = r

theorem fourBalanced : Balanced four 2 := by
  refine ⟨uniqueFour,by decide,⟨_,_,fourFlows (0,true),fourFlows (1,true),
    (false,false),by decide⟩,?_⟩
  have test : ∀ x y : Z, ∀ v, (seedFlow x v).1 ≠ (seedFlow y v).1 →
      weight ZR (seedFlow x (false,false)) (seedFlow y (false,false)) +
      weight ZR (seedFlow x (false,true)) (seedFlow y (false,true)) +
      weight ZR (seedFlow x (true,false)) (seedFlow y (true,false)) +
      weight ZR (seedFlow x (true,true)) (seedFlow y (true,true)) = 2 := by decide
  rintro f g hf hg ⟨v,ne⟩
  rw [fromSeed hf,fromSeed hg] at ne ⊢
  have all : (univ : Finset (Bool × Bool)) =
      {(false,false),(false,true),(true,false),(true,true)} := by decide
  rw [sumCost,all]
  simp only [sum_insert (by decide : (false,false) ∉ ({(false,true),(true,false),(true,true)} : Finset (Bool × Bool))),
    sum_insert (by decide : (false,true) ∉ ({(true,false),(true,true)} : Finset (Bool × Bool))),
    sum_insert (by decide : (true,false) ∉ ({(true,true)} : Finset (Bool × Bool))),sum_singleton,← Nat.add_assoc]
  exact test _ _ _ ne

theorem nextBalanced {G : Net V} {r : Nat} (h : Balanced G r) :
    Balanced (tri G) (r*3) := by
  obtain ⟨u,n,⟨f,g,hf,hg,w,hw⟩,eq⟩ := h
  refine ⟨uniqueTri u,?_,⟨_,_,expand hf,expand hg,(w,0),hw⟩,?_⟩
  · rw [Fintype.card_prod,n,show Fintype.card P = 3 from by decide]; omega
  rintro a c ha hc ⟨⟨v,i⟩,ne⟩
  obtain ⟨x,hx,rfl⟩ := descend ha
  obtain ⟨y,hy,rfl⟩ := descend hc
  change (x v).1 ≠ (y v).1 at ne
  obtain ⟨p,hp⟩ := solid u hx
  obtain ⟨q,hq⟩ := solid u hy
  have hdiff (z : V) : (x z).1 ≠ (y z).1 := by
    rw [hp,hq] at ne ⊢
    exact ne
  have count := crossRecurrence hdiff
  rw [eq x y hx hy ⟨v,ne⟩,n] at count
  omega

theorem thresholds {G : Net V} {r : Nat} (h : Balanced G r) :
    Exact G ZR r ∧ Exact G IR r ∧ Exact G KR 0 := by
  obtain ⟨u,_,⟨f,g,hf,hg,w,ne⟩,eq⟩ := h
  have t : Exact G ZR r := by
    intro b
    constructor
    · intro conn
      by_contra bad
      apply ne
      exact (conn f g hf hg).preserve (fun x => (f w).1 = (x w).1) (by
        intro a c ha hc hb e
        apply e.trans
        by_contra n
        exact bad ((eq _ _ ha hc ⟨w,n⟩).symm.le.trans hb)) rfl
    · intro le a c ha hc
      apply path_of_cost G ZR ha hc
      by_cases ex : ∃ v, (a v).1 ≠ (c v).1
      · exact (eq _ _ ha hc ex).le.trans le
      have e (v) : (a v).1 = (c v).1 := Classical.byContradiction fun n => ex ⟨v,n⟩
      have low : cost ZR a c = 0 := (cost_zero ZR).mpr fun v =>
        ⟨(a v).1,by change zv _ _ = zv _ _; simp [zv,e v]⟩
      exact low.le.trans (Nat.zero_le _)
  exact ⟨t,fun b => (allBudgets u b).trans (t b),kleinZero u⟩

structure Graph where
  verts : Type
  [ft : Fintype verts]
  net : Net verts
attribute [instance] Graph.ft
def iter : Nat → Graph
  | 0 => ⟨_,four⟩
  | n+1 => ⟨_,tri (iter n).net⟩

theorem iterBalanced (k : Nat) : Balanced (iter k).net (2*3^k) := by
  induction k with
  | zero => exact fourBalanced
  | succ k ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc]
    exact nextBalanced ih

theorem family (k : Nat) :
    Exact (iter k).net ZR (2*3^k) ∧ Exact (iter k).net IR (2*3^k) ∧ Exact (iter k).net KR 0 :=
  thresholds (iterBalanced k)
end
end Cyclic
