-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Z4.Flow
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Cyclic
open Finset
open scoped Classical
noncomputable section
variable {V : Type}

-- At corner i the old port is i. An internal edge keeps its opposite port.
def wire (G : Net V) (a : (V × P) × P) : (V × P) × P :=
  let (v,i) := a.1
  let j := a.2
  if i = j then (G.link (v,i),(G.link (v,i)).2) else ((v,third j i),j)

def tri (G : Net V) : Net (V × P) where
  link := wire G
  inv := by
    rintro ⟨⟨v,i⟩,j⟩
    by_cases h : i = j
    · subst j; simp [wire,G.inv _]
    · simp only [wire,ite_eq_right h,ite_eq_right (thirdFacts j i (Ne.symm h)).1,
        (thirdFacts j i (Ne.symm h)).2.2.1]
  free := by
    rintro ⟨⟨v,i⟩,j⟩ e
    by_cases h : i = j
    · subst j
      exact G.free (v,i) (by simpa [wire] using congrArg Prod.fst e)
    · exact (thirdFacts j i (Ne.symm h)).2.1 (by simpa [wire,h] using congrArg (fun a => a.1.2) e)

def grow (x : Z) (i : P) : Z := (x.1,if i = x.1 then !x.2 else x.2)
def up (f : V → Z) (a : V × P) := grow (f a.1) a.2

theorem outside : ∀ x : Z, ∀ i, zv (grow x i) i = zv x i := by decide
theorem inside : ∀ x : Z, ∀ i j : P, i ≠ j →
    zv (grow x (third j i)) j = zr (zv (grow x i) j) := by decide

def corners {X : Type} (a b c : X) (i : P) : X :=
  if i = 0 then a else if i = 1 then b else c

theorem localZ : ∀ a b c : Z,
    zv b 2 = zr (zv a 2) → zv c 1 = zr (zv a 1) → zv c 0 = zr (zv b 0) →
    ∀ i, corners a b c i = grow (grow a 0) i := by decide

theorem expand {G : Net V} {f : V → Z} (h : Valid G ZR f) : Valid (tri G) ZR (up f) := by
  rintro ⟨v,i⟩ j
  change zv (up f (wire G ((v,i),j)).1) (wire G ((v,i),j)).2 = zr (zv (grow (f v) i) j)
  by_cases e : i = j
  · subst j; simp only [wire,ite_true,up,outside]; exact h v i
  · simp only [wire,ite_eq_right e,up]; exact inside _ _ _ e

theorem descend {G : Net V} {u : V × P → Z} (h : Valid (tri G) ZR u) :
    ∃ f, Valid G ZR f ∧ u = up f := by
  have loc (v : V) : ∃ x, ∀ i, u (v,i) = grow x i := by
    have e := localZ (u (v,0)) (u (v,1)) (u (v,2))
      (h (v,0) 2) (h (v,0) 1) (h (v,1) 0)
    exact ⟨grow (u (v,0)) 0,fun i => by fin_cases i <;> [exact e 0;exact e 1;exact e 2]⟩
  let f := fun v => Classical.choose (loc v)
  have eq : u = up f := by funext a; exact Classical.choose_spec (loc a.1) a.2
  refine ⟨f,?_,eq⟩
  rw [eq] at h
  intro v i
  have e := h (v,i) i
  simp only [tri,wire,ite_true,ZR,up,outside] at e
  exact e

theorem up_injective : Function.Injective (up (V := V)) := by
  intro f g e
  funext v
  apply (zstar _).2
  intro i
  rw [← outside (f v) i,← outside (g v) i]
  exact congrArg (fun z => zv z i) (congrFun e (v,i))

variable [Fintype V]
theorem sumCost {X : Type} (R : Rule X) (f g : V → X) :
    cost R f g = ∑ v, weight R (f v) (g v) := by
  unfold cost
  rw [card_eq_sum_ones,Finset.sum_filter]
  apply sum_congr rfl
  intro w _
  unfold Diff weight
  split <;> simp_all

theorem overPorts (p : V × P → Prop) [DecidablePred p] :
    (univ.filter p).card = ∑ v : V, (univ.filter (fun i : P => p (v,i))).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro v _
  let e : P ↪ V × P := ⟨fun i => (v,i),fun _ _ h => congrArg Prod.snd h⟩
  rw [← card_map e]
  congr 1
  ext ⟨w,i⟩
  simp only [mem_filter,mem_univ,true_and,mem_map]
  constructor
  · rintro ⟨hp,rfl⟩; exact ⟨i,hp,rfl⟩
  · rintro ⟨j,hj,he⟩
    change (v,j) = (w,i) at he
    cases he
    exact ⟨hj,rfl⟩

def localCount (x y : Z) :=
  (univ.filter (fun i : P => ∀ j, zv (grow x i) j ≠ zv (grow y i) j)).card

theorem localCount_rule : ∀ x y : Z, localCount x y + weight ZR x y =
    if x.1 = y.1 then 0 else 2 := by decide

theorem recurrence (f g : V → Z) :
    cost ZR (up f) (up g) + cost ZR f g =
      2 * (univ.filter fun v => (f v).1 ≠ (g v).1).card := by
  rw [sumCost ZR f g]
  unfold cost
  rw [overPorts,← sum_add_distrib, Nat.two_mul,card_eq_sum_ones,Finset.sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  have eq : (univ.filter (fun i : P => ∀ j, Diff ZR (up f) (up g) (v,i) j)).card = localCount (f v) (g v) := by
    unfold localCount
    congr 1
    ext i
    rw [mem_filter,mem_filter]
    rfl
  rw [eq,localCount_rule]
  by_cases h : (f v).1 = (g v).1 <;> simp [h]

theorem crossRecurrence {f g : V → Z} (h : ∀ v, (f v).1 ≠ (g v).1) :
    cost ZR (up f) (up g) + cost ZR f g = 2 * Fintype.card V := by
  rw [recurrence,filter_true_of_mem (fun v _ => h v),card_univ]

end
end Cyclic
