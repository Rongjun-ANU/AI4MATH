-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Z4.Tube
import Z4.Family
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Cyclic
open Finset
open scoped Classical
noncomputable section
variable {V X : Type}
theorem paired (G : Net V) (S : Finset (V × P)) (h : ∀ x ∈ S, G.link x ∈ S) :
    S.card % 2 = 0 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases empty : S = ∅
    · simp [empty]
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have hy : G.link x ∈ S.erase x := mem_erase.mpr ⟨G.free x,h x hx⟩
    have hh := ih ((S.erase x).erase (G.link x))
      (Finset.ssubset_iff_of_subset (Subset.trans (erase_subset _ _) (erase_subset _ _)) |>.mpr
        ⟨x,hx,fun e => (mem_erase.mp (mem_erase.mp e).2).1 rfl⟩)
    have e : ((S.erase x).erase (G.link x)).card % 2 = 0 := by
      apply hh
      intro y k
      simp only [mem_erase] at k ⊢
      refine ⟨fun eq => k.2.1 (G.inv.injective eq),fun eq => k.1 ?_,h _ k.2.2⟩
      exact (G.inv y).symm.trans (congrArg G.link eq)
    rw [card_erase_of_mem hy,card_erase_of_mem hx] at e
    have a := card_pos.mpr ⟨_,hy⟩
    rw [card_erase_of_mem hx] at a
    omega

def determined (R : Rule X) := ∀ x y i, (∀ j, j ≠ i → R.val x j = R.val y j) →
    R.val x i = R.val y i
theorem starRules : determined ZR ∧ determined KR ∧ determined IR := by
  refine ⟨by unfold determined; decide,by unfold determined; decide,?_⟩
  intro x y i h
  have a := x.sum
  have b := y.sum
  have u := h 0
  have v := h 1
  have w := h 2
  change x.raw i = y.raw i
  simp only [IR] at u v w
  fin_cases i <;> simp at u v w ⊢ <;> omega

def active (R : Rule X) (x y : X) : Nat := if ∃ i, R.val x i ≠ R.val y i then 1 else 0
theorem localParity {R : Rule X} (h : determined R) (x y : X) :
    (univ.filter fun i => R.val x i ≠ R.val y i).card =
      weight R x y + 2*active R x y := by
  have all : (univ : Finset P) = {0,1,2} := by decide
  have p := h x y 0
  have q := h x y 1
  have r := h x y 2
  have t : ∀ i : P, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have a : ∀ z : P → Prop, (∀ i, z i) ↔ z 0 ∧ z 1 ∧ z 2 :=
    fun z => ⟨fun k => ⟨k 0,k 1,k 2⟩,fun k i => by fin_cases i <;> simp [k.1,k.2.1,k.2.2]⟩
  have b : ∀ z : P → Prop, (∃ i, z i) ↔ z 0 ∨ z 1 ∨ z 2 := by
    intro z
    constructor
    · rintro ⟨i,k⟩; rcases t i with rfl|rfl|rfl <;> simp [k]
    · rintro (k|k|k)
      · exact ⟨0,k⟩
      · exact ⟨1,k⟩
      · exact ⟨2,k⟩
  simp only [a] at p q r
  by_cases e : R.val x 0 = R.val y 0 <;> by_cases f : R.val x 1 = R.val y 1 <;>
    by_cases g : R.val x 2 = R.val y 2 <;>
    simp [all,filter_insert,filter_singleton,weight,active,a,b,e,f,g] at p q r ⊢

variable [Fintype V]
theorem evenCost {G : Net V} {R : Rule X} (hr : determined R) {f g : V → X}
    (hf : Valid G R f) (hg : Valid G R g) : cost R f g % 2 = 0 := by
  have e := paired G (univ.filter fun d => Diff R f g d.1 d.2) (by
    rintro ⟨v,i⟩ k
    replace k := (mem_filter.mp k).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro eq
    apply k
    have l := hf (G.link (v,i)).1 (G.link (v,i)).2
    have r := hg (G.link (v,i)).1 (G.link (v,i)).2
    simp only [Prod.mk.eta,G.inv _] at l r
    exact l.trans ((congrArg R.rev eq).trans r.symm))
  rw [overPorts] at e
  unfold Diff at e
  simp only [localParity hr,sum_add_distrib,Nat.two_mul,← sumCost] at e
  omega

theorem large (G : Net V) (R : Rule X) : Connected G R (Fintype.card V) := by
  intro f g hf hg
  exact path_of_cost _ _ hf hg (card_le_univ _)

theorem tubeLower (n b : Nat) (h : Connected (Tube.graph n) ZR b ∨ Connected (Tube.graph n) IR b) :
    2 ≤ b := by
  have c := h.elim id downward
  by_contra bad
  apply (Tube.tube n).1
  intro f g hf hg
  have z := c f g hf hg
  clear hf hg
  induction z with
  | stay a => exact .stay a
  | join _ _ l r => exact .join l r
  | step a d cost' s =>
    have e := evenCost starRules.1 a d
    exact .step a d (by omega) s
end
end Cyclic
