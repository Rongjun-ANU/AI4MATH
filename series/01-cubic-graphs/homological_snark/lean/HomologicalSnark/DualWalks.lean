import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Fin

/-! A mod-two edge set outside the cuts of a dual graph is detected by an
integer circulation. Loops, parallel edges and disconnected graphs are allowed.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.DualWalks
open Finset

variable {E F : Type} [Fintype E] [DecidableEq E] [DecidableEq F]
variable (l r : E → F)

def div (w : E → ℤ) (a : F) : ℤ :=
  (∑ e, if r e = a then w e else 0) - (∑ e, if l e = a then w e else 0)

def eval (z : E → Bool) (w : E → ℤ) : ZMod 2 :=
  ((∑ e, if z e then w e else 0 : ℤ) : ZMod 2)

def IsCut (z : E → Bool) := ∃ u : F → Bool, ∀ e, z e = (u (l e) ^^ u (r e))

private def unit (e : E) (j : E) : ℤ := if j = e then 1 else 0
private def delta (a b : F) : ℤ := if a = b then 1 else 0

omit [DecidableEq E] in
private theorem split_sum (p : E → Prop) [DecidablePred p] (w v : E → ℤ) :
    (∑ e, if p e then w e + v e else 0) =
      (∑ e, if p e then w e else 0) + (∑ e, if p e then v e else 0) := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun e _ => by split <;> simp_all

omit [DecidableEq E] in
private theorem neg_sum (p : E → Prop) [DecidablePred p] (w : E → ℤ) :
    (∑ e, if p e then -w e else 0) = -(∑ e, if p e then w e else 0) := by
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun e _ => by split <;> simp_all

private theorem div_add (w v : E → ℤ) (a : F) :
    div l r (w+v) a = div l r w a + div l r v a := by
  simp only [div,Pi.add_apply,split_sum]; omega

private theorem div_neg (w : E → ℤ) (a : F) : div l r (-w) a = -div l r w a := by
  simp only [div,Pi.neg_apply,neg_sum]; omega

private theorem unit_sum (p : E → Prop) [DecidablePred p] (e : E) :
    (∑ j, if p j then unit e j else 0) = if p e then 1 else 0 := by
  rw [sum_eq_single e]
  · simp [unit]
  · intro j _ h; simp [unit,h]
  · simp

private theorem div_unit (e : E) (a : F) :
    div l r (unit e) a = delta (r e) a - delta (l e) a := by simp [div,unit_sum,delta]

private theorem eval_add (z : E → Bool) (w v : E → ℤ) :
    eval z (w+v) = eval z w + eval z v := by simp only [eval,Pi.add_apply,split_sum,Int.cast_add]

private theorem eval_neg (z : E → Bool) (w : E → ℤ) :
    eval z (-w) = -eval z w := by simp only [eval,Pi.neg_apply,neg_sum,Int.cast_neg]

private theorem eval_unit (z : E → Bool) (e : E) : eval z (unit e) = if z e then 1 else 0 := by
  rw [eval,unit_sum]; cases z e <;> rfl

/-- Integer edge chains with the boundary of a walk from a to b. Difference of
two such chains is already a circulation, so choosing paths needs only this relation. -/
private def Reach (a b : F) : Prop := ∃ w : E → ℤ,
  ∀ t, div l r w t = delta b t - delta a t

private def components : Setoid F where
  r := Reach l r
  iseqv := {
    refl := fun a => ⟨0,by simp [div]⟩
    symm := by
      rintro a b ⟨w,h⟩
      exact ⟨-w,fun t => by rw [div_neg,h]; omega⟩
    trans := by
      rintro a b c ⟨w,h⟩ ⟨v,k⟩
      exact ⟨w+v,fun t => by rw [div_add,h,k]; omega⟩ }

/-- An edge set pairs to zero with every integer circulation exactly when it
comes from face coefficients. This implication constructs those coefficients. -/
theorem cut_of_annihilates (z : E → Bool)
    (ann : ∀ w : E → ℤ, (∀ t, div l r w t = 0) → eval z w = 0) : IsCut l r z := by
  classical
  let S := components l r
  let label (a : F) : Quotient S := Quotient.mk S a
  let root (a : F) := (label a).out
  have reaches (a : F) : Reach l r (root a) a := Quotient.exact (Quotient.out_eq (label a))
  let walk (a : F) := (reaches a).choose
  have bound (a t : F) := (reaches a).choose_spec t
  let potential (a : F) := eval z (walk a)
  refine ⟨fun a => decide (potential a = 1),fun e => ?_⟩
  have connected : label (l e) = label (r e) := Quotient.sound ⟨unit e,div_unit l r e⟩
  have same : root (l e) = root (r e) := congrArg Quotient.out connected
  let w := walk (l e) + unit e + -walk (r e)
  have closed (t : F) : div l r w t = 0 := by
    change div l r (walk (l e) + unit e + -walk (r e)) t = 0
    rw [div_add,div_add,div_neg,div_unit,show div l r (walk (l e)) t = _ from bound _ _,
      show div l r (walk (r e)) t = _ from bound _ _,same]
    omega
  have eq := ann w closed
  change eval z (walk (l e) + unit e + -walk (r e)) = 0 at eq
  rw [eval_add,eval_add,eval_neg,eval_unit] at eq
  have bit : ∀ (a b : ZMod 2) (c : Bool), a + (if c then 1 else 0) + -b = 0 →
      c = (decide (a = 1) ^^ decide (b = 1)) := by decide
  exact bit _ _ _ eq

theorem exists_detecting_circulation (z : E → Bool) (h : ¬ IsCut l r z) :
    ∃ w : E → ℤ, (∀ t, div l r w t = 0) ∧ eval z w ≠ 0 := by
  classical
  by_contra! none
  exact h (cut_of_annihilates l r z none)

end HomologicalSnark.DualWalks
