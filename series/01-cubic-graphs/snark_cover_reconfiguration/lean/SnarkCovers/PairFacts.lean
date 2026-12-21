-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import SnarkCovers.Pair

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical
variable {k n : Nat}

open Four
theorem vector4 (x : Row 4) : ![x 0,x 1,x 2,x 3] = x := by
  funext i; fin_cases i <;> rfl

theorem checked4 (x : Row 4) (h : good x) : verified4 x := by
  simpa only [vector4] using verified (x 0) (x 1) (x 2) (x 3) (by rw [vector4];exact h)

theorem step_kids (x y : Row 4) : y ∈ kids x ↔ step x y := by
  simp only [kids,List.mem_filter,decide_eq_true_eq,List.mem_map,and_iff_right_iff_imp]
  intro h
  let m := fun j => plus (x j) (y j)
  refine ⟨m,?_,?_⟩
  · have hc : ∀ a b c d : Bool, ![a,b,c,d] ∈ choices := by decide +kernel
    have hm : ![m 0,m 1,m 2,m 3] = m := by funext i; fin_cases i <;> rfl
    rw [← hm]; exact hc _ _ _ _
  · have ht : ∀ a b : C, a ≠ b → turn a (plus a b) = b := by decide +kernel
    exact funext fun j => ht _ _ (h.2.2.1 j)

theorem kids_unique (x : Row 4) : (kids x).Nodup := by
  have hn : choices.Nodup := by decide +kernel
  have ht : ∀ a : C, ∀ b c : Bool, turn a b = turn a c → b = c := by decide +kernel
  exact List.Nodup.filter _ (hn.map (f := send x) fun b c e => funext fun j => ht _ _ _ (congrFun e j))

theorem double_step {x y : Row 4} (h : step x y) :
    dup x ≠ dup y ∧ dup (spoke x y) = third (dup x) (dup y) :=
  of_decide_eq_true (List.all_eq_true.mp (checked4 x h.1).2 y ((step_kids x y).mpr h))

theorem profile {x : Row 4} (h : good x) (a : C) :
    freq x a = if a = dup x then 2 else 1 := by
  have f : ∀ i j l m a : C, good ![i,j,l,m] →
      freq ![i,j,l,m] a = if a = dup ![i,j,l,m] then 2 else 1 := by decide +kernel
  simpa only [vector4] using f (x 0) (x 1) (x 2) (x 3) a (by rw [vector4]; exact h)

@[simp] theorem dup_shift (x : Row 4) (a : C) (h : good x) : dup (shift a x) = dup x + a := by
  have f := profile ((good_shift x a).mpr h) (dup x + a)
  rw [freq_shift,profile h,ite_eq_left rfl] at f
  split at f <;> first | omega | exact Eq.symm (by assumption)

@[simp] theorem dup_relabel (x : Row 4) (p : Equiv.Perm (Fin 4)) :
    dup (relabel p x) = dup x := by simp [dup,freq_relabel]
theorem dup_mirror (x : Row 4) (h : good x) : dup (mirror x) = -dup x := by
  have f : ∀ i j l m : C, good ![i,j,l,m] → dup (mirror ![i,j,l,m]) = -dup ![i,j,l,m] := by
    decide +kernel
  simpa only [vector4] using f (x 0) (x 1) (x 2) (x 3) (by rw [vector4]; exact h)

theorem start4_good : good start4 := by decide +kernel

theorem four_terminal (x : Row 4) (hx : good x) :
    class4 x = .ba ↔ ∃ a : C, x = reflRow a start4 := by
  have f : ∀ i j l m : C, good ![i,j,l,m] →
      (class4 ![i,j,l,m] = .ba ↔ ![i,j,l,m] = reflRow (dup ![i,j,l,m]) start4) := by
    decide +kernel
  have g := f (x 0) (x 1) (x 2) (x 3) (by rw [vector4]; exact hx)
  rw [vector4] at g
  refine ⟨fun h => ⟨_,g.mp h⟩,?_⟩
  rintro ⟨a,rfl⟩
  revert hx g
  fin_cases a <;> intros <;> rfl

theorem four_sum (x : Row 4) (hx : good x) (v : Transfer.V) :
    (∑ y : Row 4, if step x y then value v (class4 y) else 0) =
      value (Transfer.step4 v) (class4 x) := by
  have e : univ.filter (step x) = (kids x).toFinset := by ext; simp [step_kids]
  rw [← sum_filter,e,List.sum_toFinset _ (kids_unique x)]
  have f := ((checked4 x hx).1.map (fun z => value v z.2.2)).sum_eq
  simp only [List.map_map,Function.comp_def,frame,targets,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil] at f
  rw [f,collapse]
  omega
