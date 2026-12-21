/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Linear
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Section 6. The naive generic dot product for K3,3 has a
nonremovable denominator. A specialization in the independent
elementary symmetric variables witnesses nondivisibility. -/
namespace JFlat.Denominator
noncomputable section

section
variable {K : Type} [Field K]

def naive (x y z : K) :=
  x/(x+y)^2 + y/(y+x)^2 + (x/(x+z)^2 + z/(z+x)^2) +
    (y/(y+z)^2 + z/(z+y)^2)

theorem pair (x y : K) (h : x+y ≠ 0) : x/(x+y)^2 + y/(y+x)^2 = 1/(x+y) := by
  rw [add_comm y x,← add_div]
  field_simp

theorem value (two : (1:K) + 1 = 0) (x y z : K)
    (a : x+y ≠ 0) (b : x+z ≠ 0) (c : y+z ≠ 0) :
    naive x y z = ((x+y+z)^2 + (x*y+x*z+y*z)) /
      ((x+y+z)*(x*y+x*z+y*z) + x*y*z) := by
  have eq : (x+y+z)*(x*y+x*z+y*z) + x*y*z = (x+y)*(x+z)*(y+z) := by
    calc
      _ = (x+y)*(x+z)*(y+z) + (1+1)*(x*y*z) := by ring
      _ = _ := by rw [two,zero_mul,add_zero]
  rw [naive,pair _ _ a,pair _ _ b,pair _ _ c,eq]
  field_simp
  ring
end

abbrev R := MvPolynomial (Fin 3) F
open MvPolynomial
def P : R := X 0 ^ 2 + X 1
def D : R := X 0 * X 1 + X 2

theorem nonzero : D ≠ 0 := by
  intro h
  have e := congrArg (eval (fun i : Fin 3 => if i = 2 then (1:F) else 0)) h
  simp [D] at e

theorem obstruction : ¬ D ∣ P := by
  rintro ⟨f,h⟩
  have e := congrArg (eval (fun i : Fin 3 => if i = 0 then (1:F) else 0)) h
  simp [D,P] at e

theorem nonpolynomial {K : Type} [Field K] (ι : R →+* K) (h : Function.Injective ι) :
    ι P / ι D ∉ Set.range ι := by
  rintro ⟨f,hf⟩
  have v : ι D ≠ 0 := fun k => nonzero (h (k.trans (map_zero ι).symm))
  have e := (div_eq_iff v).mp hf.symm
  exact obstruction ⟨f,h (by rw [map_mul,mul_comm]; exact e)⟩

theorem specialized (v : Fin 3 → F) (u : v 0 = 0) (w : v 1 = 0) :
    eval v P = 0 ∧ eval v D = v 2 := by simp [P,D,u,w]

end
end JFlat.Denominator
