import ParityTunneling.FiveMomentClasses
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Exact solution of the four-state population and cycle-moment recurrences.
All coefficients below are scaled by 150 to clear rational denominators. -/
namespace ParityTunneling.FiveMoment
open Matrix
noncomputable section
def rad (j : Four) : ℝ := if j=0 ∨ j=2 then Real.sqrt 5 else -Real.sqrt 5
def rate (j : Four) := if j.val<2 then 14+6*rad j else -6+2*rad j
def massCoeff (j : Four) : Four → ℝ :=
  let s := rad j
  if j.val<2 then ![75-15*s,75-15*s,30*s,30*s] else ![75-15*s,-75+15*s,-30*s,30*s]
def offsetCoeff (j : Four) : Four → ℝ :=
  let s := rad j
  if j.val<2 then ![-4*s,-4*s,-2*s,-2*s] else ![12*s,-12*s,-6*s,6*s]
def slopeCoeff (j : Four) : Four → ℝ :=
  let s := rad j
  if j.val<2 then ![405-165*s,405-165*s,-210+120*s,-210+120*s]
  else ![195+45*s,-195-45*s,-210-120*s,210+120*s]
def bulk : ℝ := 4-7*Real.sqrt 5/5

set_option maxHeartbeats 3000000 in
private theorem modes (j i : Four) :
    (∑ t, massCoeff j t*(transition t i : ℝ))=rate j*massCoeff j i ∧
    (∑ t, slopeCoeff j t*(transition t i : ℝ))=rate j*slopeCoeff j i ∧
    (∑ t, offsetCoeff j t*(transition t i : ℝ))+(∑ t, massCoeff j t*(insertion t i : ℝ))=
      rate j*(offsetCoeff j i+slopeCoeff j i) := by
  have sq : Real.sqrt 5^2=5 := Real.sq_sqrt (by norm_num)
  fin_cases j <;> fin_cases i <;>
    norm_num [Fin.sum_univ_four,rate,rad,massCoeff,slopeCoeff,offsetCoeff,transition,insertion] <;>
    (repeat' constructor) <;> nlinarith only [sq]
theorem leading_slope (i : Four) : slopeCoeff 0 i=bulk*massCoeff 0 i := by
  have sq : Real.sqrt 5^2=5 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> norm_num [slopeCoeff,massCoeff,rad,bulk] <;> nlinarith only [sq]

private theorem seed (i : Four) : (∑ j, massCoeff j i)=150*(mass4 0 i : ℝ) ∧
    (∑ j, offsetCoeff j i)=150*(marks4 0 i : ℝ) := by
  rw [initial4.1,initial4.2]
  fin_cases i <;> norm_num [Fin.sum_univ_four,massCoeff,offsetCoeff,rad] <;> ring

private theorem mix (v : Four → Nat) (M : Matrix Four Four Nat) (i : Four) :
    150*((v ᵥ* M) i : ℝ)=∑ t, (150*(v t : ℝ))*(M t i : ℝ) := by
  simp [Matrix.vecMul,dotProduct,Finset.mul_sum,mul_assoc]
private theorem interchange (f : Four → Four → ℝ) (a : Four → ℝ) :
    (∑ t, (∑ j, f j t)*a t)=∑ j, ∑ t, f j t*a t := by
  simp only [Finset.sum_mul]; exact Finset.sum_comm

theorem formula (n : Nat) : ∀ i : Four,
    150*(mass4 n i : ℝ)=∑ j, rate j^n*massCoeff j i ∧
    150*(marks4 n i : ℝ)=∑ j, rate j^n*(offsetCoeff j i + n*slopeCoeff j i) := by
  induction n with
  | zero => intro i; simpa using And.intro (seed i).1.symm (seed i).2.symm
  | succ n ih =>
    intro i
    have mass (M : Matrix Four Four Nat) :
        150*((mass4 n ᵥ* M) i : ℝ)=∑ j, rate j^n*(∑ t, massCoeff j t*(M t i : ℝ)) := by
      rw [mix]; simp_rw [(ih _).1]; rw [interchange]
      simp only [Finset.mul_sum,mul_assoc]
    constructor
    · rw [(step4 n).1,mass]
      apply Finset.sum_congr rfl; intro j _
      rw [(modes j i).1,pow_succ]; ring
    · rw [(step4 n).2,Pi.add_apply,Nat.cast_add,mul_add,mix,mass]
      simp_rw [(ih _).2]; rw [interchange,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      have m := modes j i
      calc
        _ = rate j^n*((∑ t, offsetCoeff j t*(transition t i : ℝ))+
            (∑ t, massCoeff j t*(insertion t i : ℝ))+
            n*(∑ t, slopeCoeff j t*(transition t i : ℝ))) := by
          simp only [mul_add,add_mul,Finset.mul_sum,Finset.sum_add_distrib,mul_assoc]; ring
        _ = _ := by rw [m.2.2,m.2.1,pow_succ,Nat.cast_succ]; ring

def observe (e h : Bool) (v : Four → ℝ) := ∑ i, v i*(boundary e h i : ℝ)
theorem closed_formula (e h : Bool) (n : Nat) :
    150*(population e (residueFor e h) n : ℝ)=∑ j, rate j^n*observe e h (massCoeff j) ∧
    150*(totalMoment e (residueFor e h) n : ℝ)=∑ j, rate j^n*
      (observe e h (offsetCoeff j)+n*observe e h (slopeCoeff j)) := by
  have ⟨a,b⟩ := closed4 e h n
  rw [a,b]
  simp only [dotProduct,Nat.cast_sum,Nat.cast_mul,Finset.mul_sum,← mul_assoc]
  constructor
  · simp_rw [(formula n _).1]; rw [interchange]; simp only [observe,Finset.mul_sum,mul_assoc]
  · simp_rw [(formula n _).2]; rw [interchange]
    simp only [observe,mul_add,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
end
end ParityTunneling.FiveMoment
