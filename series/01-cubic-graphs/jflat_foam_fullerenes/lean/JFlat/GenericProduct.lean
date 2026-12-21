/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.K33Rows
import JFlat.Denominator
import JFlat.Scalar64

/-! The undotted and first-dotted rows at (0,1) on the eligible
columns of K3,3. Pair them without a degree filter. -/
namespace JFlat.KRows
noncomputable section
open Denominator
variable {K : Type} [Field K]

def row (r : Nat → K) (a b : Nat) : Option (Nat × Nat) → K
  | none => 0
  | some (i,j) => (r i)^a * (r j)^b / (r i + r j)

def undotted (r : Nat → K) (c : Paint) := row r 0 0 (portPair c)
def dotted (r : Nat → K) (c : Paint) := row r 1 0 (portPair c)

def product (r : Nat → K) : K :=
  ((kColors.filter kEligible).toList.map fun c => undotted r c * dotted r c).sum

theorem factor (r : Nat → K) (i j : Nat) :
    row r 0 0 (some (i,j)) * row r 1 0 (some (i,j)) = r i / (r i + r j)^2 := by
  simp only [row,pow_zero,pow_one,mul_one,div_mul_div_comm,one_mul,pow_two]

theorem six (r : Nat → K) : product r = naive (r 0) (r 1) (r 2) := by
  let u := fun x => row r 0 0 x * row r 1 0 x
  have e : product r = (entries.map u).sum := by
    rw [entries,List.map_map]
    rfl
  rw [e,(ports.map u).sum_eq]
  simp only [expected,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,u,
    factor,naive,add_zero,add_assoc]

theorem generic (two : (1:K) + 1 = 0) (r : Nat → K)
    (a : r 0 + r 1 ≠ 0) (b : r 0 + r 2 ≠ 0) (c : r 1 + r 2 ≠ 0) :
    let e₁ := r 0 + r 1 + r 2
    let e₂ := r 0*r 1 + r 0*r 2 + r 1*r 2
    let e₃ := r 0*r 1*r 2
    product r = (e₁^2+e₂)/(e₁*e₂+e₃) :=
  (six r).trans (value two _ _ _ a b c)

theorem outside (two : (1:K) + 1 = 0) (r : Nat → K)
    (a : r 0 + r 1 ≠ 0) (b : r 0 + r 2 ≠ 0) (c : r 1 + r 2 ≠ 0)
    (ι : R →+* K) (inj : Function.Injective ι)
    (x : ι (MvPolynomial.X 0) = r 0+r 1+r 2)
    (y : ι (MvPolynomial.X 1) = r 0*r 1+r 0*r 2+r 1*r 2)
    (z : ι (MvPolynomial.X 2) = r 0*r 1*r 2) : product r ∉ Set.range ι := by
  have e := generic two r a b c
  have n := nonpolynomial ι inj
  simp only [P,D,map_pow,map_add,map_mul,x,y,z] at n
  rw [e]
  exact n

open Scalar64

def rootAt (v : Array Nat) (i : Nat) := word v[i]!

def numerator (r : Nat → Scalar64) : Scalar64 :=
  (r 0+r 1+r 2)^2 + (r 0*r 1+r 0*r 2+r 1*r 2)

def denominator (r : Nat → Scalar64) : Scalar64 :=
  (r 0+r 1+r 2)*(r 0*r 1+r 0*r 2+r 1*r 2) + r 0*r 1*r 2

set_option maxHeartbeats 2000000 in
theorem at_X :
    numerator (rootAt ptX) = word 16 ∧ denominator (rootAt ptX) = word 49 ∧
    product (rootAt ptX) = word 3 := by
  have h : numerator (rootAt ptX) = word 16 ∧ denominator (rootAt ptX) = word 49 := by
    rw [numerator,pow_two]
    decide +kernel
  refine ⟨h.1,h.2,?_⟩
  have t := generic (K:=Scalar64) (by decide) (rootAt ptX) (by decide) (by decide) (by decide)
  change _ = numerator (rootAt ptX) / denominator (rootAt ptX) at t
  rw [t,h.1,h.2,div_eq_mul_inv]
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem at_Y : product (rootAt ptY) = 0 := by
  have h : numerator (rootAt ptY) = 0 := by
    rw [numerator,pow_two]
    decide +kernel
  have t := generic (K:=Scalar64) (by decide) (rootAt ptY) (by decide) (by decide) (by decide)
  change _ = numerator (rootAt ptY) / denominator (rootAt ptY) at t
  rw [t,h,zero_div]

end
end JFlat.KRows
