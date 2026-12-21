/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PortSolve
import JFlat.GradedDet

/-! Recover the entire polynomial entry from its value at one and its degree.
Only the degree-preserving part survives at zero. -/
namespace JFlat.Disk.Transfer

noncomputable section
open Matrix Polynomial
variable {m n : ℕ} {a : Fin n → ℤ} {b : Fin m → ℤ} {s : ℤ} {A : Mat m n}

def exponent (x y : ℤ) : ℕ := ((x-y)/6).toNat

theorem exponent_eq {x y : ℤ} {k : ℕ} (h : x-y = 6 * (k : ℤ)) :
    exponent x y = k := by unfold exponent; omega

def polynomial (a : Fin n → ℤ) (b : Fin m → ℤ) (s : ℤ) (A : Mat m n) :
    Matrix (Fin m) (Fin n) F[X] :=
  fun i j => C (A i j) * X ^ exponent (a j + s) (b i)

theorem reconstruct (Q : Matrix (Fin m) (Fin n) F[X])
    (h : ∀ i j, Homogeneous (Q i j).coeff (a j + s - b i)) :
    Graded a b s (Q.map (eval 1)) ∧ polynomial a b s (Q.map (eval 1)) = Q := by
  constructor
  · intro i j nz
    obtain ⟨k,t,_⟩ := GradedDet.entry (h i j) (by intro e; simp [e] at nz)
    exact ⟨k,t⟩
  apply Matrix.ext
  intro i j
  by_cases z : Q i j = 0
  · simp [polynomial,z]
  obtain ⟨k,t,hk⟩ := GradedDet.entry (h i j) z
  simpa only [polynomial,Matrix.map_apply,exponent_eq t] using hk.symm

theorem at_one (a : Fin n → ℤ) (b : Fin m → ℤ) (s : ℤ) (A : Mat m n) :
    (polynomial a b s A).map (eval 1) = A := by
  ext i j
  simp [polynomial]

theorem Graded.at_zero (h : Graded a b s A) :
    (polynomial a b s A).map (eval 0) = specialize a b s A := by
  ext i j
  by_cases z : A i j = 0
  · simp [polynomial,specialize,z]
  obtain ⟨k,t⟩ := h i j z
  by_cases eq : a j + s = b i
  · simp [polynomial,specialize,eq,exponent]
  have kn : k ≠ 0 := by omega
  simp [polynomial,specialize,eq,exponent_eq t,zero_pow kn]

theorem polynomial_zero (a : Fin n → ℤ) (b : Fin m → ℤ) (s : ℤ) :
    polynomial a b s 0 = 0 := by
  apply Matrix.ext
  intro i j
  simp [polynomial]

theorem polynomial_id (a : Fin n → ℤ) : polynomial a a 0 1 = 1 := by
  apply Matrix.ext
  intro i j
  by_cases e : i = j <;> simp [polynomial,Matrix.one_apply,e,exponent]

end

end JFlat.Disk.Transfer
