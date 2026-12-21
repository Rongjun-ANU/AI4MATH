/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Transport
import JFlat.Four

namespace JFlat.Disk
noncomputable section

/-- The coefficients of the one-variable closed evaluation. The zero
coefficient is the ordinary pairing. The sum is the value at E=1. -/
def unitValue (q : ℕ →₀ F) := Finsupp.linearCombination F (fun _ : ℕ => (1 : F)) q

def Homogeneous (q : ℕ →₀ F) (d : ℤ) : Prop := ∀ k, q k ≠ 0 → d = 6*(k : ℤ)

theorem constant_term {q : ℕ →₀ F} {d : ℤ} (h : Homogeneous q d) :
    q 0 = if d = 0 then unitValue q else 0 := by
  split
  next hd =>
    have e : q = Finsupp.single 0 (q 0) := by
      ext k
      by_cases hk : k = 0
      · simp [hk]
      · have zero : q k = 0 := by
          by_contra c
          have := h k c
          omega
        simp [zero, Ne.symm hk]
    unfold unitValue
    conv => rhs; rw [e, Finsupp.linearCombination_single]
    simp
  next hd =>
    by_contra c
    have := h 0 c
    omega

/-- A character records an E=1 evaluation on an integral representative,
including its degree. It need not factor through the ordinary state space.
In particular two lifts of one ordinary class can have different values. -/
structure Character (A : Boundary) where
  represents : A.Free → Column → Prop
  polynomial : ∀ {x y a b}, represents x a → represents y b →
    ∃ q : ℕ →₀ F, Homogeneous q (a.degree + b.degree) ∧
      unitValue q = digit (pairing a b) 0 ∧ A.testing y (A.classOf x) = q 0

/-- A direct consequence of the homogeneous polynomial rule and a
verified binary value of the closed dot product. -/
theorem read_pair {A : Boundary} (X : Character A) {x y : A.Free} {a b : Column}
    (hx : X.represents x a) (hy : X.represents y b) (binary : pairing a b ≤ 1) :
    A.testing y (A.classOf x) =
      if a.degree + b.degree = 0 ∧ pairing a b = 1 then 1 else 0 := by
  obtain ⟨q,h,one,zero⟩ := X.polynomial hx hy
  rw [zero, constant_term h, one]
  have e : pairing a b = 0 ∨ pairing a b = 1 := by omega
  rcases e with h0|h1
  · simp [h0,digit]
  · simp [h1,digit]

/-- A rank T reduced bilinear form covers all incoming foams. No
nondegeneracy is required after reducing the parameter. -/
def Reduced (A : Boundary) (n : ℕ) : Prop := ∃ G : Mat n n, A.Pullback G

theorem reduced_bound {A : Boundary} {n : ℕ} (h : Reduced A n) : A.Bound n := by
  obtain ⟨G,g⟩ := h
  exact A.tait_bound g

end
end JFlat.Disk
