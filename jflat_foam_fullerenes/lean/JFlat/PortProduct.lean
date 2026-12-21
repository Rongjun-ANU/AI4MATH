/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PortLift

/-! The degree gaps telescope in every nonzero summand of a product.
Reconstruction and specialization therefore respect composition. -/
namespace JFlat.Disk.Transfer

noncomputable section
open Matrix Polynomial
variable {m n l : ℕ} {a : Fin n → ℤ} {b : Fin m → ℤ} {c : Fin l → ℤ}
    {s t : ℤ} {A : Mat m n} {B : Mat l m}

theorem Graded.comp (u : Graded a b s A) (v : Graded b c t B) :
    Graded a c (s+t) (B*A) := by
  intro i j h
  by_contra hn
  apply h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_contra nz
  obtain ⟨x,hx⟩ := u k j (right_ne_zero_of_mul nz)
  obtain ⟨y,hy⟩ := v i k (left_ne_zero_of_mul nz)
  exact hn ⟨x+y,by omega⟩

theorem polynomial_mul (u : Graded a b s A) (v : Graded b c t B) :
    polynomial b c t B * polynomial a b s A = polynomial a c (s+t) (B*A) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply,polynomial,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  by_cases nz : B i k * A k j = 0
  · rcases mul_eq_zero.mp nz with z|z <;> simp [z]
  obtain ⟨x,hx⟩ := u k j (right_ne_zero_of_mul nz)
  obtain ⟨y,hy⟩ := v i k (left_ne_zero_of_mul nz)
  have d : a j + (s+t) - c i = 6 * ((y+x : ℕ) : ℤ) := by omega
  rw [exponent_eq hx,exponent_eq hy,exponent_eq d,pow_add,map_mul]
  ac_rfl

theorem specialize_mul (u : Graded a b s A) (v : Graded b c t B) :
    specialize b c t B * specialize a b s A = specialize a c (s+t) (B*A) := by
  rw [← u.at_zero,← v.at_zero,← (u.comp v).at_zero,← polynomial_mul u v,
    ← coe_evalRingHom,Matrix.map_mul]

theorem compositions (u : Graded a b s A) (v : Graded b c t B) (z : B*A = 0) :
    polynomial b c t B * polynomial a b s A = 0 ∧
    specialize b c t B * specialize a b s A = 0 := by
  rw [polynomial_mul u v,specialize_mul u v,z,polynomial_zero]
  exact ⟨rfl,by ext i j; simp [specialize]⟩

end

end JFlat.Disk.Transfer

/-! A full opposite-degree Gram matrix is invertible over the polynomial
ring. Pairing a transfer with the target generators preserves both ranks. -/
namespace JFlat.Disk.Transfer

noncomputable section
open Matrix
variable {m n : ℕ} {a : Fin n → ℤ} {b : Fin m → ℤ} {s : ℤ}
  {G : Mat m m} {P : Mat m n}

theorem Saturated.unit_polynomial (g : Saturated b G) : IsUnit (polynomial b (-b) 0 G) := by
  have h := (isUnit_iff_isUnit_det _).mp g.unit_one
  refine ⟨⟨polynomial b (-b) 0 G, polynomial (-b) b 0 G⁻¹, ?_, ?_⟩,rfl⟩
  · rw [polynomial_mul g.inverse_grades g.grades,add_zero,mul_nonsing_inv _ h,polynomial_id]
  rw [polynomial_mul g.grades g.inverse_grades,add_zero,nonsing_inv_mul _ h,polynomial_id]

theorem Saturated.solve_polynomial (g : Saturated b G) (hp : Graded a (-b) s P) :
    polynomial b (-b) 0 G * polynomial a b s (solve G P) = polynomial a (-b) s P := by
  rw [polynomial_mul (g.graded_solution hp) g.grades,add_zero,g.solve_eq]

theorem Saturated.solve_zero (g : Saturated b G) (hp : Graded a (-b) s P) :
    specialize b (-b) 0 G * specialize a b s (solve G P) = specialize a (-b) s P := by
  rw [specialize_mul (g.graded_solution hp) g.grades,add_zero,g.solve_eq]

theorem Saturated.ranks (g : Saturated b G) (hp : Graded a (-b) s P) :
    (solve G P).rank = P.rank ∧
    (specialize a b s (solve G P)).rank = (specialize a (-b) s P).rank := by
  constructor
  · have h := rank_mul_eq_right_of_isUnit_det G (solve G P)
      ((isUnit_iff_isUnit_det _).mp g.unit_one)
    rwa [g.solve_eq,eq_comm] at h
  have h := rank_mul_eq_right_of_isUnit_det _ (specialize a b s (solve G P))
    ((isUnit_iff_isUnit_det _).mp g.unit_zero)
  rwa [g.solve_zero hp,eq_comm] at h

end

end JFlat.Disk.Transfer
