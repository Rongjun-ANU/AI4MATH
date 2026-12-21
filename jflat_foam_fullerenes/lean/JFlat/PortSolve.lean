/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PortDegree

/-! Solving for transfer coordinates over the binary field. No hypothesis
on the support of the solution or invertibility at E = 1 is required. -/
namespace JFlat.Disk.Transfer

noncomputable section
open Matrix
variable {m n : ℕ} {a : Fin n → ℤ} {b : Fin m → ℤ}
  {s : ℤ} {G : Mat m m} {P : Mat m n}

theorem Saturated.unit_one (g : Saturated b G) : IsUnit G := by
  apply mulVec_injective_iff_isUnit.mp
  intro v w h
  apply sub_eq_zero.mp
  funext j
  apply g.support (fun _ => True) (by simp) (v-w) _ j trivial
  intro i _
  rw [mulVec_sub,h,sub_self,Pi.zero_apply]

def solve (G : Mat m m) (P : Mat m n) : Mat m n := G⁻¹ * P

theorem Saturated.solve_eq (g : Saturated b G) (P : Mat m n) : G * solve G P = P := by
  rw [solve,← Matrix.mul_assoc,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp g.unit_one),
    Matrix.one_mul]

theorem Saturated.graded_solution (g : Saturated b G) (hp : Graded a (-b) s P) :
    Graded a b s (solve G P) := by
  intro i j nz
  by_contra bad
  apply nz
  refine g.support (fun d => ¬ Allowed (a j+s) d)
    (fun _ _ h u v => h (v.trans u)) (fun k => solve G P k j) ?_ i bad
  intro k h
  change (G * solve G P) k j = 0
  rw [g.solve_eq]
  exact by_contra fun nz' => h (hp k j nz')

theorem Saturated.inverse_grades (g : Saturated b G) : Graded (-b) b 0 G⁻¹ := by
  have h : Graded (-b) (-b) 0 (1 : Mat m m) := by
    intro i j hij
    have t : i = j := by by_contra u; simp [u] at hij
    exact ⟨0,by simp [t]⟩
  simpa [solve] using g.graded_solution h

end

end JFlat.Disk.Transfer
