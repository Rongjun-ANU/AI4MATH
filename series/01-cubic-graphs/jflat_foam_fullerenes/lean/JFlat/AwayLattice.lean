/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.IntegralTests

/-! Recognize the lattice from the homogeneous states away from a single
degree. The distinguished column can be divided by E only in the second
case. Reduction of its coefficient detects the missing class. -/
namespace JFlat.Integral
noncomputable section
open Matrix Polynomial Submodule
variable {ι K β : Type} [Fintype ι] [DecidableEq ι] [Field K]
  {H T U B : Sq ι} {w : ι → ℤ} {p : ι} {e : ℤ}

namespace Tests
variable (D : Tests K β H)

/-- The S-span of all homogeneous states in degrees other than e. -/
def away (e : ℤ) : Submodule S (ι → S) :=
  span S {v | ∃ d : ℤ, d ≠ e ∧ D.Graded v d}

omit [DecidableEq ι] in
theorem read_sum (U : Sq ι) (x : ι → S) (b : β) :
    D.observe (D.reduce (U.mulVec x)) b =
      ∑ i, D.residue (x i) * D.observe (D.reduce (U.col i)) b := by
  have eq : D.reduce (U.mulVec x) = ∑ i, D.residue (x i) • D.reduce (U.col i) := by
    funext j
    rw [Finset.sum_apply]
    change D.residue (∑ i, U j i * x i) = ∑ i, D.residue (x i) * D.residue (U j i)
    simp only [map_sum,map_mul,mul_comm]
  rw [eq,map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]

/-- The divided column has weight e. A tester that sees it annihilates
all the other columns and every homogeneous state of different weight. -/
theorem missing_coordinate (unit : H.det = 1) (rep : Replaced T U p)
    (gr : ∀ i, D.Graded (T.col i) (w i)) (hp : w p - 6 = e)
    (skip : ∀ i, w i ≠ e) {d : ℤ} {x : ι → S}
    (g : D.Graded (U.mulVec x) d) (ne : d ≠ e) : atZero (x p) = 0 := by
  have det : (U.map D.residue).det = D.residue U.det := (D.residue.map_det U).symm
  have li := Matrix.linearIndependent_cols_of_isUnit
    ((isUnit_iff_isUnit_det (U.map D.residue)).mpr (by rw [det,rep.unit,map_one]; exact isUnit_one))
  have seen : D.observe (D.reduce (U.col p)) ≠ 0 :=
    fun h => li.ne_zero p (D.detect unit (h.trans (map_zero D.observe).symm))
  obtain ⟨b,hb⟩ := Function.ne_iff.mp seen
  change D.observe (D.reduce (U.col p)) b ≠ 0 at hb
  have gp := D.quotient_weight (gr p) rep.numerator
  rw [hp] at gp
  have opp : e + D.deg b = 0 := by
    by_contra h
    exact hb (D.support gp b h)
  have zero := D.support g b (by omega)
  rw [D.read_sum,Finset.sum_eq_single p] at zero
  · apply D.bit.injective
    rw [map_zero]
    exact (mul_eq_zero.mp zero).resolve_right hb
  · intro i _ h
    have gi := gr i
    rw [rep.unchanged h] at gi
    have := skip i
    rw [D.support gi b (by omega),mul_zero]
  · simp

theorem intrinsic (gr : ∀ i, D.Graded (T.col i) (w i)) (hp : w p - 6 = e)
    (skip : ∀ i, w i ≠ e)
    (cases : T.det = 1 ∨ (H.det = 1 ∧ ∃ U, Replaced T U p)) :
    LinearMap.range T.mulVecLin = D.away e := by
  apply le_antisymm
  · rw [range_mulVecLin]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_span ⟨w i, skip i, gr i⟩
  · apply span_le.mpr
    rintro v ⟨d,ne,g⟩
    rcases cases with h | ⟨unit,U,rep⟩
    · exact onto h v
    obtain ⟨x,rfl⟩ := onto rep.unit v
    exact (rep.range x).mpr (D.missing_coordinate unit rep gr hp skip g ne)

end Tests

/-- Equality of two nonzero Gram determinants forces a change of
generators inside the first lattice to be invertible. -/
theorem same_lattice (disc : (Tᵀ * H * T).det ≠ 0)
    (eq : (Bᵀ * H * B).det = (Tᵀ * H * T).det)
    (sub : ∀ i, B.col i ∈ LinearMap.range T.mulVecLin) :
    (∃ C : Sq ι, IsUnit C ∧ B = T * C) ∧
    LinearMap.range B.mulVecLin = LinearMap.range T.mulVecLin ∧
    LinearIndependent S B.col := by
  choose c hc using sub
  let C : Sq ι := Matrix.of fun i j => c j i
  have changeBasis : B = T * C := by
    ext i j : 1
    exact (congrFun (hc j) i).symm
  have det : C.det * C.det = 1 := by
    apply mul_right_cancel₀ disc
    calc
      _ = (Bᵀ * H * B).det := by
        rw [changeBasis]
        simp only [det_mul,det_transpose]
        ac_rfl
      _ = _ := by rw [eq,one_mul]
  have inv : IsUnit C := (isUnit_iff_isUnit_det C).mpr (isUnit_of_mul_isUnit_left
    (show IsUnit (C.det * C.det) by rw [det]; exact isUnit_one))
  refine ⟨⟨C,inv,changeBasis⟩,?_,?_⟩
  · rw [changeBasis,mulVecLin_mul]
    apply LinearMap.range_comp_of_range_eq_top
    exact LinearMap.range_eq_top.mpr (mulVec_surjective_iff_isUnit.mpr inv)
  · have nz : B.det ≠ 0 := by
      intro h
      apply disc
      rw [← eq,det_mul,h,mul_zero]
    exact Matrix.linearIndependent_cols_of_det_ne_zero nz

end
end JFlat.Integral
