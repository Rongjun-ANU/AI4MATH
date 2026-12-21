/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.IntegralIndex

/-! A graded integral enlargement is obtained by replacing one column
by its quotient by E. In the new basis the old inclusion is diagonal.
Its quotient is one binary coordinate, read off at E = 0. -/
namespace JFlat.Integral
noncomputable section
open Matrix Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T G H U : Sq ι} {p q : ι}

def scale (p : ι) : ι → S := fun i => if i = p then X else 1

structure Replaced (T U : Sq ι) (p : ι) : Prop where
  unit : U.det = 1
  identity : T = U * diagonal (scale p)

namespace Replaced
variable (a : Replaced T U p)

include a in
theorem numerator : T.col p = (X : S) • U.col p := by
  funext i
  rw [a.identity,col_apply,mul_diagonal,Pi.smul_apply,smul_eq_mul,col_apply]
  simp [scale,mul_comm]

include a in
theorem unchanged {j : ι} (h : j ≠ p) : T.col j = U.col j := by
  funext i
  rw [a.identity,col_apply,mul_diagonal,col_apply]
  simp [scale,h]

include a in
theorem range (v : ι → S) :
    (∃ w, T.mulVec w = U.mulVec v) ↔ atZero (v p) = 0 := by
  rw [a.identity]
  constructor
  · rintro ⟨w,h⟩
    rw [← mulVec_mulVec] at h
    rw [← faithful a.unit h,mulVec_diagonal]
    simp [scale,atZero]
  · intro h
    obtain ⟨b,e⟩ := divides h
    refine ⟨Function.update v p b,?_⟩
    rw [← mulVec_mulVec]
    apply congrArg U.mulVec
    funext i
    rw [mulVec_diagonal]
    by_cases t : i = p
    · subst i
      simp [scale,e]
    · simp [scale,t]

include a in
theorem proper : ¬ ∃ w, T.mulVec w = U.col p := by
  rw [← mulVec_single_one,a.range]
  simp

include a in
theorem all_multiples (x : ι → S) : ∃ w, T.mulVec w = (X : S) • x := by
  obtain ⟨v,rfl⟩ := onto a.unit x
  rw [← mulVec_smul,a.range,Pi.smul_apply,smul_eq_mul]
  simp [atZero]

include a in
/-- In coordinates of U, the quotient class is exactly the residue of
the p-th coordinate. There are two classes, distinguished by 0 and 1. -/
theorem classes (v w : ι → S) :
    (∃ z, T.mulVec z = U.mulVec v - U.mulVec w) ↔ atZero (v p) = atZero (w p) := by
  rw [← mulVec_sub,a.range,Pi.sub_apply,map_sub,sub_eq_zero]

include a in
theorem generate (x : ι → S) :
    ∃ (w : ι → S) (b : F), x = T.mulVec w + C b • U.col p := by
  obtain ⟨v,rfl⟩ := onto a.unit x
  let b := atZero (v p)
  have h : atZero (v p) = atZero ((C b • Pi.single p (1:S)) p) := by
    simp [b,atZero]
  obtain ⟨w,e⟩ := (a.classes v (C b • Pi.single p 1)).mpr h
  rw [mulVec_smul,mulVec_single_one] at e
  exact ⟨w,b,(sub_add_cancel _ _).symm.trans (congrArg (· + C b • U.col p) e.symm)⟩

include a in
/-- The map induced by multiplication by E in the old basis has
only its p-th residue possibly nonzero. It assumes both values. -/
theorem image (v : ι → S) :
    ∃ w, T.mulVec w = (X : S) • U.mulVec v ∧ atZero ∘ w = Pi.single p (atZero (v p)) := by
  refine ⟨fun i => if i = p then v i else X * v i,?_,?_⟩
  · rw [a.identity,← mulVec_mulVec,← mulVec_smul]
    apply congrArg U.mulVec
    funext i
    rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
    by_cases h : i = p <;> simp [scale,h]
  · funext i
    by_cases h : i = p <;> simp [h,atZero]

end Replaced

theorem replace (det : T.det = X) (zero : (T.map atZero).col p = 0) :
    ∃ U, Replaced T U p := by
  have z : ∀ i, atZero (T i p) = 0 := fun i => congrFun zero i
  obtain ⟨U,e,h,k⟩ := factor z
  refine ⟨U,⟨?_,?_⟩⟩
  · apply mul_left_cancel₀ (X_ne_zero (R:=F))
    rw [mul_one,← e,det]
  · ext i j : 1
    rw [mul_diagonal]
    change T.col j i = U.col j i * _
    by_cases hj : j = p
    · subst j
      rw [h,Pi.smul_apply,smul_eq_mul]
      simp [scale,mul_comm]
    · rw [k j hj]
      simp [scale,hj]

theorem dependency (det : T.det = X) :
    ∃ v : ι → F, v ≠ 0 ∧ (T.map atZero).mulVec v = 0 := by
  by_contra no
  have ker : LinearMap.ker (T.map atZero).mulVecLin = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra ne
    exact no ⟨v,ne,hv⟩
  have inj : Function.Injective (T.map atZero).mulVec := LinearMap.ker_eq_bot.mp ker
  have unit := (isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp inj)
  have h : (T.map atZero).det = atZero T.det := (atZero.map_det T).symm
  exact unit.ne_zero (by rw [h,det]; simp [atZero])

omit [Fintype ι] in
theorem two_coordinates (different : p ≠ q) (v : ι → F)
    (support : ∀ i, i ≠ p → i ≠ q → v i = 0) :
    v = v p • Pi.single p 1 + v q • Pi.single q 1 := by
  funext i
  by_cases a : i = p
  · subst i
    simp [different]
  by_cases b : i = q
  · subst i
    simp [different.symm]
  simp [a,b,support i a b]

/-- A mixed relation would identify two nonzero classes of different
degrees. Only separation of those two classes is needed. -/
theorem singular_column (different : p ≠ q)
    (form : G = Tᵀ * H * T) (disc : G.det = X^2)
    (fp : ∀ i, atZero (G i p) = 0) (fq : ∀ i, atZero (G i q) = 0)
    (det : T.det = X)
    (separate : (T.map atZero).col p + (T.map atZero).col q = 0 →
      (T.map atZero).col p = 0) :
    (T.map atZero).col p = 0 ∨ (T.map atZero).col q = 0 := by
  obtain ⟨v,ne,hv⟩ := dependency det
  have g : (G.map atZero).mulVec v = 0 := by
    rw [form,Matrix.map_mul,← mulVec_mulVec,hv,mulVec_zero]
  have e := two_coordinates different v ((radical different disc fp fq v).mp g)
  have h := congrArg (T.map atZero).mulVec e
  rw [hv,mulVec_add,mulVec_smul,mulVec_smul,mulVec_single_one,mulVec_single_one] at h
  rcases binary (v p) with l|l <;> rcases binary (v q) with r|r
  · exact False.elim (ne (by simpa [l,r] using e))
  · exact .inr (by simpa [l,r] using h.symm)
  · exact .inl (by simpa [l,r] using h.symm)
  · exact .inl (separate (by simpa [l,r] using h.symm))

/-- All integral extensions in a free lattice, before the degree test. -/
theorem alternatives (different : p ≠ q)
    (form : G = Tᵀ * H * T) (disc : G.det = X^2)
    (fp : ∀ i, atZero (G i p) = 0) (fq : ∀ i, atZero (G i q) = 0)
    (separate : H.det = 1 → (T.map atZero).col p + (T.map atZero).col q = 0 →
      (T.map atZero).col p = 0) :
    T.det = 1 ∨ (T.det = X ∧ H.det = 1 ∧
      ((∃ U, Replaced T U p) ∨ (∃ U, Replaced T U q))) := by
  rcases index form disc with unit|⟨det,h⟩
  · exact .inl unit
  refine .inr ⟨det,h,?_⟩
  exact (singular_column different form disc fp fq det (separate h)).imp (replace det) (replace det)

end
end JFlat.Integral
