import ParityTunneling.TransferSpectrum
import ParityTunneling.Windows
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Spectral radii of the two concrete transfer matrices. -/
namespace ParityTunneling.FiveFold
open Matrix Polynomial Finset

noncomputable def characterRadius : ℝ := (27+9*Real.sqrt 5)/2

private theorem real_roots (x : ℝ) :
    (x:ℂ) ∈ spectrum ℂ characterMatrix ↔ x+4=0 ∨ x^2+3*x+1=0 ∨ x^2+7*x+1=0 ∨
      x^2+12*x+16=0 ∨ x^2+27*x+81=0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,character_charpoly,Polynomial.IsRoot]
  simp only [eval_mul,eval_pow,eval_add,eval_X,eval_ofNat,eval_one]
  have coe : ((((x+4)^2*(x^2+3*x+1)^4*(x^2+7*x+1)^2*(x^2+12*x+16)*(x^2+27*x+81)^2 : ℝ) : ℂ)) =
      ((x:ℂ)+4)^2*((x:ℂ)^2+3*x+1)^4*((x:ℂ)^2+7*x+1)^2*
        ((x:ℂ)^2+12*x+16)*((x:ℂ)^2+27*x+81)^2 := by push_cast; rfl
  rw [← coe,Complex.ofReal_eq_zero]
  simp [mul_eq_zero,or_assoc]

private theorem real_quadratic {x a b t : ℝ} (hx : x^2+a*x+b=0) (ht : t^2=a^2-4*b) :
    x=(-a+t)/2 ∨ x=(-a-t)/2 := by
  have z : (2*x+a-t)*(2*x+a+t)=0 := by nlinarith only [hx,ht]
  rcases mul_eq_zero.mp z with h|h
  · left; linarith
  · right; linarith

theorem character_max_modulus : IsGreatest ((fun z : ℂ => ‖z‖) '' spectrum ℂ characterMatrix)
    characterRadius := by
  let t := Real.sqrt 5
  have sq : t^2=5 := Real.sq_sqrt (by norm_num)
  have hp : 0≤t := Real.sqrt_nonneg _
  have hpos : 0<characterRadius := by change 0<(27+9*t)/2; linarith
  constructor
  · refine ⟨((-characterRadius : ℝ) : ℂ), (real_roots _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))),?_⟩
    · change (-( (27+9*t)/2 ))^2+27*(-((27+9*t)/2))+81=0
      nlinarith only [sq]
    · simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos]
  · rintro _ ⟨z,hz,rfl⟩
    have re := hz
    rw [character_hermitian.spectrum_eq_image_range] at re
    obtain ⟨x,_,rfl⟩ := re
    change ‖(x:ℂ)‖ ≤ (27+9*t)/2
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    rcases (real_roots x).mp hz with h|h|h|h|h
    · constructor <;> linarith
    · rcases real_quadratic (t:=t) h (by nlinarith only [sq]) with h|h <;> constructor <;> linarith
    · rcases real_quadratic (t:=3*t) h (by nlinarith only [sq]) with h|h <;> constructor <;> linarith
    · rcases real_quadratic (t:=4*t) h (by nlinarith only [sq]) with h|h <;> constructor <;> linarith
    · rcases real_quadratic (t:=9*t) h (by nlinarith only [sq]) with h|h <;> constructor <;> linarith

private theorem radius_of_greatest (A : Matrix Index Index ℂ) (r : ℝ)
    (h : IsGreatest ((fun z : ℂ => ‖z‖) '' spectrum ℂ A) r) :
    spectralRadius ℂ A = ENNReal.ofReal r := by
  rw [spectralRadius_eq_of_unital]
  obtain ⟨⟨w,hw,eq⟩,upper⟩ := h
  apply le_antisymm
  · apply iSup₂_le
    intro z hz
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (upper ⟨z,hz,rfl⟩)
  · apply le_iSup₂_of_le w hw
    rw [← eq]
    simp

theorem character_spectral_radius :
    spectralRadius ℂ characterMatrix = ENNReal.ofReal ((27+9*Real.sqrt 5)/2) :=
  radius_of_greatest _ _ character_max_modulus

/-- Unsigned transfer with entries counted by the complete two-belt filling enumeration. -/
def multiplicity (i j : Index) := (Windows.five.paths[i.val]!)[j.val]!
def unsignedMatrix : Matrix Index Index ℂ := fun i j => (multiplicity i j : ℂ)

private def orbit (i : Index) : Bool :=
  let v := states[i.val]!
  let d := (v.idxOf .green + 5 - v.idxOf .blue)%5
  d == 1 || d == 4

private def wa (i : Index) : Int := if orbit i then 2 else 1
private def wb (i : Index) : Int := if orbit i then 0 else 1
private noncomputable def weight (i : Index) : ℝ := wa i + wb i*Real.sqrt 5
noncomputable def perronRate : ℝ := 14+6*Real.sqrt 5

private theorem weight_pos (i : Index) : 0<weight i := by
  rcases Bool.eq_false_or_eq_true (orbit i) with h|h <;> simp [weight,wa,wb,h] <;> positivity

private theorem weighted_sum (i : Index) :
    (∑ j, (multiplicity i j : ℝ)*weight j) = perronRate*weight i := by
  have cert : ∀ k : Index,
      (∑ j, (multiplicity k j : Int)*wa j) = 14*wa k+30*wb k ∧
      (∑ j, (multiplicity k j : Int)*wb j) = 6*wa k+14*wb k := by native_decide
  have ha : (∑ j, (multiplicity i j : ℝ)*(wa j : ℝ))=14*(wa i : ℝ)+30*(wb i : ℝ) := by
    exact_mod_cast (cert i).1
  have hb : (∑ j, (multiplicity i j : ℝ)*(wb j : ℝ))=6*(wa i : ℝ)+14*(wb i : ℝ) := by
    exact_mod_cast (cert i).2
  simp only [weight,mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul,ha,hb,perronRate]
  nlinarith only [congrArg (fun q : ℝ => 6*(wb i : ℝ)*q) (Real.sq_sqrt (by norm_num : (0:ℝ)≤5))]

/-- The lifted two-orbit Perron vector has strictly positive coordinates. -/
theorem unsigned_perron_vector :
    ∃ w : Index → ℝ, (∀ i, 0<w i) ∧ ∀ i, (∑ j, (multiplicity i j : ℝ)*w j) = perronRate*w i :=
  ⟨weight,weight_pos,weighted_sum⟩

private theorem unsigned_eigen : (perronRate:ℂ) ∈ spectrum ℂ unsignedMatrix := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  let v : Index → ℂ := fun i => (weight i : ℂ)
  apply Module.End.hasEigenvalue_of_hasEigenvector (x:=v)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,?_⟩
  · funext i
    change (∑ j, (multiplicity i j : ℂ)*(weight j : ℂ)) = (perronRate:ℂ)*(weight i:ℂ)
    exact_mod_cast weighted_sum i
  · intro h
    have atZero : (weight (0:Index) : ℂ) = 0 := congrFun h 0
    exact (weight_pos 0).ne' (by exact_mod_cast atZero)

private theorem unsigned_spectral_bound {z : ℂ} (hz : z∈spectrum ℂ unsignedMatrix) :
    ‖z‖ ≤ perronRate := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨v,hm,ne⟩ := hz.exists_hasEigenvector
  let relative (j : Index) := ‖v j‖ / weight j
  obtain ⟨i,_,hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty relative
  have maximum (j : Index) : relative j ≤ relative i := by
    rw [← hmax]
    exact Finset.le_sup' relative (Finset.mem_univ j)
  have bh (j) : ‖v j‖ ≤ relative i*weight j := (div_le_iff₀ (weight_pos j)).mp (maximum j)
  have positive : 0<‖v i‖ := by
    by_contra! h
    have zero : relative i=0 := by simp [relative,le_antisymm h (norm_nonneg _)]
    apply ne
    funext j
    exact norm_le_zero_iff.mp (by simpa [zero] using bh j)
  have eq : (∑ j, (multiplicity i j:ℂ)*v j) = z*v i :=
    congrFun (Module.End.mem_eigenspace_iff.mp hm) i
  have bound : ‖z‖*‖v i‖ ≤ perronRate*‖v i‖ := calc
    ‖z‖*‖v i‖ = ‖∑ j, (multiplicity i j : ℂ)*v j‖ := by rw [eq,norm_mul]
    _ ≤ ∑ j, ‖(multiplicity i j : ℂ)*v j‖ := norm_sum_le _ _
    _ ≤ ∑ j, relative i*((multiplicity i j : ℝ)*weight j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,Complex.norm_natCast]
      simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (bh j) (Nat.cast_nonneg (multiplicity i j) : (0:ℝ)≤_)
    _ = perronRate*‖v i‖ := by
      rw [← Finset.mul_sum,weighted_sum]
      unfold relative
      field_simp [ne_of_gt (weight_pos i)]
  exact le_of_mul_le_mul_right bound positive

theorem unsigned_spectral_radius :
    spectralRadius ℂ unsignedMatrix = ENNReal.ofReal (14+6*Real.sqrt 5) := by
  apply radius_of_greatest unsignedMatrix perronRate
  constructor
  · refine ⟨(perronRate:ℂ),unsigned_eigen,?_⟩
    change ‖(perronRate:ℂ)‖ = perronRate
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    unfold perronRate
    positivity
  · rintro _ ⟨z,hz,rfl⟩
    exact unsigned_spectral_bound hz

end ParityTunneling.FiveFold
