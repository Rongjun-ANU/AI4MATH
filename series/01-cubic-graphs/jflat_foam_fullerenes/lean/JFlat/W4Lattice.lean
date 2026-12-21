/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.W4Alternatives
import JFlat.FreeCoordinates
import JFlat.OrdinaryStack

/-! Identify all four Gram matrices in free coordinates and reduce
the W4 alternatives to the two ordinary calculations. -/
namespace JFlat.Disk.W4Index
noncomputable section
open Matrix Integral Spherical.Fixed Spherical.Fixed.Ordinary
variable {K L : Type} [Field K] [Field L] {r : Roots L} {A : Boundary}
  {t small enlarged : Frame} {z : WResult} {j n : ℕ} {s : ℤ} {g : Bits}
  {Y : Form r A (size t j)} {R : Rows t j n}

def inclusion (B : FreeData Y n) (P : Placed Y R) : Sq (Fin n) :=
  Matrix.of fun i k => B.total (P.pieces k) i

theorem congruence (h : unitCheck t j n s g = true) (dir : r.Direct t) (hj : j < 4)
    (B : FreeData Y n) (P : Placed Y R) :
    gram t j n g = (inclusion B P)ᵀ * B.H * inclusion B P := by
  rw [Matrix.mul_assoc]
  ext i k : 1
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  rw [← placement h dir hj P,B.evaluation]
  rfl

theorem unimodular (h : unitCheck t j n s g = true) (dir : r.Direct t) (hj : j < 4)
    (B : FreeData Y n) (P : Placed Y R) (det : (gram t j n g).det = 1) :
    Function.Bijective (inclusion B P).mulVec := by
  rw [congruence h dir hj B P,det_mul] at det
  have prod : IsUnit (((inclusion B P)ᵀ * B.H).det * (inclusion B P).det) := by
    rw [det]
    exact isUnit_one
  have u := isUnit_of_mul_isUnit_right prod
  exact ⟨mulVec_injective_of_det_mem_nonZeroDivisors u.mem_nonZeroDivisors,
    mulVec_surjective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr u)⟩

theorem constant (h : Data t z)
    (ok : compareBlock 180 180 t.values[0]! t.values[0]! z.base[0]! = true) :
    (rawGram t z).map atZero = decode 180 180 z.base[0]! := by
  ext i k
  have u := (Bool.and_eq_true_iff.mp (Roots.block_bit ok i k)).2
  change (((degree t 0 k + degree t 0 i == 0 &&
    pairing (t.v 0 k.val) (t.v 0 i.val) == 1) ==
    (bitsAt z.base[0]! k.val).testBit i.val) = true) at u
  rw [(entry h.a i k).2.1] at u
  change (rawGram t z i k).eval 0 = digit _ _
  rw [← Polynomial.coeff_zero_eq_eval_zero,rawGram,coeff h.a,digit,← eq_of_beq u]
  simp [add_comm]

theorem rank_congruence {T G H : Sq (Fin n)} (form : G = Tᵀ * H * T) (det : T.det = 1) :
    (G.map atZero).rank = (H.map atZero).rank := by
  have u : IsUnit (T.map atZero).det := by
    have e : (T.map atZero).det = atZero T.det := (atZero.map_det T).symm
    rw [e,det,map_one]
    exact isUnit_one
  have v : IsUnit (Tᵀ.map atZero).det := by
    have e : (Tᵀ.map atZero).det = atZero Tᵀ.det := (atZero.map_det Tᵀ).symm
    rw [e,det_transpose,det,map_one]
    exact isUnit_one
  rw [form,Matrix.map_mul,Matrix.map_mul,rank_mul_eq_left_of_isUnit_det _ _ u,
    rank_mul_eq_right_of_isUnit_det _ _ v]

variable {V α : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem lattice (trace : wFrames = some (t,small,enlarged))
    {X : Form r A (size t 0)} {U : Rows t 0 180} (B : FreeData X 180)
    (P : Placed X U) (f : F →+* K)
    (weights : ∀ i, ∀ a ∈ P.pieces i, B.deg a = degree t 0 i)
    (tests : TwoPoint (B.tests f) V α) :
    ((inclusion B P).det = 1 ∧ A.Bound 178) ∨
    ((inclusion B P).det = Polynomial.X ∧ B.H.det = 1 ∧
      (∃ W, Replaced (inclusion B P) W first) ∧
      TripleDots.InELattice X (Form.sum A (P.pieces first))) := by
  obtain ⟨z,e,c⟩ := w4_certificate
  have d := data trace e
  have form := congruence d.a (r.direct_w4 trace).1 (by decide) B P
  have g : Columns (B.tests f) t (inclusion B P) := fun i => B.graded f _ _ (weights i)
  rcases exhaust _ d c form g tests with eq|⟨det,unit,W,rep⟩
  · have h := (Bool.and_eq_true_iff.mp four_replay).2
    rw [trace,e] at h
    simp only [wPass,Bool.and_eq_true] at h
    have rank := rank_congruence form eq
    rw [constant d h.1.1.1.1.1.1,c.reducedGram] at rank
    have bound := A.pullback_bound B.pullback
    rw [← rank] at bound
    exact .inl ⟨eq,bound⟩
  · exact .inr ⟨det,unit,⟨W,rep⟩,B.inE _ rep.numerator⟩

end
end JFlat.Disk.W4Index
