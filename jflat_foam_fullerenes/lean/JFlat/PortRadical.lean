/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PortClosed

/-! The full polynomial radical quotient of the supplied homogeneous
family. The selected classes are a basis over the polynomial ring. -/
namespace JFlat.Disk.Transfer

noncomputable section
open Matrix Polynomial
variable {X K : Type} [Field K] [Fintype X] {p : X → Ports} {r : Roots K}
    {j : Fin 4} {A : Boundary} {n m : ℕ}

namespace ClosedFamily
variable (C : ClosedFamily p r j A)

abbrev Words := C.Label →₀ F[X]
def test : C.Words →ₗ[F[X]] (C.Label → F[X]) :=
  Finsupp.linearCombination F[X] (fun x y => C.closed y x)
abbrev State := C.Words ⧸ LinearMap.ker C.test
def classOf (x : C.Label) : C.State := (LinearMap.ker C.test).mkQ (Finsupp.single x 1)

end ClosedFamily

namespace Selection
variable {C : ClosedFamily p r j A} (S : Selection C n)

theorem identity : S.coordinates S.pick = 1 := by
  have e : S.coeffs S.pick = 1 :=
    Matrix.nonsing_inv_mul S.basis.gram ((isUnit_iff_isUnit_det _).mp S.basis.sat.unit_one)
  rw [coordinates,e]
  exact polynomial_id _

theorem test_columns (xs : Fin m → C.Label) :
    S.integralGram * S.coordinates xs = C.table S.pick xs := by
  simpa only [S.identity,transpose_one,Matrix.one_mul] using S.factor S.pick xs

def vector (x : C.Label) := (S.coordinates (fun _ : Fin 1 => x)).col 0

theorem vector_eq (xs : Fin m → C.Label) (i : Fin m) :
    S.vector (xs i) = (S.coordinates xs).col i := by
  apply mulVec_injective_of_isUnit S.basis.sat.unit_polynomial
  exact funext fun k =>
    (congrFun (congrFun (S.test_columns (fun _ : Fin 1 => xs i)) k) 0).trans
      (congrFun (congrFun (S.test_columns xs) k) i).symm

theorem unit_vector (i : Fin n) : S.vector (S.pick i) = Pi.single i 1 := by
  rw [S.vector_eq,S.identity,← mulVec_single_one,one_mulVec]

def project : C.Words →ₗ[F[X]] (Fin n → F[X]) := Finsupp.linearCombination F[X] S.vector

theorem onto : Function.Surjective S.project := by
  rw [← LinearMap.range_eq_top]
  apply top_unique
  rw [← (Pi.basisFun F[X] (Fin n)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨Finsupp.single (S.pick i) 1,by
    simp [project,Finsupp.linearCombination_single,S.unit_vector]⟩

theorem pairing (v : C.Words) (y : C.Label) :
    C.test v y = S.vector y ⬝ᵥ (S.integralGram *ᵥ S.project v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,Pi.add_apply,ha,hb,map_add,mulVec_add,dotProduct_add]
  | single x c =>
    have h : S.vector y ⬝ᵥ (S.integralGram *ᵥ S.vector x) = C.closed y x :=
      congrFun (congrFun (S.factor (fun _ : Fin 1 => y) (fun _ : Fin 1 => x)) 0) 0
    simp only [ClosedFamily.test,project,Finsupp.linearCombination_single,Pi.smul_apply,
      mulVec_smul,dotProduct_smul,h]

theorem radical : LinearMap.ker C.test = LinearMap.ker S.project := by
  ext v
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    apply mulVec_injective_of_isUnit S.basis.sat.unit_polynomial
    rw [mulVec_zero]
    funext i
    have e := S.pairing v (S.pick i)
    rw [h,S.unit_vector,single_dotProduct,one_mul] at e
    exact e.symm
  intro h
  funext i
  simp [S.pairing,h]

def equiv : C.State ≃ₗ[F[X]] (Fin n → F[X]) :=
  (Submodule.quotEquivOfEq _ _ S.radical).trans (S.project.quotKerEquivOfSurjective S.onto)

theorem equiv_class (x : C.Label) : S.equiv (C.classOf x) = S.vector x := by
  change S.project (Finsupp.single x 1) = _
  rw [project,Finsupp.linearCombination_single,one_smul]

end Selection
end

end JFlat.Disk.Transfer
