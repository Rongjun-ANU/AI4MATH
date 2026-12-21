/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Boundary

namespace JFlat.Boundary
noncomputable section
open Module

variable {A : Boundary} {n : ℕ}

/-- Symmetry under interchanging the two reflected halves. -/
def Symmetric (A : Boundary) : Prop := ∀ a b, A.closed a b = A.closed b a

theorem swap_test (h : A.Symmetric) (u : A.Free) (y : A.Foam) :
    A.testing (A.gen y) (A.classOf u) = A.testing u (A.classOf (A.gen y)) := by
  induction u using Finsupp.induction_linear with
  | zero => simp [testing]
  | add u v hu hv =>
    rw [map_add,map_add,hu,hv]
    simp [testing]
  | single a k =>
    have e : Finsupp.single a k = k • A.gen a := by simp [gen]
    rw [e, map_smul, map_smul, testing_single,h]
    have step : A.testing (k • A.gen a) = k • A.testing (A.gen a) := by
      ext x
      simp [testing]
    rw [step,LinearMap.smul_apply,testing_single]

theorem selected_test (h : A.Symmetric) (s : Fin n → A.Free) (y : A.Foam)
    (v : Vec n) : A.testing (A.gen y) (A.sample s v) =
    dotProduct v (A.probes s (A.classOf (A.gen y))) := by
  let t := A.probes s (A.classOf (A.gen y))
  let k : Vec n →ₗ[F] F := {
    toFun := fun x => dotProduct x t
    map_add' := fun x y => add_dotProduct x y t
    map_smul' := fun a x => smul_dotProduct a x t }
  have eq : (A.testing (A.gen y)).comp (A.sample s) = k := by
    apply (Pi.basisFun F (Fin n)).ext
    intro i
    rw [LinearMap.comp_apply, sample_apply, swap_test h, Pi.basisFun_apply]
    change _ = dotProduct (Pi.single i 1) t
    rw [single_dotProduct, one_mul]
    rfl
  exact LinearMap.congr_fun eq v

/-- This hypothesis mentions only generators and allows every possible
dependence among them. It follows from a spanning family before reduction. -/
def Covers (A : Boundary) (s : Fin n → A.Free) : Prop :=
  ∀ y, ∃ u, A.classOf (A.gen y) = A.sample s u

theorem gram_pullback (symm : A.Symmetric) {s : Fin n → A.Free} {G : Mat n n}
    (covers : A.Covers s) (gram : A.Gram s G) : A.Pullback G := by
  choose u hu using covers
  refine ⟨u,?_⟩
  intro x y
  rw [symm x y, ← A.testing_single y x, hu y, selected_test symm, hu x]
  rw [show A.probes s (A.sample s (u x)) = G.mulVec (u x) from
    LinearMap.congr_fun (A.gram_eq gram) (u x)]

end
end JFlat.Boundary
