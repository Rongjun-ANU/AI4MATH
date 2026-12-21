/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.W4Ordinary

/-! One-variable universal construction. Its state space is identified
with the span of the functions obtained by testing a generator against
every generator. A basis of that space supplies both the integral
pairing matrix and the spanning assertion needed by the index proof. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw
noncomputable section
open Integral Submodule Module W4Index
variable {w : Web} {D : View w} {C : Family D} {K : Type} [Field K] {r : Roots K}
  (L : C.ClosedLaw r) {n : ℕ}

def function (a b : C.Generator) : S := ⟨L.poly a b⟩

def lattice : Submodule S (C.Generator → S) := span S (Set.range L.function)

def generator (a : C.Generator) : L.lattice := ⟨L.function a,subset_span ⟨a,rfl⟩⟩

def tests := Finsupp.linearCombination S L.function

theorem range : LinearMap.range L.tests = L.lattice := by
  rw [tests,Finsupp.range_linearCombination,lattice]

def universal : ((C.Generator →₀ S) ⧸ LinearMap.ker L.tests) ≃ₗ[S] L.lattice :=
  L.tests.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ L.range)

theorem symmetric (a b : C.Generator) : L.function a b = L.function b a := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  have h := (L.form rfl).symmetric k (L.boundary.gen a) (L.boundary.gen b)
  exact (coeff_gen (L.cuts rfl) a b k).symm.trans (h.trans (coeff_gen (L.cuts rfl) b a k))

theorem extend (u : L.lattice) :
    ∃ f : (C.Generator → S) →ₗ[S] S, ∀ a, f (L.function a) = u.val a := by
  obtain ⟨v,h⟩ := u
  change v ∈ span S (Set.range L.function) at h
  change ∃ f : (C.Generator → S) →ₗ[S] S, ∀ a, f (L.function a) = v a
  induction h using Submodule.span_induction with
  | mem v h =>
    obtain ⟨a,rfl⟩ := h
    exact ⟨LinearMap.proj a,fun b => L.symmetric b a⟩
  | zero => exact ⟨0,fun _ => rfl⟩
  | add v w _ _ hv hw =>
    obtain ⟨f,hf⟩ := hv
    obtain ⟨g,hg⟩ := hw
    exact ⟨f+g,fun a => by rw [LinearMap.add_apply,hf,hg,Pi.add_apply]⟩
  | smul t v _ hv =>
    obtain ⟨f,hf⟩ := hv
    exact ⟨t • f,fun a => by rw [LinearMap.smul_apply,hf,Pi.smul_apply]⟩

theorem generate : span S (Set.range L.generator) = ⊤ := by
  apply Submodule.map_injective_of_injective L.lattice.subtype_injective
  rw [map_subtype_top,map_span,← Set.range_comp]
  rfl

variable (b : Basis (Fin n) S L.lattice)

def gramMatrix : Sq (Fin n) := Matrix.of fun i j => (L.extend (b i)).choose (b j).val

theorem expansion (x y : C.Generator) :
    L.function x y = Integral.pairing (L.gramMatrix b)
      (b.equivFun (L.generator x)) (b.equivFun (L.generator y)) := by
  have formula (f : L.lattice →ₗ[S] S) (z : L.lattice) :
      f z = ∑ i, b.equivFun z i * f (b i) := by
    conv_lhs => rw [← b.sum_repr z]
    simp only [map_sum,map_smul,smul_eq_mul,Basis.equivFun_apply]
  let proj : L.lattice →ₗ[S] S := (LinearMap.proj x).comp L.lattice.subtype
  rw [L.symmetric]
  change proj (L.generator y) = _
  rw [formula proj,Integral.pairing,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (_ * ·)
  let f := (L.extend (b i)).choose.comp L.lattice.subtype
  have e : proj (b i) = f (L.generator x) := ((L.extend (b i)).choose_spec x).symm
  rw [e,formula f,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

def coordinates : Coordinates L n where
  H := L.gramMatrix b
  vec a := b.equivFun (L.generator a)
  spans := by
    have h := congrArg (Submodule.map b.equivFun.toLinearMap) L.generate
    rw [map_span,← Set.range_comp,Submodule.map_top,LinearEquiv.range] at h
    exact h
  pairing a b' k := congrArg (fun p : S => p.coeff k) (L.expansion b a b')

/-- The KR freeness input concerns the universal quotient itself. -/
def Rank (n : ℕ) := Nonempty (Basis (Fin n) S ((C.Generator →₀ S) ⧸ LinearMap.ker L.tests))

def fromRank (h : L.Rank n) : Coordinates L n :=
  L.coordinates ((Classical.choice h).map L.universal)

theorem bound (h : L.Rank n) : Reduced L.boundary n :=
  ((L.fromRank h).free rfl).reduced

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw
