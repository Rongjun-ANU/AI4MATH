/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CorrespondenceCycles
import JFlat.Obstruction

/-! A full-rank sample inside a symmetric family makes restriction to
a smaller set of tests exact, without surjectivity on generators. -/
namespace JFlat.Boundary
noncomputable section
open Module Disk
variable {A B : Boundary} {U V : Type} {n : ℕ}

abbrev restrictTo (A : Boundary) (i : U → A.Foam) : Boundary :=
  ⟨U,fun u v => A.closed (i u) (i v)⟩

namespace Restriction
variable (i : U → A.Foam)

def extend : (A.restrictTo i).Free →ₗ[F] A.Free :=
  Finsupp.linearCombination F (A.gen ∘ i)

theorem extend_gen (u : U) : extend i ((A.restrictTo i).gen u) = A.gen (i u) := by
  simp [extend,gen,Finsupp.linearCombination_single]

theorem read (v : (A.restrictTo i).Free) (u : U) :
    A.close (extend i v) (i u) = (A.restrictTo i).close v u := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y h k => simp [h,k]
  | single x a =>
    rw [extend,Finsupp.linearCombination_single,map_smul,Pi.smul_apply,Function.comp_apply,
      A.close_gen,Boundary.close,Finsupp.linearCombination_single,Pi.smul_apply]

def onto := Function.Surjective (A.classOf.comp (extend i))

theorem of_sample {s : Fin n → A.Free} (span : Function.Surjective (A.sample s))
    (h : ∀ j, ∃ u, A.classOf (s j) = A.classOf (A.gen (i u))) : onto i := by
  choose u e using h
  let l := (Pi.basisFun F (Fin n)).constr F (fun j => (A.restrictTo i).gen (u j))
  have eq : A.sample s = (A.classOf.comp (extend i)).comp l := by
    apply (Pi.basisFun F (Fin n)).ext
    intro j
    rw [sample_apply,LinearMap.comp_apply,LinearMap.comp_apply]
    simp only [l,Basis.constr_basis,extend_gen,e]
  intro y
  obtain ⟨v,rfl⟩ := span y
  exact ⟨l v,(LinearMap.congr_fun eq v).symm⟩

structure Full : Prop where
  symm : A.Symmetric
  spans : onto i

theorem inspect_test (A : Boundary) (v : A.State) (u : A.Foam) :
    A.testing (A.gen u) v = A.inspect v u := by
  simp [testing,gen,Finsupp.linearCombination_single]

variable {i}

theorem descends (h : Full i) : (A.restrictTo i).radical ≤ LinearMap.ker (A.classOf.comp (extend i)) := by
  intro v hv
  rw [LinearMap.mem_ker,LinearMap.comp_apply,← map_zero A.classOf,A.class_eq]
  intro y
  obtain ⟨x,hx⟩ := h.spans (A.classOf (A.gen y))
  have ht : ∀ z, A.testing (extend i v) (A.classOf (extend i z)) = 0 := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add u t hu ht => rw [map_add,map_add,map_add,hu,ht,zero_add]
    | single u c =>
      have e : Finsupp.single u c = c • (A.restrictTo i).gen u := by simp [gen]
      rw [e,map_smul,extend_gen,map_smul,map_smul,← swap_test h.symm,
        inspect_test,inspect_class,read,LinearMap.mem_ker.mp hv]
      simp
  rw [← inspect_class,← inspect_test,swap_test h.symm,← hx,LinearMap.comp_apply,ht,map_zero]
  rfl

def send (h : Full i) : (A.restrictTo i).State →ₗ[F] A.State :=
  (A.restrictTo i).radical.liftQ (A.classOf.comp (extend i)) (descends h)

theorem pair (h : Full i) (v : (A.restrictTo i).State) (u : U) :
    A.inspect (send h v) (i u) = (A.restrictTo i).inspect v u := by
  obtain ⟨x,rfl⟩ := (A.restrictTo i).radical.mkQ_surjective v
  exact read i x u

theorem bijective (h : Full i) : Function.Bijective (send h) := by
  constructor
  · intro x y e
    apply (A.restrictTo i).inspect_injective
    funext u
    rw [← pair h,← pair h,e]
  · intro y
    obtain ⟨x,rfl⟩ := h.spans y
    exact ⟨(A.restrictTo i).classOf x,rfl⟩

def equiv (h : Full i) : (A.restrictTo i).State ≃ₗ[F] A.State :=
  LinearEquiv.ofBijective (send h) (bijective h)

theorem entry (h : Full i) (u : U) :
    equiv h ((A.restrictTo i).classOf ((A.restrictTo i).gen u)) = A.classOf (A.gen (i u)) :=
  congrArg A.classOf (extend_gen i u)

def grading (i : U → A.Foam) (g : StateDegree A) : StateDegree (A.restrictTo i) :=
  ⟨g.wt ∘ i,fun x y => g.pair (i x) (i y)⟩

theorem homogeneous (h : Full i) {g : StateDegree A} {d : ℤ} {x : A.State}
    (m : x ∈ g.piece d) : (equiv h).symm x ∈ (grading i g).piece d := by
  apply StateDegree.member
  intro u nn
  have test : A.inspect x (i u) ≠ 0 := by
    rw [← pair h] at nn
    change A.inspect (equiv h ((equiv h).symm x)) _ ≠ 0 at nn
    rwa [LinearEquiv.apply_symm_apply] at nn
  have a := g.read d x (i u)
  rw [g.projection d m,ite_eq_left rfl] at a
  by_contra e
  exact test (a.trans (ite_eq_right e))

end Restriction
end
end JFlat.Boundary
