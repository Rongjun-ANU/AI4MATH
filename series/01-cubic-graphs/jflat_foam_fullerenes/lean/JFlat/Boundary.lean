/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Linear

/-! Universal construction for an arbitrary set of incoming foams.
There is no finiteness assumption on the set, and no spanning assumption
on the chosen finite family. The closed pairing is tested on ALL generators. -/
namespace JFlat
noncomputable section
open Module Submodule

abbrev Vec (n : ℕ) := Fin n → F

structure Boundary where
  Foam : Type
  closed : Foam → Foam → F

namespace Boundary
variable (A : Boundary)

abbrev Free := A.Foam →₀ F
def close : A.Free →ₗ[F] (A.Foam → F) := Finsupp.linearCombination F A.closed
abbrev radical := LinearMap.ker A.close
abbrev State := A.Free ⧸ A.radical
def gen (x : A.Foam) : A.Free := Finsupp.single x 1
def classOf : A.Free →ₗ[F] A.State := A.radical.mkQ

def inspect : A.State →ₗ[F] (A.Foam → F) :=
  (LinearMap.range A.close).subtype.comp A.close.quotKerEquivRange.toLinearMap

theorem inspect_class (x : A.Free) : A.inspect (A.classOf x) = A.close x := rfl

theorem inspect_injective : Function.Injective A.inspect :=
  fun _ _ h => A.close.quotKerEquivRange.injective (Subtype.ext h)

@[simp] theorem close_gen (x : A.Foam) : A.close (A.gen x) = A.closed x := by
  simp [close, gen, Finsupp.linearCombination_single]

theorem class_eq (x y : A.Free) :
    A.classOf x = A.classOf y ↔ ∀ z, A.close x z = A.close y z := by
  rw [← Function.Injective.eq_iff A.inspect_injective, inspect_class, inspect_class, funext_iff]

/-- A finite presentation of the pairing by a reduced bilinear form.
The coordinates of the incoming foams need not exhaust the ambient space. -/
def Pullback {n : ℕ} (G : Mat n n) : Prop :=
  ∃ u : A.Foam → Vec n, ∀ x y, A.closed x y = dotProduct (u y) (G.mulVec (u x))

def Bound (n : ℕ) : Prop :=
  FiniteDimensional F A.State ∧ finrank F A.State ≤ n

theorem pullback_bound {n : ℕ} {G : Mat n n} (h : A.Pullback G) : A.Bound G.rank := by
  obtain ⟨u,h⟩ := h
  let post : Vec n →ₗ[F] (A.Foam → F) :=
    { toFun := fun v y => dotProduct (u y) v
      map_add' := by intro x y; funext i; exact dotProduct_add _ _ _
      map_smul' := by intro c x; funext i; exact dotProduct_smul _ _ _ }
  let t := post.domRestrict (LinearMap.range G.mulVecLin)
  have sub : LinearMap.range A.close ≤ LinearMap.range t := by
    rintro _ ⟨v,rfl⟩
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | single x c =>
      rw [close,Finsupp.linearCombination_single]
      apply Submodule.smul_mem
      exact ⟨⟨G.mulVec (u x),u x,rfl⟩, (funext (h x)).symm⟩
  let : FiniteDimensional F (LinearMap.range A.close) := finiteDimensional_of_le sub
  refine ⟨Module.Finite.equiv A.close.quotKerEquivRange.symm, ?_⟩
  rw [A.close.quotKerEquivRange.finrank_eq]
  exact (finrank_mono sub).trans (LinearMap.finrank_range_le t)

theorem tait_bound {n : ℕ} {G : Mat n n} (h : A.Pullback G) : A.Bound n :=
  ⟨(A.pullback_bound h).1, (A.pullback_bound h).2.trans (Matrix.rank_le_width G)⟩

/-- Closing against a formal sum of test foams extends linearly in the test. -/
def testing (t : A.Free) : A.State →ₗ[F] F :=
  (Finsupp.linearCombination F (fun y : A.Foam =>
    (LinearMap.proj y : (A.Foam → F) →ₗ[F] F)) t).comp A.inspect

theorem testing_single (x y : A.Foam) :
    A.testing (A.gen y) (A.classOf (A.gen x)) = A.closed x y := by
  simp only [testing, gen, Finsupp.linearCombination_single, one_smul, LinearMap.comp_apply,
    inspect_class, close]
  rfl

variable {n : ℕ}
def sample (s : Fin n → A.Free) : Vec n →ₗ[F] A.State :=
  (Pi.basisFun F (Fin n)).constr F (fun i => A.classOf (s i))
def probes (s : Fin n → A.Free) : A.State →ₗ[F] Vec n :=
  LinearMap.pi (fun i => A.testing (s i))

theorem sample_apply (s : Fin n → A.Free) (i : Fin n) :
    A.sample s ((Pi.basisFun F (Fin n)) i) = A.classOf (s i) := by
  simp [sample]

def Gram (s : Fin n → A.Free) (G : Mat n n) : Prop :=
  ∀ i j, A.testing (s i) (A.classOf (s j)) = G i j

theorem gram_eq {s : Fin n → A.Free} {G : Mat n n} (g : A.Gram s G) :
    (A.probes s).comp (A.sample s) = G.mulVecLin := by
  apply (Pi.basisFun F (Fin n)).ext
  intro j
  rw [LinearMap.comp_apply, sample_apply, Pi.basisFun_apply]
  change A.probes s (A.classOf (s j)) = G.mulVec (Pi.single j 1)
  rw [Matrix.mulVec_single_one]
  exact funext fun i => g i j

/-- Full Gram rank and the upper bound force the chosen words to be a
basis AND the selected tests to separate all ordinary classes. -/
theorem saturation {s : Fin n → A.Free} {G : Mat n n}
    (cap : A.Bound n) (g : A.Gram s G) (full : G.rank = n) :
    Function.Bijective (A.sample s) ∧ Function.Bijective (A.probes s) ∧
      finrank F A.State = n := by
  let := cap.1
  have onto : Function.Surjective G.mulVecLin :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by rw [full,Fintype.card_fin])
  have inj : Function.Injective G.mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr onto
  rw [← A.gram_eq g] at inj onto
  have mono : Function.Injective (A.sample s) := fun x y h =>
    inj (congrArg (A.probes s) h)
  have epi : Function.Surjective (A.probes s) := by
    intro y
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨A.sample s x,rfl⟩
  have le := LinearMap.finrank_le_finrank_of_injective mono
  have num : finrank F (Vec n) = n := by rw [finrank_pi, Fintype.card_fin]
  have e := le_antisymm le (cap.2.trans num.ge)
  exact ⟨⟨mono,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp mono⟩,
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.symm).mpr epi,epi⟩,
    e.symm.trans num⟩

end Boundary

/-- Reflection of the collar transfers a saddle to the other side of the
closed pairing. Only this identity is required to descend to the quotient. -/
structure Saddle (A B : Boundary) where
  glue : A.Foam → B.Foam
  reflect : B.Foam → A.Foam
  slide : ∀ x y, B.closed (glue x) y = A.closed x (reflect y)

namespace Saddle
variable {A B : Boundary} (D : Saddle A B)
def onFree : A.Free →ₗ[F] B.Free := Finsupp.linearCombination F (B.gen ∘ D.glue)

theorem slide_free (x : A.Free) (y : B.Foam) :
    B.close (D.onFree x) y = A.close x (D.reflect y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y h k => simp [map_add,h,k]
  | single a c =>
    rw [onFree, Finsupp.linearCombination_single, map_smul, Function.comp_apply,
      B.close_gen, Boundary.close, Finsupp.linearCombination_single]
    exact congrArg (c • ·) (D.slide a y)

theorem respects : A.radical ≤ LinearMap.ker (B.classOf.comp D.onFree) := by
  intro x hx
  rw [LinearMap.mem_ker, LinearMap.comp_apply, ← map_zero B.classOf, B.class_eq]
  intro y
  rw [D.slide_free, LinearMap.mem_ker.mp hx, map_zero]
  rfl

def induced : A.State →ₗ[F] B.State :=
  A.radical.liftQ (B.classOf.comp D.onFree) D.respects

theorem induced_class (x : A.Free) :
    D.induced (A.classOf x) = B.classOf (D.onFree x) := rfl

variable {a b : ℕ}
def Images (s : Fin a → A.Free) (t : Fin b → B.Free) (P : Mat b a) : Prop :=
  ∀ i j, B.testing (t i) (B.classOf (D.onFree (s j))) = P i j

theorem image_eq {s : Fin a → A.Free} {t : Fin b → B.Free} {P : Mat b a}
    (h : D.Images s t P) :
    (B.probes t).comp (D.induced.comp (A.sample s)) = P.mulVecLin := by
  apply (Pi.basisFun F (Fin a)).ext
  intro j
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Boundary.sample_apply,
    D.induced_class, Pi.basisFun_apply]
  change B.probes t _ = P.mulVec (Pi.single j 1)
  rw [Matrix.mulVec_single_one]
  exact funext fun i => h i j

/-- The solved matrix is the descended cobordism, even for an arbitrary
source. Only target saturation is used in this step. -/
theorem recover {s : Fin a → A.Free} {t : Fin b → B.Free}
    {G : Mat b b} {P M : Mat b a}
    (cap : B.Bound b) (g : B.Gram t G) (full : G.rank = b)
    (h : D.Images s t P) (solve : G*M = P) :
    D.induced.comp (A.sample s) = (B.sample t).comp M.mulVecLin := by
  have sep := (B.saturation cap g full).2.1.1
  have e := D.image_eq h
  rw [← solve, Matrix.mulVecLin_mul, ← B.gram_eq g, LinearMap.comp_assoc] at e
  exact LinearMap.ext fun x => sep (LinearMap.congr_fun e x)
end Saddle
end
end JFlat
