/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PortBasis

/-! Homogeneous closed evaluations for the whole family. The indices may
include sums of foams. Every single foam must be represented. -/
namespace JFlat.Disk.Transfer

noncomputable section
open Matrix Polynomial
open scoped Classical
variable {X K : Type} [Field K] [Fintype X]

structure ClosedFamily (p : X → Ports) (r : Roots K) (j : Fin 4) (A : Boundary) where
  Label : Type
  rep : Label → A.Free
  single : A.Foam → Label
  represents : ∀ x, rep (single x) = A.gen x
  degree : Label → ℤ
  value : Label → Slot p j → K
  closed : Label → Label → F[X]
  grades : ∀ y x, Homogeneous (closed y x).coeff (degree x + degree y)
  unit : ∀ y x, value y ⬝ᵥ value x = includeBit r ((closed y x).eval 1)
  ordinary : ∀ y x, A.testing (rep y) (A.classOf (rep x)) = (closed y x).eval 0

variable {p : X → Ports} {r : Roots K} {j : Fin 4} {A : Boundary}
  {m n : ℕ} (C : ClosedFamily p r j A)

namespace ClosedFamily

def table (ys : Fin m → C.Label) (xs : Fin n → C.Label) :
    Matrix (Fin m) (Fin n) F[X] := fun i k => C.closed (ys i) (xs k)

def unitTable (ys : Fin m → C.Label) (xs : Fin n → C.Label) :=
  (C.table ys xs).map (eval 1)

def columns (xs : Fin n → C.Label) : Matrix (Slot p j) (Fin n) K :=
  fun i k => C.value (xs k) i

theorem dot (ys : Fin m → C.Label) (xs : Fin n → C.Label) :
    (C.columns ys)ᵀ * C.columns xs = (C.unitTable ys xs).map (includeBit r) :=
  Matrix.ext fun i k => C.unit (ys i) (xs k)

theorem read_table (ys : Fin m → C.Label) (xs : Fin n → C.Label)
    {a : Fin n → ℤ} {s : ℤ} (d : ∀ k, C.degree (xs k) = a k + s) :
    Graded a (-(C.degree ∘ ys)) s (C.unitTable ys xs) ∧
      polynomial a (-(C.degree ∘ ys)) s (C.unitTable ys xs) = C.table ys xs := by
  apply reconstruct
  intro i k
  simp only [Pi.neg_apply,Function.comp_apply,sub_neg_eq_add,← d]
  exact C.grades _ _

theorem read_zero (ys : Fin m → C.Label) (xs : Fin n → C.Label)
    {a : Fin n → ℤ} {s : ℤ} (d : ∀ k, C.degree (xs k) = a k + s) :
    specialize a (-(C.degree ∘ ys)) s (C.unitTable ys xs) =
      (C.table ys xs).map (eval 0) := by
  obtain ⟨g,t⟩ := C.read_table ys xs d
  rw [← g.at_zero,t]

end ClosedFamily

structure Selection (C : ClosedFamily p r j A) (n : ℕ) where
  pick : Fin n → C.Label
  count : Fintype.card (Slot p j) = n
  full : ((C.table pick pick).map (eval 0)).rank = n

end

end JFlat.Disk.Transfer

/-! Compute coordinates for arbitrary homogeneous representatives. Testing
against the selected family suffices to recover every closed pairing. -/
namespace JFlat.Disk.Transfer

noncomputable section
open Matrix Polynomial
open scoped Classical
variable {X K : Type} [Field K] [Fintype X]
    {p : X → Ports} {r : Roots K} {j : Fin 4} {A : Boundary}
    {m n l : ℕ} {C : ClosedFamily p r j A}
namespace Selection
variable (S : Selection C n)

def basis : BasisData p r j n where
  degree := C.degree ∘ S.pick
  column := C.columns S.pick
  gram := C.unitTable S.pick S.pick
  count := S.count
  pair := C.dot _ _
  sat := by
    have d : ∀ k, C.degree (S.pick k) = (C.degree ∘ S.pick) k + 0 := by simp
    exact ⟨(C.read_table _ _ d).1,by rw [C.read_zero _ _ d]; exact S.full⟩

def coeffs (xs : Fin m → C.Label) := solve S.basis.gram (C.unitTable S.pick xs)

theorem grades (xs : Fin m → C.Label) :
    Graded (C.degree ∘ xs) S.basis.degree 0 (S.coeffs xs) :=
  S.basis.sat.graded_solution (C.read_table S.pick xs (by simp)).1

theorem recover (xs : Fin m → C.Label) :
    S.basis.column * (S.coeffs xs).map (includeBit r) = C.columns xs := by
  have eq : S.basis.gram * S.coeffs xs = C.unitTable S.pick xs :=
    S.basis.sat.solve_eq _
  have h := congrArg (fun M : Mat n m => M.map (includeBit r)) eq
  simp only [Matrix.map_mul,← S.basis.pair,← C.dot,Matrix.mul_assoc] at h
  apply Matrix.ext
  intro i k
  have t : S.basis.columnᵀ.mulVecLin ((S.basis.column * (S.coeffs xs).map (includeBit r))ᵀ k)
      = S.basis.columnᵀ.mulVecLin ((C.columns xs)ᵀ k) :=
    funext fun z => congrFun (congrFun h z) k
  exact congrFun (S.basis.bijective.2.1 t) i

theorem factor_one (ys : Fin l → C.Label) (xs : Fin m → C.Label) :
    (S.coeffs ys)ᵀ * (S.basis.gram * S.coeffs xs) = C.unitTable ys xs := by
  have e : ((S.coeffs ys)ᵀ * (S.basis.gram * S.coeffs xs)).map (includeBit r)
      = (C.unitTable ys xs).map (includeBit r) := by
    rw [Matrix.map_mul,Matrix.map_mul,← S.basis.pair,Matrix.mul_assoc,Matrix.transpose_map,
      ← Matrix.mul_assoc,← transpose_mul,S.recover,S.recover,C.dot]
  exact Matrix.ext fun i k => (includeBit r).injective (congrFun (congrFun e i) k)

end Selection

theorem Graded.dual {a : Fin n → ℤ} {b : Fin m → ℤ} {M : Mat m n}
    (g : Graded a b 0 M) : Graded (-b) (-a) 0 Mᵀ := by
  intro i k h
  obtain ⟨x,hx⟩ := g k i h
  exact ⟨x,by simp only [Pi.neg_apply]; omega⟩

end

end JFlat.Disk.Transfer

/-! Factor all closed tables, including tests outside the chosen set.
This yields the Tait upper bound and the ordinary basis simultaneously. -/
namespace JFlat.Disk.Transfer

noncomputable section
open Matrix Polynomial
open scoped Classical
variable {X K : Type} [Field K] [Fintype X] {p : X → Ports} {r : Roots K}
    {j : Fin 4} {A : Boundary} {m n l : ℕ} {C : ClosedFamily p r j A}

theorem dual_polynomial {a : Fin n → ℤ} {b : Fin m → ℤ} (M : Mat m n) :
    polynomial (-b) (-a) 0 Mᵀ = (polynomial a b 0 M)ᵀ := by
  apply Matrix.ext
  intro i k
  simp only [polynomial,transpose_apply,exponent,Pi.neg_apply,add_zero,neg_sub_neg]

namespace Selection
variable (S : Selection C n)

def integralGram := polynomial S.basis.degree (-S.basis.degree) 0 S.basis.gram
def coordinates (xs : Fin m → C.Label) :=
  polynomial (C.degree ∘ xs) S.basis.degree 0 (S.coeffs xs)

theorem factor (ys : Fin l → C.Label) (xs : Fin m → C.Label) :
    (S.coordinates ys)ᵀ * (S.integralGram * S.coordinates xs) = C.table ys xs := by
  have u := S.grades xs
  have v := S.basis.sat.grades
  have w := (S.grades ys).dual
  have h := (C.read_table ys xs (a:=C.degree ∘ xs) (s:=0) (by simp)).2
  unfold coordinates integralGram
  rw [← dual_polynomial,polynomial_mul u v,polynomial_mul (u.comp v) w,
    S.factor_one,add_zero,add_zero,h]

def sample (i : Fin n) := C.rep (S.pick i)

def ordinaryGram := specialize S.basis.degree (-S.basis.degree) 0 S.basis.gram

theorem ordinaryGram_eq :
    S.integralGram.map (eval 0) = S.ordinaryGram := S.basis.sat.grades.at_zero

theorem gram : A.Gram S.sample S.ordinaryGram := by
  have h : S.ordinaryGram = (C.table S.pick S.pick).map (eval 0) :=
    C.read_zero _ _ (a:=C.degree ∘ S.pick) (s:=0) (by simp)
  rw [h]
  exact fun i k => C.ordinary _ _

theorem pullback : A.Pullback S.ordinaryGram := by
  let xs := fun x : A.Foam => fun _ : Fin 1 => C.single x
  let z := fun x => (S.coordinates (xs x)).map (eval 0)
  refine ⟨fun x => (z x)ᵀ 0,?_⟩
  intro x y
  have e := congrArg (fun M : Matrix (Fin 1) (Fin 1) F[X] => M.map (evalRingHom 0))
    (S.factor (xs y) (xs x))
  simp only [Matrix.map_mul,Matrix.transpose_map] at e
  simp only [coe_evalRingHom,S.ordinaryGram_eq] at e
  have h := C.ordinary (C.single y) (C.single x)
  rw [C.represents,C.represents,A.testing_single] at h
  rw [h]
  exact (congrFun (congrFun e 0) 0).symm

theorem complete : Function.Bijective (A.sample S.sample) ∧
    Function.Bijective (A.probes S.sample) ∧ Module.finrank F A.State = n :=
  A.saturation (A.tait_bound S.pullback) S.gram S.basis.sat.full

end Selection
end

end JFlat.Disk.Transfer
