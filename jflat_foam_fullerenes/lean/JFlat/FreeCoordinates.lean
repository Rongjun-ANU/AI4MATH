/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.IntegralTests
import JFlat.TripleDots

/-! Write the free one-variable module in any basis. The input only
specifies the image of individual generators and their pairings.
Spanning implies both spanning after reduction and a representative
against every polynomial test for every vector of the free module. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary
noncomputable section
open Integral Matrix Polynomial Submodule TripleDots

variable {K L : Type} [Field K] [Field L] {r : Roots L} {A : Boundary} {m n : ℕ}
  {Y : Form r A m}

structure FreeData (Y : Form r A m) (n : ℕ) where
  H : Sq (Fin n)
  vec : A.Foam → Fin n → S
  deg : A.Foam → ℤ
  spans : span S (Set.range vec) = ⊤
  read : ∀ a b k, Y.Q k (A.gen a) (A.gen b) = (Integral.pairing H (vec a) (vec b)).coeff k
  weight : ∀ a b k, Y.Q k (A.gen a) (A.gen b) ≠ 0 → deg a + deg b = 6 * (k : ℤ)

namespace FreeData
variable (B : FreeData Y n)

theorem specializes (e : S →+* K) :
    span K (Set.range fun a => e ∘ B.vec a) = ⊤ := by
  let W := span K (Set.range fun a => e ∘ B.vec a)
  have step (v : Fin n → S) : e ∘ v ∈ W := by
    have mem : v ∈ span S (Set.range B.vec) := by rw [B.spans]; exact mem_top
    induction mem using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨b,rfl⟩ := ha
      exact subset_span ⟨b,rfl⟩
    | zero =>
      have h : e ∘ (0 : Fin n → S) = 0 := by funext i; simp
      rw [h]
      exact W.zero_mem
    | add u v _ _ hu hv =>
      have q : e ∘ (u + v) = e ∘ u + e ∘ v := by funext i; simp
      rw [q]
      exact W.add_mem hu hv
    | smul a v _ hv =>
      have q : e ∘ (a • v) = e a • (e ∘ v) := by funext i; simp
      rw [q]
      exact W.smul_mem _ hv
  apply top_unique
  rw [← (Pi.basisFun K (Fin n)).span_eq]
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  have one : e ∘ Pi.single i (1 : S) = Pi.single i (1 : K) := by
    funext j
    by_cases h : j = i <;> simp [h]
  rw [Pi.basisFun_apply,← one]
  exact step _

def tests (f : F →+* K) : Tests K A.Foam B.H where
  bit := f
  vec := B.vec
  deg := B.deg
  full := B.specializes (f.comp atZero)
  homogeneous a b k := by rw [← B.read]; exact B.weight a b k

theorem pullback : A.Pullback (B.H.map atZero) := by
  refine ⟨fun a => atZero ∘ B.vec a,?_⟩
  intro a b
  have e := (B.tests (RingHom.id F)).read (B.vec a) b
  rw [← A.testing_single,← Y.zero,B.read]
  exact e.symm

include B in
theorem reduced : Reduced A n := ⟨_,B.pullback⟩

def total (a : List A.Foam) := (a.map B.vec).sum

theorem evaluation (xs ys : List A.Foam) (k : ℕ) :
    Y.Q k (Form.sum A xs) (Form.sum A ys) =
      (Integral.pairing B.H (B.total xs) (B.total ys)).coeff k := by
  have single (x : A.Foam) : Y.Q k (A.gen x) (Form.sum A ys) =
      (Integral.pairing B.H (B.vec x) (B.total ys)).coeff k := by
    induction ys with
    | nil => simp [Form.sum,Integral.pairing,total]
    | cons y l ih =>
      simp only [Form.sum,total,List.map_cons,List.sum_cons,Integral.pairing] at ih ⊢
      rw [map_add,add_dotProduct,coeff_add,ih,B.read]
      rfl
  induction xs with
  | nil => simp [Form.sum,Integral.pairing,total]
  | cons x l ih =>
    have u : Form.sum A (x::l) = A.gen x + Form.sum A l := by simp [Form.sum]
    have v : B.total (x::l) = B.vec x + B.total l := by simp [total]
    rw [u,v,map_add,LinearMap.add_apply,single,ih]
    rw [Integral.pairing,Integral.pairing,Integral.pairing,mulVec_add,dotProduct_add,coeff_add]

theorem graded (f : F →+* K) (xs : List A.Foam) (d : ℤ)
    (h : ∀ a ∈ xs, B.deg a = d) : (B.tests f).Graded (B.total xs) d := by
  intro b k hk
  change (Integral.pairing B.H (B.total xs) (B.vec b)).coeff k ≠ 0 at hk
  change d + B.deg b = _
  induction xs with
  | nil => simp [Integral.pairing,total] at hk
  | cons a xs ih =>
    rw [List.forall_mem_cons] at h
    have v : B.total (a::xs) = B.vec a + B.total xs := by simp [total]
    rw [v,Integral.pairing,mulVec_add,dotProduct_add,coeff_add] at hk
    by_cases z : (Integral.pairing B.H (B.vec a) (B.vec b)).coeff k = 0
    · apply ih h.2
      intro e
      exact hk (congrArg₂ (· + ·) z e |>.trans (zero_add _))
    · rw [← h.1]
      exact B.weight a b k (by rwa [B.read])

/-- The image of the polynomial free span, characterized by its
coefficients against each generator test. -/
def Represents (v : Fin n → S) : Prop :=
  ∃ p : Poly A, ∀ b k, coordinate Y b k p = (Integral.pairing B.H v (B.vec b)).coeff k

theorem zero : B.Represents 0 := by
  exact ⟨0,by intros; simp [Integral.pairing]⟩

theorem plus {v w : Fin n → S} (hv : B.Represents v) (hw : B.Represents w) :
    B.Represents (v+w) := by
  obtain ⟨p,hp⟩ := hv
  obtain ⟨q,hq⟩ := hw
  refine ⟨p+q,?_⟩
  intro b k
  rw [map_add,hp,hq,Integral.pairing,Integral.pairing,Integral.pairing,mulVec_add,
    dotProduct_add,coeff_add]

theorem shift {v : Fin n → S} (hv : B.Represents v) : B.Represents ((X:S) • v) := by
  obtain ⟨p,hp⟩ := hv
  refine ⟨timesE A p,?_⟩
  intro b k
  rw [timesE_coord,Integral.pairing,mulVec_smul,dotProduct_smul,smul_eq_mul]
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul,ite_eq_left (by omega),Nat.succ_sub_one,hp]
    rfl

theorem times {v : Fin n → S} (hv : B.Represents v) (s : S) :
    B.Represents (s • v) := by
  induction s using Polynomial.induction_on with
  | C a =>
    rcases Integral.binary a with rfl|rfl
    · simpa using B.zero
    · simpa using hv
  | add a b ha hb => rw [add_smul]; exact B.plus ha hb
  | monomial k a ih =>
    rw [pow_succ,mul_comm (X^k),← mul_assoc,mul_comm (C a) X,mul_assoc,mul_smul]
    exact B.shift ih

theorem represent (v : Fin n → S) : B.Represents v := by
  have mem : v ∈ span S (Set.range B.vec) := by rw [B.spans]; exact mem_top
  induction mem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨includeFree A (A.gen a),fun b k => (include_coord _ _ _ _).trans (B.read a b k)⟩
  | zero => exact B.zero
  | add _ _ _ _ x y => exact B.plus x y
  | smul s _ _ x => exact B.times x s

theorem inE (xs : List A.Foam) {v : Fin n → S} (e : B.total xs = (X:S) • v) :
    InELattice Y (Form.sum A xs) := by
  obtain ⟨q,hq⟩ := B.represent v
  refine ⟨q,?_⟩
  funext b k
  have gen : Form.sum A [b] = A.gen b := by simp [Form.sum]
  have val : B.total [b] = B.vec b := by simp [total]
  unfold polyClass
  rw [include_coord,← gen,B.evaluation,val,e,timesE_coord]
  rw [Integral.pairing,mulVec_smul,dotProduct_smul,smul_eq_mul]
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul,ite_eq_left (by omega),Nat.succ_sub_one,hq]
    rfl

end FreeData
end
end JFlat.Disk.Spherical.Fixed.Ordinary
