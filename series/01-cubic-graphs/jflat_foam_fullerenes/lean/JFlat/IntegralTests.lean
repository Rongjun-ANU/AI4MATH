/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.IntegralLines
import JFlat.Tester

/-! Test the grading using all homogeneous generators. The integral
basis itself need not be homogeneous. When the enlarged form is
unimodular, the specialized testers distinguish every coordinate. -/
namespace JFlat.Integral
noncomputable section
open Matrix Polynomial Module Submodule

variable {ι K β : Type} [Fintype ι] [DecidableEq ι] [Field K]
  {T H U : Sq ι} {p q : ι}

def pairing (H : Sq ι) (x y : ι → S) : S := dotProduct y (H.mulVec x)

/-- The generators are allowed arbitrary cardinality. Their reductions
span the fiber over the testing field. -/
structure Tests (K β : Type) [Field K] (H : Sq ι) where
  bit : F →+* K
  vec : β → ι → S
  deg : β → ℤ
  full : span K (Set.range (fun b => bit ∘ atZero ∘ vec b)) = ⊤
  homogeneous : ∀ a b k, (pairing H (vec a) (vec b)).coeff k ≠ 0 →
    deg a + deg b = 6 * (k : ℤ)

namespace Tests
variable (D : Tests K β H)

def residue := D.bit.comp atZero
def reduce (v : ι → S) : ι → K := D.residue ∘ v

def observe : (ι → K) →ₗ[K] (β → K) :=
  (Matrix.of fun b => D.reduce (D.vec b)).mulVecLin.comp (H.map D.residue).mulVecLin

def Graded (v : ι → S) (d : ℤ) :=
  ∀ b k, (pairing H v (D.vec b)).coeff k ≠ 0 → d + D.deg b = 6 * (k : ℤ)

omit [DecidableEq ι] in
theorem read (v : ι → S) (b : β) :
    D.observe (D.reduce v) b = D.bit ((pairing H v (D.vec b)).coeff 0) := by
  have pull : D.residue ∘ H.mulVec v = (H.map D.residue).mulVec (D.reduce v) :=
    funext (D.residue.map_mulVec H v)
  rw [coeff_zero_eq_eval_zero]
  change dotProduct (D.reduce (D.vec b)) ((H.map D.residue).mulVec (D.reduce v)) =
    D.residue (dotProduct (D.vec b) (H.mulVec v))
  rw [RingHom.map_dotProduct,pull]
  rfl

theorem detect (h : H.det = 1) : Function.Injective D.observe := by
  have det : (H.map D.residue).det = D.residue H.det := (D.residue.map_det H).symm
  have inj : Function.Injective (H.map D.residue).mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
      (by rw [det,h,map_one]; exact isUnit_one))
  intro v w e
  apply inj
  let x := (H.map D.residue).mulVec v
  let y := (H.map D.residue).mulVec w
  have step (u : ι → K) : dotProduct u x = dotProduct u y := by
    have all : u ∈ span K (Set.range (fun b => D.bit ∘ atZero ∘ D.vec b)) :=
      D.full.symm ▸ Submodule.mem_top
    induction all using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨b,rfl⟩ := ha
      exact congrFun e b
    | zero => simp
    | add a b _ _ ha hb => rw [add_dotProduct,add_dotProduct,ha,hb]
    | smul a v _ hv => rw [smul_dotProduct,smul_dotProduct,hv]
  funext i
  have t := step (Pi.single i 1)
  rw [single_dotProduct,single_dotProduct,one_mul,one_mul] at t
  exact t

omit [DecidableEq ι] in
theorem support {v : ι → S} {d : ℤ} (g : D.Graded v d) (b : β) (ne : d + D.deg b ≠ 0) :
    D.observe (D.reduce v) b = 0 := by
  rw [D.read]
  have z : (pairing H v (D.vec b)).coeff 0 = 0 := by
    by_contra bad
    exact ne (by simpa using g b 0 bad)
  rw [z,map_zero]

theorem separate (h : H.det = 1) {a b : ℤ} (diff : a ≠ b)
    (hp : D.Graded (T.col p) a) (hq : D.Graded (T.col q) b)
    (e : (T.map atZero).col p + (T.map atZero).col q = 0) :
    (T.map atZero).col p = 0 := by
  have sum : D.reduce (T.col p) + D.reduce (T.col q) = 0 := by
    funext i
    change D.bit (atZero (T i p)) + D.bit (atZero (T i q)) = 0
    rw [← map_add,show atZero (T i p) + atZero (T i q) = 0 from congrFun e i,map_zero]
  have z : D.reduce (T.col p) = 0 := by
    apply D.detect h
    rw [map_zero]
    funext i
    by_cases ha : a + D.deg i = 0
    · have k := congrArg D.observe sum
      rw [map_add,map_zero] at k
      have hi := congrFun k i
      rw [Pi.add_apply,D.support hq i (by omega),add_zero] at hi
      exact hi
    · exact D.support hp i ha
  funext i
  apply D.bit.injective
  rw [Pi.zero_apply,map_zero]
  exact congrFun z i

omit [DecidableEq ι] in
theorem quotient_weight {v u : ι → S} {d : ℤ} (h : D.Graded v d)
    (e : v = (X : S) • u) : D.Graded u (d-6) := by
  intro b k nz
  have t : (pairing H v (D.vec b)).coeff (k+1) ≠ 0 := by
    rw [e,pairing,mulVec_smul,dotProduct_smul,smul_eq_mul,coeff_X_mul]
    exact nz
  have := h b (k+1) t
  omega

/-- Restrict a test function to the degree-one testers. -/
def project : (β → K) →ₗ[K] (β → K) where
  toFun f b := if D.deg b = 1 then f b else 0
  map_add' := by intro f g; funext b; simp only [Pi.add_apply]; split <;> simp
  map_smul' := by intro a f; funext b; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

omit [DecidableEq ι] in
theorem kept {v : ι → S} (h : D.Graded v (-1)) :
    D.project (D.observe (D.reduce v)) = D.observe (D.reduce v) := by
  funext b
  change (if D.deg b = 1 then _ else _) = _
  split
  · rfl
  · exact (D.support h b (by omega)).symm

omit [DecidableEq ι] in
theorem removed {a : β} (h : D.deg a ≠ -1) :
    D.project (D.observe (D.reduce (D.vec a))) = 0 := by
  funext b
  change (if D.deg b = 1 then _ else _) = 0
  split
  · exact D.support (D.homogeneous a) b (by omega)
  · rfl

omit [DecidableEq ι] in
/-- A divided lift need not have been supplied as a single generator.
Grading and spanning place its entire test function in the same image
as the original degree -1 generators. -/
theorem member (Y : Submodule K (β → K))
    (gen : ∀ a, D.deg a = -1 → D.observe (D.reduce (D.vec a)) ∈ Y)
    {v : ι → S} (hv : D.Graded v (-1)) : D.observe (D.reduce v) ∈ Y := by
  rw [← D.kept hv]
  have step (x : ι → K) : D.project (D.observe x) ∈ Y := by
    have all : x ∈ span K (Set.range (fun b => D.bit ∘ atZero ∘ D.vec b)) :=
      D.full.symm ▸ Submodule.mem_top
    induction all using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b,rfl⟩ := hy
      change D.project (D.observe (D.reduce (D.vec b))) ∈ Y
      by_cases e : D.deg b = -1
      · have g : D.Graded (D.vec b) (-1) := e ▸ (show D.Graded (D.vec b) (D.deg b) from D.homogeneous b)
        rw [D.kept g]
        exact gen b e
      · rw [D.removed e]
        exact Y.zero_mem
    | zero => simp
    | add a b _ _ ha hb => rw [map_add,map_add]; exact Y.add_mem ha hb
    | smul a v _ hv => rw [map_smul,map_smul]; exact Y.smul_mem a hv
  exact step _

theorem count (unit : U.det = 1) (h : H.det = 1) (Y : Submodule K (β → K))
    [FiniteDimensional K Y] (gen : ∀ a, D.deg a = -1 → D.observe (D.reduce (D.vec a)) ∈ Y)
    (l : List ι) (nd : l.Nodup) (neg : ∀ i ∈ l, D.Graded (U.col i) (-1)) :
    l.length ≤ finrank K Y := by
  have det : (U.map D.residue).det = D.residue U.det := (D.residue.map_det U).symm
  have li := Matrix.linearIndependent_cols_of_isUnit
    ((isUnit_iff_isUnit_det (U.map D.residue)).mpr (by rw [det,unit,map_one]; exact isUnit_one))
  have test := (li.comp l.get (fun _ _ e => nd.get_inj_iff.mp e)).map' D.observe
    (LinearMap.ker_eq_bot.mpr (D.detect h))
  have sub : span K (Set.range (D.observe ∘ (U.map D.residue).col ∘ l.get)) ≤ Y := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact D.member Y gen (neg _ (List.get_mem _ i))
  have eq := linearIndependent_iff_card_eq_finrank_span.mp test
  rw [Fintype.card_fin] at eq
  exact eq.le.trans (finrank_mono sub)

end Tests
end
end JFlat.Integral
