/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.W4Lattice

/-! Determine the actual binary span of all degree -1 generators.
The same nineteen sampled columns give a basis in either surviving
lattice. The test field used to exclude the third case is arbitrary. -/
namespace JFlat.Disk.W4Index
noncomputable section
open Integral Matrix Spherical.Fixed Spherical.Fixed.Ordinary Submodule Module
variable {t : Frame} {z : WResult} {L : Type} [Field L] {r : Roots L}
  {A : Boundary} {X : Form r A (size t 0)}
  (B : FreeData X 180) (P : Fin 180 → List A.Foam)

/-- Take arbitrary lists of generators. Geometry enters only in the
application proving the Gram identity for these lists. -/
def sampleMatrix : Sq (Fin 180) :=
  Matrix.of fun i k => B.total (P k) i

def degreeMinusOne (A : Boundary) (deg : A.Foam → ℤ) : Submodule F A.State :=
  span F (Set.range fun a : {a // deg a = -1} => A.classOf (A.gen a.val))

def observed (i : Fin 180) : A.Foam → F :=
  (B.tests (RingHom.id F)).observe (atZero ∘ (sampleMatrix B P).col i)

def selectedSpan := span F (Set.range (observed B P ∘ (minusOne t).get))

theorem faithful_columns (h : Data t z) (cert : W4Certificate z) : LinearIndependent F
    (((rawGram t z).map atZero).col ∘ (minusOne t).get) := by
  obtain ⟨V,unit,v⟩ := factors (by decide : first ≠ last) (determinants h cert).1 (null h h.p) (null h h.q)
  have det : (V.map atZero).det = atZero V.det := (atZero.map_det V).symm
  have li := Matrix.linearIndependent_cols_of_isUnit
    ((isUnit_iff_isUnit_det (V.map atZero)).mpr (by rw [det,unit,map_one]; exact isUnit_one))
  have nd : (minusOne t).Nodup := (List.nodup_finRange _).filter _
  have e : ((rawGram t z).map atZero).col ∘ (minusOne t).get =
      (V.map atZero).col ∘ (minusOne t).get := by
    funext i j
    let a := (minusOne t).get i
    have d : degree t 0 a = -1 := (negative a).mp (List.get_mem _ _)
    have ne : ¬ (a = first ∨ a = last) := by
      rintro (eq|eq)
      · rw [eq,h.dp] at d
        exact (by decide : (1 : ℤ) ≠ -1) d
      · rw [eq,h.dq] at d
        exact (by decide : (5 : ℤ) ≠ -1) d
    change atZero (rawGram t z j a) = atZero (V j a)
    rw [v,mul_diagonal,ite_eq_right ne,mul_one]
  rw [e]
  exact li.comp _ (fun _ _ eq => nd.get_inj_iff.mp eq)

def readAt (l : List A.Foam) : (A.Foam → F) →ₗ[F] F :=
  (l.map fun a => LinearMap.proj a).sum

theorem read_id {m n : ℕ} {Y : Form r A m} (C : FreeData Y n) (x : Fin n → S) (a : A.Foam) :
    (C.tests (RingHom.id F)).observe (atZero ∘ x) a =
      atZero (Integral.pairing C.H x (C.vec a)) := by
  have h := (C.tests (RingHom.id F)).read x a
  rw [Polynomial.coeff_zero_eq_eval_zero] at h
  exact h

theorem readAt_total (l : List A.Foam) (x : Fin 180 → S) :
    readAt (A:=A) l ((B.tests (RingHom.id F)).observe (atZero ∘ x)) =
      atZero (Integral.pairing B.H x (B.total l)) := by
  induction l with
  | nil => simp [readAt,FreeData.total,Integral.pairing]
  | cons a l ih =>
    have plus : readAt (A:=A) (a::l) = LinearMap.proj a + readAt (A:=A) l := by
      simp [readAt]
    have read := read_id B x a
    have total : B.total (a::l) = B.vec a + B.total l := by simp [FreeData.total]
    rw [plus,LinearMap.add_apply,ih,total,Integral.pairing,Integral.pairing,add_dotProduct,map_add]
    rw [LinearMap.proj_apply, read,Integral.pairing]

theorem read_column {n : ℕ} (T H : Sq (Fin n)) (i k : Fin n) :
    Integral.pairing H (T.col i) (T.col k) = (Tᵀ * H * T) k i := by
  rw [Matrix.mul_assoc]
  rfl

theorem selected_independent (h : Data t z) (cert : W4Certificate z)
    (form : rawGram t z = (sampleMatrix B P)ᵀ * B.H * sampleMatrix B P) :
    LinearIndependent F (observed B P ∘ (minusOne t).get) := by
  let f := LinearMap.pi fun i => readAt (A:=A) (P i)
  apply LinearIndependent.of_comp f
  have e : f ∘ (observed B P ∘ (minusOne t).get) =
      ((rawGram t z).map atZero).col ∘ (minusOne t).get := by
    funext i k
    change readAt (A:=A) (P k)
      ((B.tests (RingHom.id F)).observe (atZero ∘ (sampleMatrix B P).col ((minusOne t).get i))) = _
    rw [readAt_total]
    change atZero (Integral.pairing B.H ((sampleMatrix B P).col ((minusOne t).get i))
      ((sampleMatrix B P).col k)) = atZero (rawGram t z k ((minusOne t).get i))
    rw [read_column,form]
  rw [e]
  exact faithful_columns h cert

theorem gen_eq (a : A.Foam) :
    (B.tests (RingHom.id F)).observe (atZero ∘ B.vec a) =
      A.inspect (A.classOf (A.gen a)) := by
  rw [A.inspect_class,A.close_gen]
  funext b
  rw [read_id]
  change (Integral.pairing B.H (B.vec a) (B.vec b)).eval 0 = _
  rw [← Polynomial.coeff_zero_eq_eval_zero,← B.read,X.zero,A.testing_single]

theorem selected_sub (gr : Columns (B.tests (RingHom.id F)) t (sampleMatrix B P)) :
    selectedSpan B P ≤ (degreeMinusOne A B.deg).map A.inspect := by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  have d := gr ((minusOne t).get i)
  rw [(negative _).mp (List.get_mem _ i)] at d
  apply (B.tests (RingHom.id F)).member _ _ d
  intro a ha
  change (B.tests (RingHom.id F)).observe (atZero ∘ B.vec a) ∈ _
  rw [gen_eq]
  exact ⟨_,subset_span ⟨⟨a,ha⟩,rfl⟩,rfl⟩

theorem off {n : ℕ} {β : Type} {H : Sq (Fin n)} (D : Tests F β H) {d : ℤ} {v : Fin n → S}
    (g : D.Graded v d) (ne : d ≠ -1) : D.project (D.observe (D.reduce v)) = 0 := by
  funext b
  change (if D.deg b = 1 then _ else _) = 0
  split
  · exact D.support g b (by omega)
  · rfl

theorem proj_col (gr : Columns (B.tests (RingHom.id F)) t (sampleMatrix B P)) (i : Fin 180) :
    (B.tests (RingHom.id F)).project (observed B P i) ∈ selectedSpan B P := by
  by_cases h : degree t 0 i = -1
  · have d := gr i
    rw [h] at d
    have e : (B.tests (RingHom.id F)).project (observed B P i) = observed B P i :=
      (B.tests (RingHom.id F)).kept d
    rw [e]
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp ((negative i).mpr h)
    exact subset_span ⟨k,rfl⟩
  · have e : (B.tests (RingHom.id F)).project (observed B P i) = 0 := off _ (gr i) h
    rw [e]
    exact Submodule.zero_mem _

theorem generator_grade {m n : ℕ} {Y : Form r A m} (C : FreeData Y n) (a : A.Foam) :
    (C.tests (RingHom.id F)).Graded (C.vec a) (C.deg a) :=
  (C.tests (RingHom.id F)).homogeneous a

theorem spans (V : Sq (Fin 180)) (det : V.det = 1)
    (p : ∀ i, (B.tests (RingHom.id F)).project
      ((B.tests (RingHom.id F)).observe (atZero ∘ V.col i)) ∈ selectedSpan B P) :
    (degreeMinusOne A B.deg).map A.inspect ≤ selectedSpan B P := by
  let D := B.tests (RingHom.id F)
  have li := Matrix.linearIndependent_cols_of_isUnit
    ((isUnit_iff_isUnit_det (V.map atZero)).mpr (by
      have e : (V.map atZero).det = atZero V.det := (atZero.map_det V).symm
      rw [e,det,map_one]
      exact isUnit_one))
  have full := li.span_eq_top_of_card_eq_finrank (by rw [finrank_pi])
  have step (x : Fin 180 → F) : D.project (D.observe x) ∈ selectedSpan B P := by
    have mem : x ∈ span F (Set.range (V.map atZero).col) := by rw [full]; exact mem_top
    induction mem using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩ := hv
      exact p i
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add,map_add]; exact Submodule.add_mem _ hx hy
    | smul a _ _ hx => rw [map_smul,map_smul]; exact Submodule.smul_mem _ a hx
  rw [degreeMinusOne,map_span,← Set.range_comp]
  apply span_le.mpr
  rintro _ ⟨⟨a,h⟩,rfl⟩
  change A.inspect (A.classOf (A.gen a)) ∈ _
  rw [← gen_eq B a]
  have g : D.Graded (B.vec a) (-1) := by
    rw [← h]
    exact generator_grade B a
  have e : D.project (D.observe (atZero ∘ B.vec a)) = D.observe (atZero ∘ B.vec a) := D.kept g
  exact e ▸ step (atZero ∘ B.vec a)

theorem degree_count (h : Data t z) (cert : W4Certificate z)
    (form : rawGram t z = (sampleMatrix B P)ᵀ * B.H * sampleMatrix B P)
    (gr : Columns (B.tests (RingHom.id F)) t (sampleMatrix B P))
    (choice : (sampleMatrix B P).det = 1 ∨ ∃ V, Replaced (sampleMatrix B P) V first) :
    finrank F (degreeMinusOne A B.deg) = 19 := by
  have eq : (degreeMinusOne A B.deg).map A.inspect = selectedSpan B P := by
    refine le_antisymm ?_ (selected_sub B P gr)
    rcases choice with unit|⟨V,rep⟩
    · exact spans B P _ unit (proj_col B P gr)
    apply spans B P _ rep.unit
    intro i
    by_cases e : i = first
    · subst i
      have g := (B.tests (RingHom.id F)).quotient_weight (gr first) rep.numerator
      rw [h.dp] at g
      have zero : (B.tests (RingHom.id F)).project
          ((B.tests (RingHom.id F)).observe (atZero ∘ V.col first)) = 0 := off _ g (by decide)
      rw [zero]
      exact Submodule.zero_mem _
    · rw [← rep.unchanged e]
      exact proj_col B P gr i
  have n := linearIndependent_iff_card_eq_finrank_span.mp (selected_independent B P h cert form)
  rw [Fintype.card_fin] at n
  rw [(Submodule.equivMapOfInjective A.inspect A.inspect_injective
    (degreeMinusOne A B.deg)).finrank_eq,eq]
  exact n.symm.trans h.count

end
end JFlat.Disk.W4Index
