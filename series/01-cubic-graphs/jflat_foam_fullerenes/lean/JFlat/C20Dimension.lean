/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShortFacet
import JFlat.Negative
import JFlat.Dodecahedron
import JFlat.Grading
import JFlat.IntegralIndex

/-! Pass from an arbitrary remainder at a short disk to a finite
family on the source web, then close in the dodecahedral web. A
full-rank check is used on each source, never a conjectural spanning
assumption on the dodecahedron. -/
namespace JFlat.Dodecahedron
noncomputable section
open Module Submodule
variable {A : Boundary} {n : ℕ}

def rows (A : Boundary) (word : Fin 1080 → A.Foam) :=
  span F (Set.range (A.closed ∘ word))

/-- One source of an incoming zip or I–H. The finite columns are
identified by their closed pairings at the target. -/
structure Source (A : Boundary) (word : Fin 1080 → A.Foam) (n : ℕ) where
  B : Boundary
  strip : Saddle B A
  wt : B.Foam → ℤ
  theory : Disk.Character B
  sample : Fin n → B.Free
  col : Fin n → Disk.Column
  tests : ∀ i, theory.represents (sample i) (col i)
  all : ∀ x : B.Foam, ∃ v, theory.represents (B.gen x) v ∧ v.degree = wt x
  cap : B.Bound n
  gram : Bits
  matrix : B.Gram sample (decode n n gram)
  check : rankOK n n n gram = true
  matchLow : ∀ i, (col i).degree + 1 < 0 → ∃ j,
    A.inspect (strip.induced (B.classOf (sample i))) = A.closed (word j)

variable {word : Fin 1080 → A.Foam}

/-- There is no bound on the topology of the remainder. Saturation
and homogeneity project it to the selected source degree. -/
theorem source_span (S : Source A word n) (x : S.B.Foam)
    (h : S.wt x + 1 < 0) : A.closed (S.strip.glue x) ∈ rows A word := by
  obtain ⟨v,hv,d⟩ := S.all x
  have sat := S.B.saturation S.cap S.matrix (rank_sound S.check)
  have m : S.B.classOf (S.B.gen x) ∈ Disk.piece S.theory (S.wt x) :=
    subset_span ⟨_,_,hv,d,rfl⟩
  rw [Disk.piece_eq S.tests sat.1.2 sat.2.1.1] at m
  let f := A.inspect.comp S.strip.induced
  have sub : Disk.selected S.B S.sample S.col (S.wt x) ≤ (rows A word).comap f := by
    apply span_le.mpr
    rintro _ ⟨i,eq,rfl⟩
    obtain ⟨j,hj⟩ := S.matchLow i (by rw [eq]; exact h)
    exact subset_span ⟨j,hj.symm⟩
  have result : f (S.B.classOf (S.B.gen x)) ∈ rows A word := sub m
  rw [show f (S.B.classOf (S.B.gen x)) = A.closed (S.strip.glue x) by
    rw [show f = A.inspect.comp S.strip.induced from rfl,LinearMap.comp_apply,
      Saddle.induced_class,Boundary.inspect_class]
    simp [Saddle.onFree,Boundary.gen,Finsupp.linearCombination_single,Boundary.close]] at result
  exact result

/-- Sixty source webs with no restriction on the remainders after
cutting off the two types of boundary patches. -/
structure Incoming (A : Boundary) (word : Fin 1080 → A.Foam) where
  zip : Fin 30 → Source A word 36
  ih : Fin 30 → Source A word 72

def outputs (S : Source A word n) : Set (A.Foam → F) :=
  {v | ∃ x, S.wt x + 1 < 0 ∧ A.closed (S.strip.glue x) = v}

def collars (I : Incoming A word) :=
  span F {v | ∃ e, v ∈ outputs (I.zip e) ∨ v ∈ outputs (I.ih e)}

theorem collars_le (I : Incoming A word) : collars I ≤ rows A word := by
  apply span_le.mpr
  rintro v ⟨e,⟨x,h,rfl⟩|⟨x,h,rfl⟩⟩
  · exact source_span (I.zip e) x h
  · exact source_span (I.ih e) x h

/-- The topological data are stated at the level of one generator
and its small patches. The pairing rule reads a degree-tagged binary
vector by closing with any tester of the opposite degree. -/
structure Laws (A : Boundary) (r : Report) where
  degree : A.Foam → ℤ
  word : Fin 1080 → A.Foam
  input : Incoming A word
  localData : ShortFacet.Data A degree (collars input)
  sym : ∀ x y, A.closed x y = A.closed y x
  opp : ∀ x y, A.closed x y ≠ 0 → degree x + degree y = 0
  surfaces : ∀ x, localData.colored x → ∃ a b c : ℤ,
    degree x = 2 * ((localData.count x).dots : ℤ) - (a+b+c) ∧
    a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1
  evaluate : Vec 240 →ₗ[F] (A.Foam → F)
  read : ∀ i, evaluate ((decode 240 1080 r.low).col i) = A.closed (word i)

theorem upper {r : Report} (P : Laws A r) (rank : (decode 240 1080 r.low).rank = 29) :
    A.Bound 58 := by
  have zero (x : A.Foam) (h : P.degree x = 0) : A.closed x = 0 := by
    apply P.localData.empty
    intro col
    obtain ⟨a,b,c,d,i,j,k⟩ := P.surfaces x col
    omega
  obtain ⟨finite,small⟩ := Negative.image (A:=A) _ P.evaluate P.word P.read
  let _ : FiniteDimensional F (rows A P.word) := finite
  exact Negative.bound (A:=A) (n:=29) P.degree (rows A P.word) (small.trans rank.le)
    P.sym P.opp zero (fun x h => collars_le P.input (ShortFacet.reduce P.localData x h))

/-- This conclusion only needs the dodecahedral boundary and its
58-word Gram table. No identifications of the four maps are needed. -/
theorem dimension_58 {r : Report} (p : report = some r) (P : Laws A r)
    (s : Fin 58 → A.Free) (g : A.Gram s (decode 58 58 r.diagram.g[0]!)) :
    finrank F A.State = 58 := by
  obtain ⟨t,h,rank,sol,_⟩ := certificate
  obtain rfl := Option.some.inj (h.symm.trans p)
  exact (A.saturation (upper P rank) g sol.2.2.2.1).2.2

theorem theorem_5_8 :
    ∃ r, report = some r ∧ ∀ D : Diagram, Laws D.L0 r →
      D.L1.Bound 72 → D.K0.Bound 48 → D.K1.Bound 36 →
      D.Evidence r.diagram dims → D.Ordinary dims ranks hom := by
  obtain ⟨r,h,rank,sol,chain⟩ := certificate
  exact ⟨r,h,fun D P a b c e => D.descend_chain ⟨upper P rank,a,b,c⟩ e sol chain⟩

/-- A proper enlargement would make the full pairing unimodular.
The fiber has dimension 58, so that possibility is excluded. -/
theorem lattice {ι : Type} [Fintype ι] [DecidableEq ι] {G H T : Integral.Sq ι}
    (card : Fintype.card ι = 60)
    (form : G = T.transpose * H * T) (disc : G.det = Polynomial.X^2)
    (dim : finrank F A.State = 58) (fiber : (H.map Integral.atZero).rank = finrank F A.State) :
    T.det = 1 ∧ Function.Bijective T.mulVec := by
  rcases Integral.index form disc with h|⟨_,unit⟩
  · exact ⟨h,Integral.faithful h,Integral.onto h⟩
  have full : Function.Surjective (H.map Integral.atZero).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      (Matrix.mulVec_injective_iff_isUnit.mp (Integral.faithful_zero unit))
  have e := Matrix.mulVec_surjective_iff_rank_eq_card.mp full
  rw [fiber,dim,card] at e
  contradiction

end
end JFlat.Dodecahedron
