/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.W4Alternatives

/-! Restrict the two evaluations to degree-one testers. The negative
span includes all generators, even those outside the finite sample.
The values at zero and both points come from one homogeneous closed
polynomial on each pair of generators. -/
namespace JFlat.Disk.W4Index
noncomputable section
open Integral Module Submodule
variable {K β V : Type} [Field K] [AddCommGroup V] [Module K V]
  {H : Sq (Fin 180)} {D : Tests K β H}

def wt (a : Vertex) : ℤ := 2 * (a.1 : ℤ) + 4 * (a.2.1 : ℤ) + 6 * (a.2.2 : ℤ)

def valueAt (s : K × K × K) (q : List Vertex) : K :=
  (q.map fun a => s.1^a.1 * s.2.1^a.2.1 * s.2.2^a.2.2).sum

theorem vanish {q : List Vertex} {d : ℤ} (h : ∀ a ∈ q, wt a = d)
    (bad : d < 0 ∨ d % 2 = 1) (s : K × K × K) : valueAt s q = 0 := by
  cases q with
  | nil => simp [valueAt]
  | cons a l =>
    have e := h a (by simp)
    unfold wt at e
    omega

theorem invariant {q : List Vertex} {d : ℤ} (h : ∀ a ∈ q, wt a = d)
    (nonpos : d ≤ 0) (s t : K × K × K) : valueAt s q = valueAt t q := by
  unfold valueAt
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have e := h a ha
  unfold wt at e
  simp [show a.1 = 0 by omega,show a.2.1 = 0 by omega,show a.2.2 = 0 by omega]

def words (x : β → V) (I : Set β) : Submodule K V :=
  span K (Set.range fun a : I => x a.val)

def oddNegative (D : Tests K β H) : Set β := {a | D.deg a < 0 ∧ D.deg a % 2 = 1}

/-- The two points are given by their elementary symmetric coordinates.
E, N and U label the chosen even, negative odd and degree -3 inputs. -/
structure Evaluations (D : Tests K β H) (V : Type) [AddCommGroup V] [Module K V] where
  s : K × K × K
  t : K × K × K
  dual : V ≃ₗ[K] Module.Dual K V
  second : V →ₗ[K] Module.Dual K V
  x : β → V
  y : β → V
  closed : ∀ a b, ∃ q : List Vertex, (∀ u ∈ q, wt u = D.deg a + D.deg b) ∧
    dual (x a) (x b) = valueAt s q ∧ second (y a) (y b) = valueAt t q ∧
    D.bit ((Integral.pairing H (D.vec a) (D.vec b)).coeff 0) = valueAt (0,0,0) q
  E : Set β
  N : Set β
  U : Set β
  even : ∀ a ∈ E, D.deg a % 2 = 0
  negative : N ⊆ oddNegative D
  subset : U ⊆ N
  low : ∀ a ∈ U, D.deg a = -3
  ambient : finrank K V = 180
  evens : finrank K (words (K:=K) x E) = 120
  restricted : ∀ v ∈ words (K:=K) x E, (∀ w ∈ words (K:=K) x E, dual v w = 0) → v = 0
  nx : finrank K (words (K:=K) x N) = 30
  ny : finrank K (words (K:=K) y N) = 29
  small : finrank K (words (K:=K) y U) = 10

namespace Evaluations
variable (P : Evaluations D V)

def testsAt (D : Tests K β H) (x : β → V) (f : V →ₗ[K] Module.Dual K V) :
    V →ₗ[K] (β → K) where
  toFun v b := if D.deg b = 1 then f v (x b) else 0
  map_add' := by intro u v; funext b; simp only [Pi.add_apply]; split <;> simp
  map_smul' := by intro c v; funext b; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

theorem mono {I J : Set β} (x : β → V) (h : I ⊆ J) : words (K:=K) x I ≤ words (K:=K) x J := by
  apply span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact subset_span ⟨⟨a.val,h a.property⟩,rfl⟩

theorem orthogonal : (words (K:=K) P.x (oddNegative D)).map P.dual.toLinearMap ≤
    (words (K:=K) P.x P.E ⊔ words (K:=K) P.x (oddNegative D)).dualAnnihilator := by
  rw [words,map_span,← Set.range_comp]
  apply span_le.mpr
  rintro _ ⟨a,rfl⟩
  have ha : D.deg a.val < 0 ∧ D.deg a.val % 2 = 1 := a.property
  apply (Submodule.mem_dualAnnihilator _).mpr
  have kill : words (K:=K) P.x P.E ⊔ words (K:=K) P.x (oddNegative D) ≤
      LinearMap.ker (P.dual (P.x a.val)) := by
    apply sup_le
    · apply span_le.mpr
      rintro _ ⟨b,rfl⟩
      have hb := P.even b.val b.property
      obtain ⟨q,g,e,_⟩ := P.closed a.val b.val
      exact LinearMap.mem_ker.mpr (e.trans (vanish g (.inr (by omega)) _))
    · apply span_le.mpr
      rintro _ ⟨b,rfl⟩
      have hb : D.deg b.val < 0 := b.property.1
      obtain ⟨q,g,e,_⟩ := P.closed a.val b.val
      exact LinearMap.mem_ker.mpr (e.trans (vanish g (.inl (by omega)) _))
  exact fun _ hv => LinearMap.mem_ker.mp (kill hv)

theorem disjoint : Disjoint (words (K:=K) P.x P.E) (words (K:=K) P.x (oddNegative D)) := by
  apply Submodule.disjoint_def.mpr
  intro v he hn
  have a := P.orthogonal (show P.dual v ∈ (words (K:=K) P.x (oddNegative D)).map P.dual.toLinearMap
    from ⟨v,hn,rfl⟩)
  exact P.restricted v he fun w hw => (Submodule.mem_dualAnnihilator _).mp a w
    (show w ∈ words (K:=K) P.x P.E ⊔ words (K:=K) P.x (oddNegative D) from Submodule.mem_sup_left hw)

theorem killed : words (K:=K) P.y P.U ≤ LinearMap.ker (testsAt D P.y P.second) := by
  apply span_le.mpr
  rintro _ ⟨a,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext b
  change (if D.deg b = 1 then P.second (P.y a.val) (P.y b) else 0) = 0
  split
  · have ha := P.low a.val a.property
    obtain ⟨q,g,_,e,_⟩ := P.closed a.val b
    exact e.trans (vanish g (.inl (by omega)) _)
  · rfl

theorem transfer (a : P.N) :
    testsAt D P.x P.dual.toLinearMap (P.x a.val) = testsAt D P.y P.second (P.y a.val) := by
  funext b
  change (if D.deg b = 1 then P.dual (P.x a.val) (P.x b) else 0) =
    (if D.deg b = 1 then P.second (P.y a.val) (P.y b) else 0)
  split
  · have ha : D.deg a.val < 0 := (P.negative a.property).1
    obtain ⟨q,g,e,f,_⟩ := P.closed a.val b
    exact e.trans ((invariant g (by omega) _ _).trans f.symm)
  · rfl

theorem generators (a : β) (ha : D.deg a = -1) :
    D.observe (D.reduce (D.vec a)) ∈ (words (K:=K) P.x (oddNegative D)).map
      (testsAt D P.x P.dual.toLinearMap) := by
  have neg : a ∈ oddNegative D := by simp [oddNegative,ha]
  refine ⟨P.x a,subset_span ⟨⟨a,neg⟩,rfl⟩,?_⟩
  funext b
  change (if D.deg b = 1 then P.dual (P.x a) (P.x b) else 0) = _
  split
  · obtain ⟨q,g,e,_,f⟩ := P.closed a b
    rw [D.read,f,e]
    exact invariant g (by omega) _ _
  · exact (D.support (D.homogeneous a) b (by omega)).symm

def twoPoint : TwoPoint D V P.N where
  dual := P.dual
  even := words (K:=K) P.x P.E
  neg := words (K:=K) P.x (oddNegative D)
  low := words (K:=K) P.y P.U
  x a := P.x a.val
  y a := P.y a.val
  atX := testsAt D P.x P.dual.toLinearMap
  atY := testsAt D P.y P.second
  ambient := P.ambient
  evens := P.evens
  separate := P.disjoint
  orth := P.orthogonal
  sampled := mono P.x P.negative
  nx := P.nx
  ny := P.ny
  small := P.small
  sub := mono P.y P.subset
  vanish := P.killed
  transfer := P.transfer
  generators := P.generators

end Evaluations
end
end JFlat.Disk.W4Index
