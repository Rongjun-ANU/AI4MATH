import Toroidal.GraphBand
import Toroidal.TransverseCount
import Toroidal.SurfaceVertexCharts
import Toroidal.EmbeddedStarDisks

/-! Theorem 2.2 for the actual singular classes and the cup characterization
of surface intersection, given a marked collar and a fundamental cycle. -/
namespace Toroidal.SurfaceSignature
open CategoryTheory Cellular Cellular.Rotation SingularCurves CupIntersection CollarIntersection
open FactorIntersection StripNeighborhood EmbeddedStarDisks Topology Set Metric
open scoped Simplicial
noncomputable section
variable {S : TopCat.{0}} {V E : Type} [Fintype V] [Fintype E] {M : Rotation V E}
variable (pt : V → S) (P : ∀ e : E, Path (pt (Drawing.graphEnds M e false)) (pt (Drawing.graphEnds M e true)))

/-- The surface form agrees with the cardinal of the actual transverse
intersections, reduced modulo two. The core and the input paths have no
assigned intersection values or vertex-order signs. -/
theorem crossing_pairing {B J : Type} [TopologicalSpace B] [Fintype J] (C : Collar B S) (c : Tait M)
    (core : GraphBand.Carries C c pt P) {F : (K S).homology 2} {ω : Surface.Pairing (H₁ S)}
    (pair : IsCupPairing F ω) (rep : GraphBand.Represents C c pt P core F)
    (p : J → C(unitInterval,S)) (trans : ∀ j, TransverseCount.Transverse C (p j))
    (cycle : TransverseCount.chain p ≫ (K S).d 1 0 = 0) :
    ω.form (TransverseCount.curve p cycle) ((Drawing.ofPaths M S pt P).curveClass (c.bicolored .flat)) =
      (Nat.card (Σ j, TransverseCount.Hits C (p j)) : F₂) := by
  obtain ⟨τ, ht, same, dual⟩ := GraphBand.dual_factor C c pt P core rep
  apply pairing_eq pair
  refine ⟨τ, ht, dual, ?_⟩
  rw [same]; exact TransverseCount.count_class C p trans cycle

def value (ω : Surface.Pairing (H₁ S)) (c : Tait M) : F₂ :=
  let D := Drawing.ofPaths M S pt P
  ω.form (D.curveClass (c.bicolored .left)) (D.curveClass (c.bicolored .flat))

/-- All conclusions of Theorem 2.2 for a given drawing.
The Kempe clause also covers a union of components. -/
def Conclusions (ω : Surface.Pairing (H₁ S)) : Prop :=
  (∀ c : Tait M, let D := Drawing.ofPaths M S pt P
    value pt P ω c = ω.form (D.curveClass (c.bicolored .left)) (D.curveClass (c.bicolored .up)) ∧
    value pt P ω c = ω.form (D.curveClass (c.bicolored .flat)) (D.curveClass (c.bicolored .up))) ∧
  (∀ (c g : Tait M) r s inside, c.switchOn g r s inside → value pt P ω c = value pt P ω g) ∧
  (∀ c : Tait M, value pt P ω c =
    (Fintype.card V / 2 : ℕ) + ∑ v, if Ribbon.reverseBit (c.frame v) then 1 else 0) ∧
  ∀ c g : Tait M, (if value pt P ω c + value pt P ω g = 0 then (1 : ℤ) else -1) =
    ∏ v, ((Equiv.Perm.sign (g.frame v * (c.frame v)⁻¹) : ℤˣ) : ℤ)

/-- The marked geometric neighborhood and a representative of the given
surface class imply all four conclusions with the specified cup pairing. -/
theorem of_bands {F : (K S).homology 2} {ω : Surface.Pairing (H₁ S)}
    (pair : IsCupPairing F ω)
    (emb : IsEmbedding (TopologicalGraph.realize (Drawing.graphEnds M) pt P))
    (bands : ∀ c : Tait M, ∃ (C : Collar (trace (coreEdges c pt P)) S) (mark : Marking C c pt P),
      GraphBand.Represents C c pt P mark.core F) : Conclusions pt P ω := by
  have eq (c : Tait M) : value pt P ω c = c.parity := by
    obtain ⟨C, mark, rep⟩ := bands c
    exact (pairing_eq pair (GraphBand.signature C c pt P mark rep emb)).trans c.formula.symm
  exact ⟨fun c => (Drawing.ofPaths M S pt P).singular_symmetry ω c,
    fun c g r s inside sw => (eq c).trans ((c.kempe_invariant g r s inside sw).trans (eq g).symm),
    fun c => (eq c).trans c.formula, fun c g => by rw [eq, eq]; exact c.relative_signature g⟩

/-- On a connected closed surface this singles out the mod-two fundamental
class by its intrinsic degree-two homology. -/
def Fundamental (F : (K S).homology 2) : Prop := F ≠ 0 ∧ ∀ y, y = 0 ∨ y = F

/-- When a test cochain detects the bicolored class, any exterior filling
of the band already gives the fundamental class of a closed connected
surface. No equality with that class is needed as input. -/
theorem fundamental_of_filling {B : Type} [TopologicalSpace B] (C : Collar B S) (c : Tait M)
    (core : GraphBand.Carries C c pt P) {F : (K S).homology 2} (fund : Fundamental F)
    (β : SingularCup.Cochain S 1) (hb : SingularCup.Closed β)
    (detected : IntersectionTrace.functional β hb ((Drawing.ofPaths M S pt P).curveClass (c.bicolored .flat)) ≠ 0)
    {n : ℕ} (tri : Fin n → (Sing S) _⦋2⦌)
    (off : ∀ j t, S.toSSetObjEquiv _ (tri j) t ∉ C.core)
    (cycle : GraphBand.bandChain C c pt P core tri ≫ (K S).d 2 1 = 0) :
    GraphBand.Represents C c pt P core F := by
  let G := ((K S).liftCycles' (GraphBand.bandChain C c pt P core tri) 1 rfl cycle ≫ (K S).homologyπ 2) (1 : F₂)
  have rep : GraphBand.Represents C c pt P core G := ⟨n, tri, off, cycle, rfl⟩
  obtain ⟨τ, ht, _, dual⟩ := GraphBand.dual_factor C c pt P core rep
  have nonzero : G ≠ 0 := by
    intro zero
    have test := dual β hb
    rw [zero, map_zero] at test
    exact detected test.symm
  exact ⟨n, tri, off, cycle, (fund.2 G).resolve_left nonzero⟩

private def circleVector (t : ℝ) : Plane := (Real.cos (2*Real.pi*t), Real.sin (2*Real.pi*t))

/-- An atlas transition is positive when it takes small positive circles
to loops of winding +1 about the image of their center. -/
def PositiveTransition (f : OpenPartialHomeomorph Plane Plane) : Prop :=
  ∀ (a : Plane) (r : ℝ), 0 < r → closedBall a r ⊆ f.source →
    ∃ θ : C(unitInterval,ℝ), θ 1 = θ 0 + 1 ∧
      ∀ t, ∃ k : ℝ, 0 < k ∧ f (a + r • circleVector t.val) = f a + k • circleVector (θ t)

def PositiveAtlas (S : TopCat.{0}) [ChartedSpace Plane S] : Prop :=
  ∀ x y : S, PositiveTransition ((chartAt Plane x).symm.trans (chartAt Plane y))

private def direction (z : Plane) : Plane := (Real.sqrt (z.1^2 + z.2^2))⁻¹ • z

/-- The stored order is read from three actual first exits in a positively
oriented chart. Normalizing direction puts square-boundary exits on a
Euclidean circle even when all three lie on one side of the square. -/
def ReadsRotation [ChartedSpace Plane S] : Prop :=
  ∀ v : V, ∃ (D : ChartDisk (pt v)) (t : Dir → unitInterval),
    D.chart = chartAt Plane (pt v) ∧
    (∀ d, t d ∈ Ioo 0 1 ∧ germ pt P v d (t d) ∈ frontier D.inside ∧
      ∀ u < t d, germ pt P v d u ∈ D.inside) ∧
    0 < SurfaceVertexCharts.turn (fun d => direction (D.chart (germ pt P v d (t d)) - D.chart (pt v)))

end
end Toroidal.SurfaceSignature
