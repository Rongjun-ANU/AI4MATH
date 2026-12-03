import Toroidal.MarkedSurface
import Toroidal.GraphHomology

/-! Integral singular homology transfer for the very same covering that
matches the physical rays in the original torus. -/
namespace Toroidal.IntegralRayTransfer
open CategoryTheory Dir Rays FaceCorners EmbeddedHoneycomb TorusCover FlatHexagons CompressedGraph
open SingularCurves Convexity Topology Set
open scoped Simplicial
noncomputable section
abbrev coeff := ModuleCat.of ℤ ℤ
abbrev chains (S : TopCat.{0}) := (Sing S).chainComplex coeff
abbrev base := TopCat.of (Plane ⧸ integerGrid.range)
private abbrev proj₀ := QuotientAddGroup.mk' integerGrid.range

def theta (d : Dir) : Path (proj₀ standardA) (proj₀ standardB) where
  toFun t := proj₀ (standardA+t.val • (standardB+integerGrid (HexagonCover.generator d)-standardA))
  continuous_toFun := QuotientAddGroup.continuous_mk.comp (by fun_prop)
  source' := by simp
  target' := by
    change proj₀ (standardA+(1:ℝ) • (_-standardA))=_
    rw [one_smul,show standardA+(standardB+integerGrid (HexagonCover.generator d)-standardA)=standardB+integerGrid (HexagonCover.generator d) by abel,map_add]
    exact add_eq_left.mpr ((QuotientAddGroup.eq_zero_iff _).2 ⟨_,rfl⟩)

theorem project_segment (K : AddSubgroup Grid) (x : Grid ⧸ K) (k : Dir) (t : unitInterval) :
    projection integerGrid K (segment K x standardA (standardB+integerGrid (HexagonCover.generator k)) t)=theta k t := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective K x
  unfold EmbeddedHoneycomb.segment; rw [map_add (projection _ _)]
  change proj₀ (integerGrid z)+proj₀ _=proj₀ _
  have zero : proj₀ (integerGrid z)=0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨z,rfl⟩
  rw [zero,zero_add]

def edgeZ {S : TopCat.{0}} {x y : S} (p : Path x y) : coeff ⟶ (chains S).X 1 :=
  (Sing S).ιChainComplex (Drawing.oneSimplex S p)
def vertexZ {S : TopCat.{0}} (x : S) : coeff ⟶ (chains S).X 0 :=
  (Sing S).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x)

theorem ends {S : TopCat.{0}} {x y : S} (p : Path x y) :
    edgeZ p ≫ (chains S).d 1 0=vertexZ y-vertexZ x := by
  unfold edgeZ; rw [SSet.ιChainComplex_d]
  change (∑ i : Fin 2,(-1:ℤ)^i.val • (Sing S).ιChainComplex ((Sing S).δ i (Drawing.oneSimplex S p)))=_
  rw [Fin.sum_univ_two,Drawing.endpoint S p 0,Drawing.endpoint S p 1]
  simp [vertexZ,sub_eq_add_neg]

def cycleClass {S : TopCat.{0}} (x : coeff ⟶ (chains S).X 1) (h : x ≫ (chains S).d 1 0=0) :
    coeff ⟶ (chains S).homology 1 :=
  (chains S).liftCycles x 0 ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl)) h ≫
    (chains S).homologyπ 1

private theorem natural {S T : TopCat.{0}} (f : S ⟶ T) (m : ℕ) (x : coeff ⟶ (chains S).X 1)
    (y : coeff ⟶ (chains T).X 1) (hx : x ≫ (chains S).d 1 0=0) (hy : y ≫ (chains T).d 1 0=0)
    (push : x ≫ (SSet.chainComplexMap (TopCat.toSSet.map f) coeff).f 1=m • y) :
    cycleClass x hx ≫ HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map f) coeff) 1=m • cycleClass y hy := by
  unfold cycleClass
  rw [Category.assoc,HomologicalComplex.homologyπ_naturality,←Category.assoc,←Preadditive.nsmul_comp]
  congr 1; apply (cancel_mono ((chains T).iCycles 1)).mp
  simpa only [Category.assoc,HomologicalComplex.cyclesMap_i,HomologicalComplex.liftCycles_i,HomologicalComplex.liftCycles_i_assoc,
    Preadditive.nsmul_comp] using push

variable {a b : ℤ} [Fintype (TorusCell a b)] (c : Labels a b) (hc : Proper c)
local instance (b : Bool) : Fintype (BranchOn c b) := Fintype.ofFinite _
abbrev original (a b : ℤ) := TopCat.of (Realization (lattice a b))
def sumColor (k : Dir) : coeff ⟶ (chains (original a b)).X 1 :=
  ∑ u : BranchOn c false, edgeZ (S:=original a b) (arc c hc (u,k))
def rayDifference (k : Dir) := sumColor c hc k-sumColor c hc .flat
def thetaDifference (k : Dir) := edgeZ (S:=base) (theta k)-edgeZ (S:=base) (theta .flat)

theorem source_closed (k : Dir) : rayDifference c hc k ≫ (chains (original a b)).d 1 0=0 := by
  let v (u : BranchOn c false) := vertexZ (S:=original a b) (point u.val)
  let w (u : BranchOn c true) := vertexZ (S:=original a b) (point u.val)
  have sum (k) : sumColor c hc k ≫ (chains (original a b)).d 1 0=(∑ u,w u)-∑ u,v u := by
    simp only [sumColor,Preadditive.sum_comp,ends,Finset.sum_sub_distrib]
    change (∑ u,w (opposite c hc k u))-(∑ u,v u)=_
    rw [Equiv.sum_comp (opposite c hc k)]
  rw [rayDifference,Preadditive.sub_comp,sum,sum,sub_self]
theorem base_closed (k : Dir) : thetaDifference k ≫ (chains base).d 1 0=0 := by
  rw [thetaDifference,Preadditive.sub_comp,ends,ends,sub_self]

/-- Any continuous map with the prescribed parameters has the stated
transfer on integral chains and on their actual singular homology classes. -/
theorem transfer_of_rays (f : original a b ⟶ base)
    (rays : ∀ u k t, f (arc c hc (u,k) t)=theta k t) :
    ∀ k, rayDifference c hc k ≫ (SSet.chainComplexMap (TopCat.toSSet.map f) coeff).f 1=
        Nat.card (BranchOn c false) • thetaDifference k ∧
      cycleClass _ (source_closed c hc k) ≫ HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map f) coeff) 1=
        Nat.card (BranchOn c false) • cycleClass _ (base_closed k) := by
  have each (u : BranchOn c false) (k : Dir) :
      edgeZ (S:=original a b) (arc c hc (u,k)) ≫ (SSet.chainComplexMap (TopCat.toSSet.map f) coeff).f 1=edgeZ (S:=base) (theta k) := by
    unfold edgeZ; rw [SSet.ι_chainComplexMap_f]
    congr 1; apply (base.toSSetObjEquiv _).injective; apply ContinuousMap.ext; intro z
    exact rays u k (StdSimplex.homeomorphI z)
  have push (k) : sumColor c hc k ≫ (SSet.chainComplexMap (TopCat.toSSet.map f) coeff).f 1=
      Nat.card (BranchOn c false) • edgeZ (S:=base) (theta k) := by
    simp only [sumColor,Preadditive.sum_comp,each,Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card]
  intro k
  have result : rayDifference c hc k ≫ (SSet.chainComplexMap (TopCat.toSSet.map f) coeff).f 1=
      Nat.card (BranchOn c false) • thetaDifference k := by
    rw [rayDifference,Preadditive.sub_comp,push,push,thetaDifference,nsmul_sub]
  exact ⟨result,natural f _ _ _ _ _ result⟩

/-- For the marked degree-m covering the pushforward is m times the base
cycle already on integral singular chains, and hence on mathlib's H₁ with
integer coefficients. Taking k=up and k=left gives the two printed columns. -/
theorem physical_transfer (cop : IsCoprime a b) (pos : 0<nBranch c) :
    ∃ f : original a b ⟶ base, IsCoveringMap f ∧
      (∀ y, Nat.card (f ⁻¹' {y})=Nat.card (BranchOn c false)) ∧
      ∀ k, rayDifference c hc k ≫ (SSet.chainComplexMap (TopCat.toSSet.map f) coeff).f 1=
          Nat.card (BranchOn c false) • thetaDifference k ∧
        cycleClass _ (source_closed c hc k) ≫ HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map f) coeff) 1=
          Nat.card (BranchOn c false) • cycleClass _ (base_closed k) := by
  obtain ⟨K,chart,G,cover,count,rays,_⟩ := MarkedSurface.covering c hc cop pos
  let f : original a b ⟶ base := TopCat.ofHom ⟨(projection integerGrid K) ∘ G,cover.continuous⟩
  refine ⟨f,cover,count,transfer_of_rays c hc f (fun u k t => ?_)⟩
  change projection integerGrid K (G (arc c hc (u,k) t))=theta k t
  rw [rays]; exact project_segment K _ _ _

end
end Toroidal.IntegralRayTransfer
