import Toroidal.TorusSingularBasis
import Toroidal.PhysicalPeriodCover
import Toroidal.CoverTransfer

/-! The map on integral singular H₁ induced by a lattice covering. Its
matrix index is unchanged by any homeomorphism identifying its source. -/
namespace Toroidal.CoveringHomology
open CategoryTheory Limits TorusCover EmbeddedHoneycomb IntegralRayTransfer
open FlatHexagons (Grid Plane)
open SingularCurves Convexity Topology Set TorusWindingZ TorusSingularBasis
open scoped Simplicial
noncomputable section
abbrev H₁Z (X : TopCat.{0}) := (chains X).homology 1
abbrev F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj coeff
abbrev push {X Y : TopCat.{0}} (f : X ⟶ Y) : H₁Z X ⟶ H₁Z Y := F.map f
abbrev byHomeo {X Y : TopCat.{0}} (g : X ≃ₜ Y) : H₁Z X ≃ₗ[ℤ] H₁Z Y := (F.mapIso (TopCat.isoOfHomeo g)).toLinearEquiv
abbrev Frame := PhysicalPeriodCover.Frame
abbrev B := Module.Basis.finTwoProd ℤ

theorem cycle_winding {X : TopCat.{0}} (f : X ⟶ base) (x : coeff ⟶ (chains X).X 1)
    (hx : x ≫ (chains X).d 1 0=0) (b : Bool) :
    cycleClass x hx ≫ push f ≫ winding b=x ≫ (SSet.chainComplexMap (TopCat.toSSet.map f) coeff).f 1 ≫ evaluate b := by
  let φ := SSet.chainComplexMap (TopCat.toSSet.map f) coeff
  change cycleClass x hx ≫ HomologicalComplex.homologyMap φ 1 ≫ winding b=_
  unfold cycleClass
  rw [Category.assoc,←Category.assoc ((chains X).homologyπ 1),HomologicalComplex.homologyπ_naturality,
    Category.assoc,on_cycles,←Category.assoc (HomologicalComplex.cyclesMap φ 1),HomologicalComplex.cyclesMap_i]
  simp only [Category.assoc,HomologicalComplex.liftCycles_i_assoc,φ]

/-- The singular homology action of a torus map induced by an integral
linear transformation, in the two winding coordinates. -/
theorem linear_action (A : Frame) (f : base ⟶ base) (acts : ∀ p, f (q p)=q (A.R p)) (x : H₁Z base) :
    coordinates (push f x)=A.Z (coordinates x) := by
  let φ := SSet.chainComplexMap (TopCat.toSSet.map f) coeff
  have edge (b : Bool) (d : Dir) : edgeZ (S:=base) (theta d) ≫ φ.f 1 ≫ evaluate b=
      coordinate b (level (A.R standardB)+A.Z (HexagonCover.generator d)-level (A.R standardA)) • 𝟙 coeff := by
    let s := (TopCat.toSSet.map f).app _ (Drawing.oneSimplex base (theta d))
    let L : C(Δ 1,Plane) := ⟨fun t => A.R (straightTheta d (StdSimplex.homeomorphI t)),by
      change Continuous (fun t : Δ 1 => ((A.R (_:Plane)).1,(A.R (_:Plane)).2))
      dsimp [PhysicalPeriodCover.Frame.R]; fun_prop⟩
    have lifts (t) : q (L t)=point s t := (acts (straightTheta d (StdSimplex.homeomorphI t))).symm
    unfold edgeZ
    rw [←Category.assoc,SSet.ι_chainComplexMap_f,on_edge]
    change coordinate b (jump s) • _=_
    rw [jump_on_lift s L lifts]
    change coordinate b (level (A.R (straightTheta d (StdSimplex.homeomorphI _)))-
      level (A.R (straightTheta d (StdSimplex.homeomorphI _)))) • _=_
    rw [StdSimplex.homeomorphI_single_one,StdSimplex.homeomorphI_single_zero,(straightTheta d).target,
      (straightTheta d).source,map_add,A.cast_Z,level_shift]
  have each (b : Bool) (d : Dir) :
      thetaClass d ≫ push f ≫ winding b=coordinate b (A.Z (HexagonCover.generator d)) • 𝟙 coeff := by
    rw [cycle_winding]; unfold thetaDifference
    rw [Preadditive.sub_comp,edge,edge,←sub_smul]
    congr 1; rw [←map_sub]; apply congrArg (coordinate b)
    change _-(_+A.Z 0-_) = _; rw [map_zero]; abel
  have atValue (b : Bool) (d : Dir) (n : ℤ) :
      winding b (push f (thetaClass d n))=n*coordinate b (A.Z (HexagonCover.generator d)) := by
    exact (ConcreteCategory.congr_hom (each b d) n).trans (Int.mul_comm _ _)
  let z := coordinates x
  have expand : x=thetaClass .up z.1+thetaClass .left z.2 := (coordinates.symm_apply_apply x).symm
  change coordinates (push f x)=A.Z z
  conv_lhs => rw [expand]
  apply Prod.ext
  · change winding false (push f (_+_))=_
    rw [map_add,map_add,atValue,atValue]
    simp [coordinate,HexagonCover.generator,PhysicalPeriodCover.Frame.Z]
  · change winding true (push f (_+_))=_
    rw [map_add,map_add,atValue,atValue]
    simp [coordinate,HexagonCover.generator,PhysicalPeriodCover.Frame.Z]

private theorem subgroup_frame (K : AddSubgroup Grid) [K.FiniteIndex] :
    ∃ A : Frame, A.Z.range=K ∧ A.det.natAbs=K.index ∧ A.det≠0 := by
  have rank : Module.finrank ℤ K=2 := by
    rw [AddSubgroup.finrank_eq_of_finiteIndex,Module.finrank_eq_card_basis B,Fintype.card_fin]
  obtain ⟨n,D⟩ := Submodule.basisOfPid B K.toIntSubmodule
  let D' : Module.Basis (Fin n) ℤ K := D
  have dim := Module.finrank_eq_card_basis D'
  rw [Fintype.card_fin] at dim
  let C : Module.Basis (Fin 2) ℤ K := (dim.symm.trans rank) ▸ D'
  let A : Frame := ⟨(C 0).val.1,(C 1).val.1,(C 0).val.2,(C 1).val.2⟩
  have formula (z : Grid) : A.Z z=z.1 • (C 0).val+z.2 • (C 1).val := by
    ext <;> simp [A,PhysicalPeriodCover.Frame.Z]
  have range_eq : A.Z.range=K := by
    ext x; constructor
    · rintro ⟨z,rfl⟩; rw [formula]; exact K.add_mem (K.zsmul_mem (C 0).property _) (K.zsmul_mem (C 1).property _)
    · intro hx; let k : K := ⟨x,hx⟩
      refine ⟨(C.repr k 0,C.repr k 1),?_⟩
      have repr := congrArg Subtype.val (C.sum_repr k)
      rw [Fin.sum_univ_two] at repr
      exact (formula _).trans repr
  have mat : B.toMatrix (fun i => (C i).val)=!![A.p,A.q;A.r,A.t] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B,A,Module.Basis.toMatrix_apply,Module.Basis.finTwoProd]
  have det := AddSubgroup.index_eq_natAbs_det B K C
  change K.index=(B.toMatrix (fun i => (C i).val)).det.natAbs at det
  rw [mat,Matrix.det_fin_two_of] at det
  have eq : A.det.natAbs=K.index := det.symm
  refine ⟨A,range_eq,eq,?_⟩
  intro hz; rw [hz,Int.natAbs_zero] at eq
  exact K.index_ne_zero eq.symm

/-- The matrix of the marked map in any integral source coordinates has
determinant of absolute value equal to the lattice index. -/
theorem determinant {X : TopCat.{0}} (K : AddSubgroup Grid) [K.FiniteIndex]
    (g : X ≃ₜ Realization K) (f : X ⟶ base) (realizes : ∀ x, f x=projection integerGrid K (g x))
    (source : H₁Z X ≃ₗ[ℤ] Grid) :
    (LinearMap.toMatrix B B (coordinates.toLinearMap ∘ₗ (push f).hom ∘ₗ source.symm.toLinearMap)).det.natAbs=K.index := by
  obtain ⟨A,periods,degree,det⟩ := subgroup_frame K
  let chart := A.quotientChart det K periods
  let h : base ≃ₜ X := chart.trans g.symm
  let bmap : base ⟶ base := (TopCat.isoOfHomeo h).hom ≫ f
  have formula (p : Plane) : bmap (q p)=q (A.R p) := by
    change f (g.symm (chart (q p)))=_
    rw [realizes,g.apply_symm_apply]; exact congrArg (projection integerGrid K) (A.quotientChart_mk det K periods p)
  let changeBasis := (source.symm.trans (byHomeo h).symm).trans coordinates
  have fac : coordinates.toLinearMap ∘ₗ (push f).hom ∘ₗ source.symm.toLinearMap=
      A.Z.toIntLinearMap ∘ₗ changeBasis.toLinearMap := by
    apply LinearMap.ext; intro z
    let u := (byHomeo h).symm (source.symm z)
    have acts := linear_action A bmap formula u
    have comp : push bmap=push ((TopCat.isoOfHomeo h).hom) ≫ push f := F.map_comp _ _
    change coordinates (push f (source.symm z))=A.Z (coordinates u)
    rw [comp] at acts
    change coordinates (push f (byHomeo h u))=_ at acts
    simpa only [u,LinearEquiv.apply_symm_apply] using acts
  have ma : LinearMap.toMatrix B B A.Z.toIntLinearMap=!![A.p,A.q;A.r,A.t] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B,PhysicalPeriodCover.Frame.Z,LinearMap.toMatrix_apply,Module.Basis.finTwoProd]
  rw [fac,LinearMap.toMatrix_comp B B B,Matrix.det_mul,Int.natAbs_mul,
    Int.isUnit_iff_natAbs_eq.mp (changeBasis.isUnit_det B B),mul_one,ma,Matrix.det_fin_two_of]
  exact degree

end
end Toroidal.CoveringHomology
