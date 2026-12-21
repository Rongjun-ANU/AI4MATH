import Toroidal.TorusWindingZ

/-! Integral singular H₁ of the base torus in the two theta coordinates.
Contracting the plane gives a potential upstairs for the class of every
singular edge modulo boundaries. A deck translation changes this potential
by a constant, so every closed chain is determined by its two periods. -/
namespace Toroidal.TorusSingularBasis
open CategoryTheory Limits TorusCover FlatHexagons EmbeddedHoneycomb IntegralRayTransfer
open SingularCurves Convexity Topology Set TorusWindingZ
open scoped Simplicial
noncomputable section
private abbrev upstairs := TopCat.of Plane
private abbrev T := chains base
private abbrev U := chains upstairs
private abbrev Q := T.opcycles 1
private abbrev πQ := T.pOpcycles 1
private def project : upstairs ⟶ base := TopCat.ofHom ⟨q,QuotientAddGroup.continuous_mk⟩
private def constant : upstairs ⟶ base := TopCat.ofHom (ContinuousMap.const _ (q 0))

private def contraction : TopCat.Homotopy project constant where
  toFun p := q ((1-p.1.val) • p.2)
  continuous_toFun := QuotientAddGroup.continuous_mk.comp (by fun_prop)
  map_zero_left x := by change q ((1-(0:ℝ)) • x)=q x; simp
  map_one_left x := by change q ((1-(1:ℝ)) • x)=q 0; simp

private abbrev H : _root_.Homotopy (SSet.chainComplexMap (TopCat.toSSet.map project) coeff)
    (SSet.chainComplexMap (TopCat.toSSet.map constant) coeff) :=
  contraction.singularChainComplexFunctorObjMap coeff
private def spoke (x : Plane) : coeff ⟶ Q := vertexZ (S:=upstairs) x ≫ H.hom 0 1 ≫ πQ
private def constSimplex (n : ℕ) : (Sing base) _⦋n⦌ := (base.toSSetObjEquiv _).symm (ContinuousMap.const _ (q 0))

private theorem const_zero : (Sing base).ιChainComplex (constSimplex 1) ≫ πQ=0 := by
  have eq : ((Sing base).ιChainComplex (constSimplex 2) : coeff ⟶ T.X 2) ≫ T.d 2 1=
      (Sing base).ιChainComplex (constSimplex 1) := by
    rw [SSet.ιChainComplex_d]
    change (∑ i : Fin 3,(-1:ℤ)^i.val • (Sing base).ιChainComplex (constSimplex 1))=_
    rw [Fin.sum_univ_three]
    simp
  rw [←eq,Category.assoc,HomologicalComplex.d_pOpcycles,comp_zero]

/-- One homotopy on the plane computes the class of every projected edge
modulo boundaries, including nonsmooth paths. -/
private theorem projected {x y : Plane} (p : Path x y) :
    edgeZ (S:=base) (p.map project.hom.continuous) ≫ πQ=spoke y-spoke x := by
  let f := SSet.chainComplexMap (TopCat.toSSet.map project) coeff
  let g := SSet.chainComplexMap (TopCat.toSSet.map constant) coeff
  have comm : f.f 1=U.d 1 0 ≫ H.hom 0 1 + H.hom 1 2 ≫ T.d 2 1 + g.f 1 := by
    simpa only [dNext_eq H.hom (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
      prevD_eq H.hom (show (ComplexShape.down ℕ).Rel 2 1 from rfl)] using H.comm 1
  have image : edgeZ (S:=upstairs) p ≫ f.f 1=edgeZ (S:=base) (p.map project.hom.continuous) := by
    unfold edgeZ; rw [SSet.ι_chainComplexMap_f]; rfl
  have collapsed : edgeZ (S:=upstairs) p ≫ g.f 1=(Sing base).ιChainComplex (constSimplex 1) := by
    unfold edgeZ; rw [SSet.ι_chainComplexMap_f]; rfl
  rw [←image,comm,Preadditive.comp_add,Preadditive.comp_add,Preadditive.add_comp,Preadditive.add_comp,
    collapsed,const_zero,add_zero]
  have higher : (edgeZ (S:=upstairs) p ≫ H.hom 1 2 ≫ T.d 2 1) ≫ πQ=0 := by
    simp only [Category.assoc,HomologicalComplex.d_pOpcycles,comp_zero]
  rw [higher,add_zero,←Category.assoc (edgeZ (S:=upstairs) p) (U.d 1 0),ends,
    Preadditive.sub_comp,Preadditive.sub_comp]
  simp only [spoke,Category.assoc]

private theorem shift_spoke (x y : Plane) (z : Grid) :
    spoke (x+integerGrid z)-spoke x=spoke (y+integerGrid z)-spoke y := by
  let p := straight x y
  let t := p.map (f:=fun a : Plane => a+integerGrid z) (continuous_id.add continuous_const)
  have same : edgeZ (S:=base) (t.map project.hom.continuous)=edgeZ (S:=base) (p.map project.hom.continuous) := by
    unfold edgeZ; congr 1; apply (base.toSSetObjEquiv _).injective; apply ContinuousMap.ext
    intro u; exact project_shift (p (StdSimplex.homeomorphI u)) z
  have eq := (projected t).symm.trans ((congrArg (fun v => v ≫ πQ) same).trans (projected p))
  change spoke (y+integerGrid z)-spoke (x+integerGrid z)=spoke y-spoke x at eq
  calc _ = (spoke (y+integerGrid z)-spoke y)-
             ((spoke (y+integerGrid z)-spoke (x+integerGrid z))-(spoke y-spoke x)) := by abel
       _ = _ := by rw [eq]; abel

private def period : Grid →+ (coeff ⟶ Q) where
  toFun z := spoke ((0:Plane)+integerGrid z)-spoke 0
  map_zero' := by simp
  map_add' z w := by
    have eq := shift_spoke ((0:Plane)+integerGrid z) 0 w
    rw [map_add,←add_assoc]
    calc _ = (spoke ((0+integerGrid z)+integerGrid w)-spoke (0+integerGrid z))+
               (spoke (0+integerGrid z)-spoke 0) := by abel
         _ = _ := by rw [eq,add_comm]

private theorem shift_value (x : Plane) (z : Grid) : spoke (x+integerGrid z)=spoke x+period z := by
  have eq := shift_spoke x 0 z
  change _=spoke x+(spoke (0+integerGrid z)-spoke 0)
  exact (sub_eq_iff_eq_add.mp eq).trans (add_comm _ _)

private theorem theta_mod_boundary (d : Dir) : thetaDifference d ≫ πQ=period (HexagonCover.generator d) := by
  have edge (d : Dir) : edgeZ (S:=base) (theta d) ≫ πQ=
      spoke (standardB+integerGrid (HexagonCover.generator d))-spoke standardA := by
    exact projected (straightTheta d)
  unfold thetaDifference; rw [Preadditive.sub_comp,edge,edge,shift_value]
  change _-(spoke (standardB+integerGrid 0)-spoke standardA)=_
  rw [map_zero,add_zero]; abel

private def selected (p : base) := (QuotientAddGroup.mk'_surjective integerGrid.range p).choose
private theorem selected_projects (p : base) : q (selected p)=p :=
  (QuotientAddGroup.mk'_surjective integerGrid.range p).choose_spec
private def value (p : base) := spoke (selected p)-period (level (selected p))

private theorem value_lift (x : Plane) : value (q x)=spoke x-period (level x) := by
  obtain ⟨z,h⟩ := fiber (selected_projects (q x))
  unfold value; rw [h,shift_value,level_shift,map_add]; abel

private def valueMap : T.X 0 ⟶ Q := Sigma.desc fun v => value (TopCat.toSSetObj₀Equiv v)
private theorem ends_value (s : (Sing base) _⦋1⦌) (i : Fin 2) :
    (Sing base).ιChainComplex ((Sing base).δ i s) ≫ valueMap=value (point s (.single (i.succAbove 0))) := by
  have eval (v : (Sing base) _⦋0⦌) : (Sing base).ιChainComplex v ≫ valueMap=value (TopCat.toSSetObj₀Equiv v) :=
    Sigma.ι_comp_desc _ _
  rw [eval]; apply congrArg value
  change base.toSSetObjEquiv _ ((Sing base).δ i s) default=_
  rw [TopCat.toSSetObjEquiv_δ_apply,Subsingleton.elim (default : Δ 0) (.single 0),StdSimplex.map_single]

private theorem diff_value (s : (Sing base) _⦋1⦌) :
    (Sing base).ιChainComplex s ≫ T.d 1 0 ≫ valueMap=value (point s (.single 1))-value (point s (.single 0)) := by
  rw [←Category.assoc,SSet.ιChainComplex_d]
  change (∑ i : Fin 2,(-1:ℤ)^i.val • (Sing base).ιChainComplex ((Sing base).δ i s)) ≫ valueMap=_
  rw [Fin.sum_univ_two]
  change ((1:ℤ) • _ + (-1:ℤ) • _) ≫ valueMap=_
  simp only [one_zsmul,neg_one_zsmul,Preadditive.add_comp,Preadditive.neg_comp,ends_value,sub_eq_add_neg]
  rfl

private theorem singular_edge (s : (Sing base) _⦋1⦌) :
    (Sing base).ιChainComplex s ≫ πQ =
      period (jump s)+(value (point s (.single 1))-value (point s (.single 0))) := by
  let F := lifted s
  let p : Path (F (.single 0)) (F (.single 1)) :=
    ⟨F.comp (↑StdSimplex.homeomorphI.symm : C(unitInterval,Δ 1)),
      by change F (StdSimplex.homeomorphI.symm 0)=_; rw [StdSimplex.homeomorphI_symm_zero],
      by change F (StdSimplex.homeomorphI.symm 1)=_; rw [StdSimplex.homeomorphI_symm_one]⟩
  have image : edgeZ (S:=base) (p.map project.hom.continuous)=(Sing base).ιChainComplex s := by
    unfold edgeZ; congr 1; apply (base.toSSetObjEquiv _).injective; apply ContinuousMap.ext; intro t
    change q (F (StdSimplex.homeomorphI.symm (StdSimplex.homeomorphI t)))=_
    rw [Homeomorph.symm_apply_apply]; exact projects s t
  rw [←image,projected,←projects s (.single 1),←projects s (.single 0),value_lift,value_lift]
  change _=period (level (F (.single 1))-level (F (.single 0)))+_
  rw [map_sub]; abel

private theorem expand_period (z : Grid) :
    period z=coordinate false z • (thetaDifference .up ≫ πQ)+coordinate true z • (thetaDifference .left ≫ πQ) := by
  rw [theta_mod_boundary,theta_mod_boundary]
  change period z=z.1 • period (1,0)+z.2 • period (0,1)
  rw [←map_zsmul,←map_zsmul,←map_add]; apply congrArg period
  ext <;> simp

private theorem chain_decomposition : πQ=
    (evaluate false ≫ thetaDifference .up ≫ πQ)+(evaluate true ≫ thetaDifference .left ≫ πQ)+T.d 1 0 ≫ valueMap := by
  apply (Sing base).chainComplex_hom_ext; intro s
  have acc (b : Bool) (d : Dir) : (Sing base).ιChainComplex s ≫ evaluate b ≫ thetaDifference d ≫ πQ=
      coordinate b (jump s) • (thetaDifference d ≫ πQ) := by
    rw [←Category.assoc ((Sing base).ιChainComplex s) (evaluate b),on_edge,Preadditive.zsmul_comp,Category.id_comp]
  rw [Preadditive.comp_add,Preadditive.comp_add,diff_value,acc,acc,←expand_period,singular_edge]

abbrev thetaClass (d : Dir) := cycleClass _ (base_closed d)
private theorem to_quotient (d : Dir) : thetaClass d ≫ T.homologyι 1=thetaDifference d ≫ πQ := by
  unfold thetaClass cycleClass
  rw [Category.assoc,HomologicalComplex.homology_π_ι,←Category.assoc,HomologicalComplex.liftCycles_i]

/-- Decomposition of the identity on the entire integral singular homology
group into the two named cycles and their coordinate winding numbers. -/
theorem reconstruct : winding false ≫ thetaClass .up+winding true ≫ thetaClass .left=𝟙 (T.homology 1) := by
  apply (cancel_epi (T.homologyπ 1)).mp
  apply (cancel_mono (T.homologyι 1)).mp
  have eq := congrArg (fun m => T.iCycles 1 ≫ m) chain_decomposition
  simp only [Preadditive.comp_add,←Category.assoc,HomologicalComplex.iCycles_d,zero_comp,add_zero] at eq
  rw [Preadditive.comp_add,Preadditive.add_comp,Category.comp_id,HomologicalComplex.homology_π_ι]
  simp only [←Category.assoc,on_cycles,Category.assoc _ (thetaClass _) _,to_quotient]
  simpa only [Category.assoc,to_quotient] using eq.symm

/-- The two winding numbers give an integral linear equivalence with ℤ².
Its inverse sends the standard basis to [H₀−D₀] and [V₀−D₀]. -/
def coordinates : T.homology 1 ≃ₗ[ℤ] Grid := AddEquiv.toIntLinearEquiv
  { toFun := fun x => (winding false x,winding true x)
    invFun := fun z => thetaClass .up z.1+thetaClass .left z.2
    left_inv := fun x => ConcreteCategory.congr_hom reconstruct x
    right_inv := by
      intro z
      have onClass (b : Bool) (d : Dir) (n : ℤ) :
          winding b (thetaClass d n)=coordinate b (HexagonCover.generator d)*n := by
        exact ConcreteCategory.congr_hom (on_theta_class b d) n
      apply Prod.ext
      · change winding false (_+_)=z.1
        rw [map_add,onClass,onClass]; change 1*z.1+0*z.2=z.1; ring
      · change winding true (_+_)=z.2
        rw [map_add,onClass,onClass]; change 0*z.1+1*z.2=z.2; ring
    map_add' := by intro x y; exact Prod.ext (map_add _ _ _) (map_add _ _ _) }

theorem theta_basis :
    coordinates (thetaClass .up 1)=(1,0) ∧ coordinates (thetaClass .left 1)=(0,1) := by
  have val (b : Bool) (d : Dir) : winding b (thetaClass d 1)=coordinate b (HexagonCover.generator d) := by
    simpa using ConcreteCategory.congr_hom (on_theta_class b d) (1:ℤ)
  exact ⟨Prod.ext (val false .up) (val true .up),Prod.ext (val false .left) (val true .left)⟩

end
end Toroidal.TorusSingularBasis
