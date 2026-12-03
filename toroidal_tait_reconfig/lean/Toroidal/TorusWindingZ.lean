import Toroidal.CoverCocycle
import Toroidal.IntegralRayTransfer

/-! The two integral winding numbers of arbitrary singular cycles on the
ordinary torus, calculated by lifting whole singular simplices. -/
namespace Toroidal.TorusWindingZ
open CategoryTheory Limits TorusCover FlatHexagons EmbeddedHoneycomb IntegralRayTransfer
open SingularCurves Convexity Topology Set
open scoped Simplicial
noncomputable section
abbrev q := QuotientAddGroup.mk' integerGrid.range
abbrev Δ (n : ℕ) := StdSimplex ℝ (Fin (n+1))
abbrev point {n : ℕ} (s : (Sing base) _⦋n⦌) := base.toSSetObjEquiv _ s

theorem cover : IsCoveringMap q := by
  have disc : _root_.IsDiscrete (q.ker : Set Plane) := by
    rw [QuotientAddGroup.ker_mk']; exact grid_embedding.isEmbedding.isInducing.isDiscrete_range
  exact ((QuotientAddGroup.isQuotientMap_mk integerGrid.range).isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom disc).isCoveringMap

def level (p : Plane) : Grid := (⌊p.1⌋,⌊p.2⌋)
theorem level_shift (p : Plane) (z : Grid) : level (p+integerGrid z)=level p+z := by
  apply Prod.ext <;> exact Int.floor_add_intCast _ _
theorem project_shift (p : Plane) (z : Grid) : q (p+integerGrid z)=q p := by
  rw [map_add,add_eq_left]; exact (QuotientAddGroup.eq_zero_iff _).2 ⟨z,rfl⟩
theorem fiber {x y : Plane} (h : q x=q y) : ∃ z, x=y+integerGrid z := by
  have diff : x-y∈integerGrid.range := (QuotientAddGroup.eq_zero_iff _).1
    (show q (x-y)=0 by rw [map_sub,h,sub_self])
  obtain ⟨z,hz⟩ := diff; exact ⟨z,by rw [hz]; abel⟩

abbrev lifted {n : ℕ} (s : (Sing base) _⦋n⦌) : C(Δ n,Plane) :=
  (CoverCocycle.lift_simplex cover (QuotientAddGroup.mk'_surjective _) s).choose
theorem projects {n : ℕ} (s : (Sing base) _⦋n⦌) (u : Δ n) : q (lifted s u)=point s u :=
  congrFun (CoverCocycle.lift_simplex cover (QuotientAddGroup.mk'_surjective _) s).choose_spec u

def jump (s : (Sing base) _⦋1⦌) : Grid := level (lifted s (.single 1))-level (lifted s (.single 0))

theorem jump_on_lift (s : (Sing base) _⦋1⦌) (F : C(Δ 1,Plane)) (hF : ∀ t, q (F t)=point s t) :
    jump s=level (F (.single 1))-level (F (.single 0)) := by
  obtain ⟨z,hz⟩ := fiber ((projects s (.single 0)).trans (hF _).symm)
  let G : C(Δ 1,Plane) := F+ContinuousMap.const _ (integerGrid z)
  have agree : q ∘ lifted s=q ∘ G := funext fun t => (projects s t).trans
    ((hF t).symm.trans (project_shift (F t) z).symm)
  have eq := cover.eq_of_comp_eq (lifted s).continuous G.continuous agree (.single 0) hz
  unfold jump; change _=_
  rw [congrFun eq (.single 1),congrFun eq (.single 0)]
  change level (F _+integerGrid z)-level (F _+integerGrid z)=_
  rw [level_shift,level_shift]; abel

theorem closed_jump (s : (Sing base) _⦋2⦌) :
    jump ((Sing base).δ 0 s)-jump ((Sing base).δ 1 s)+jump ((Sing base).δ 2 s)=0 := by
  let F := lifted s
  have side (i : Fin 3) : jump ((Sing base).δ i s)=
      level (F (.single (i.succAbove 1)))-level (F (.single (i.succAbove 0))) := by
    let G := F.comp (⟨StdSimplex.map i.succAbove,StdSimplex.continuous_map _ _⟩ : C(Δ 1,Δ 2))
    simpa [G] using jump_on_lift ((Sing base).δ i s) G (fun t => projects s (StdSimplex.map i.succAbove t))
  rw [side,side,side]
  change (level (F (.single 2))-level (F (.single 1)))-(level (F (.single 2))-level (F (.single 0)))+
    (level (F (.single 1))-level (F (.single 0)))=0
  abel

def coordinate (second : Bool) : Grid →+ ℤ := if second then AddMonoidHom.snd _ _ else AddMonoidHom.fst _ _
def evaluate (second : Bool) : (chains base).X 1 ⟶ coeff :=
  Sigma.desc fun s => coordinate second (jump s) • 𝟙 coeff
@[simp] theorem on_edge (s : (Sing base) _⦋1⦌) (b : Bool) :
    (Sing base).ιChainComplex s ≫ evaluate b=coordinate b (jump s) • 𝟙 coeff :=
  Sigma.ι_comp_desc _ _

private theorem closed (b : Bool) : (chains base).d 2 1 ≫ evaluate b=0 := by
  apply (Sing base).chainComplex_hom_ext; intro s
  rw [←Category.assoc,SSet.ιChainComplex_d,comp_zero]
  change (∑ i : Fin 3,(-1:ℤ)^i.val • (Sing base).ιChainComplex ((Sing base).δ i s)) ≫ _=_
  rw [Fin.sum_univ_three]
  change ((1:ℤ) • _ + (-1:ℤ) • _ + (1:ℤ) • _) ≫ _=_
  simp only [one_zsmul,neg_one_zsmul,Preadditive.add_comp,Preadditive.neg_comp,on_edge,←neg_smul,←add_smul]
  have eq := congrArg (coordinate b) (closed_jump s)
  rw [map_add,map_sub,map_zero,sub_eq_add_neg] at eq
  rw [eq,zero_smul]

def winding (b : Bool) : (chains base).homology 1 ⟶ coeff :=
  (chains base).homologyι 1 ≫ (chains base).descOpcycles' (evaluate b) 2 rfl (closed b)
theorem on_cycles (b : Bool) : (chains base).homologyπ 1 ≫ winding b=(chains base).iCycles 1 ≫ evaluate b := by
  unfold winding HomologicalComplex.descOpcycles'
  rw [←Category.assoc,HomologicalComplex.homology_π_ι,Category.assoc,HomologicalComplex.p_descOpcycles]

def straight (x y : Plane) : Path x y where
  toFun t := x+t.val • (y-x)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp
def straightTheta (d : Dir) := straight standardA (standardB+integerGrid (HexagonCover.generator d))

theorem theta_jump (d : Dir) :
    jump (Drawing.oneSimplex base (theta d))=level standardB+HexagonCover.generator d-level standardA := by
  let F := (straightTheta d).toContinuousMap.comp (↑StdSimplex.homeomorphI : C(Δ 1,unitInterval))
  rw [jump_on_lift _ F (fun _ => rfl)]
  change level (straightTheta d (StdSimplex.homeomorphI _))-level (straightTheta d (StdSimplex.homeomorphI _))=_
  rw [StdSimplex.homeomorphI_single_one,StdSimplex.homeomorphI_single_zero,(straightTheta d).target,(straightTheta d).source,level_shift]

theorem on_theta_difference (b : Bool) (d : Dir) :
    thetaDifference d ≫ evaluate b=coordinate b (HexagonCover.generator d) • 𝟙 coeff := by
  unfold thetaDifference edgeZ; rw [Preadditive.sub_comp,on_edge,on_edge,theta_jump,theta_jump,←sub_smul]
  congr 1
  change coordinate b (_+_-_)-coordinate b (_+0-_) = _
  exact (map_sub _ _ _).symm.trans (congrArg _ (by abel))

theorem on_theta_class (b : Bool) (d : Dir) :
    cycleClass _ (base_closed d) ≫ winding b=coordinate b (HexagonCover.generator d) • 𝟙 coeff := by
  unfold cycleClass; rw [Category.assoc,on_cycles,←Category.assoc,HomologicalComplex.liftCycles_i,on_theta_difference]

end
end Toroidal.TorusWindingZ
