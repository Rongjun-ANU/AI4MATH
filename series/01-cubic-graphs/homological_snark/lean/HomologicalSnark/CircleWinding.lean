import HomologicalSnark.SingularCycles
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

/-! An integral winding cocycle and its evaluation on mod-two singular homology.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits Convexity
open scoped Simplicial

namespace HomologicalSnark.Singular.Winding

abbrev Circle := AddCircle (1 : ℝ)
noncomputable abbrev circleSpace : TopCat.{0} := TopCat.of Circle
abbrev Simplex (n : Nat) := StdSimplex ℝ (Fin (n+1))

private noncomputable def contract (n : Nat) : C(unitInterval × Simplex n, Simplex n) where
  toFun tx := convexCombPair (R := ℝ) (unitInterval.symm tx.1) tx.1
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (StdSimplex.single 0) tx.2
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
    apply continuous_pi
    intro i
    simp only [Function.comp_def,unitInterval.coe_symm_eq,StdSimplex.weights_convexCombPair,
      Finsupp.coe_add,Finsupp.coe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop

private theorem has_lift (f : C(Simplex n,Circle)) :
    ∃ L : C(Simplex n,ℝ), ∀ t, (L t : Circle) = f t := by
  obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective (f (StdSimplex.single 0))
  let H := f.comp (contract n)
  have start (x : Simplex n) : H (0,x) = ((ContinuousMap.const _ v) x : Circle) := by
    simpa [H,contract] using hv.symm
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let L := cov.liftHomotopy H (.const _ v) start
  refine ⟨L.comp ((ContinuousMap.const _ (1 : unitInterval)).prodMk (.id _)),fun t => ?_⟩
  have h := congrFun (cov.liftHomotopy_lifts H (.const _ v) start) (1,t)
  simpa [L,H,contract,Function.comp_def] using h

noncomputable def simplexMap {X : TopCat.{0}} (s : (Sing X) _⦋n⦌) : C(Simplex n,X) :=
  X.toSSetObjEquiv _ s

private noncomputable def liftMap (s : (Sing circleSpace) _⦋n⦌) := (has_lift (simplexMap s)).choose
private theorem projects (s : (Sing circleSpace) _⦋n⦌) (t : Simplex n) :
    (liftMap s t : Circle) = simplexMap s t := (has_lift _).choose_spec t

/-- The jump in the integer part of a lift. On a loop based at zero this is
the usual winding number. -/
noncomputable def winding (s : (Sing circleSpace) _⦋1⦌) : ℤ :=
  ⌊liftMap s (StdSimplex.single 1)⌋ - ⌊liftMap s (StdSimplex.single 0)⌋

theorem winding_eq (s : (Sing circleSpace) _⦋1⦌) (L : C(Simplex 1,ℝ))
    (h : ∀ t, (L t : Circle) = simplexMap s t) :
    winding s = ⌊L (StdSimplex.single 1)⌋ - ⌊L (StdSimplex.single 0)⌋ := by
  let diff (t : Simplex 1) := liftMap s t - L t
  have zero (t : Simplex 1) : (diff t : Circle) = 0 := by
    dsimp only [diff]
    rw [AddCircle.coe_sub,projects,h,sub_self]
  let v : Simplex 1 := StdSimplex.single 0
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp (zero v)
  have shift (t) : liftMap s t = L t + (k : ℝ) := by
    have same := (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp
      (g := diff) ((liftMap s).continuous.sub L.continuous)
      (fun a b => (zero a).trans (zero b).symm) t v
    simp only [zsmul_eq_mul,mul_one] at hk
    exact sub_eq_iff_eq_add'.mp (same.trans hk.symm)
  simp only [winding,shift,Int.floor_add_intCast]
  abel

private noncomputable def faceMap (i : Fin (n+2)) : C(Simplex n, Simplex (n+1)) :=
  ⟨StdSimplex.map i.succAbove,StdSimplex.continuous_map _ _⟩

private theorem face_eval (i : Fin (n+2)) (s : (Sing circleSpace) _⦋n+1⦌) (t : Simplex n) :
    simplexMap ((Sing circleSpace).δ i s) t = simplexMap s (faceMap i t) := rfl

/-- Signed sum on every singular triangle, using one lift on the entire triangle. -/
theorem winding_cocycle (s : (Sing circleSpace) _⦋2⦌) :
    winding ((Sing circleSpace).δ 0 s) - winding ((Sing circleSpace).δ 1 s) +
      winding ((Sing circleSpace).δ 2 s) = 0 := by
  have side (i : Fin 3) := winding_eq ((Sing circleSpace).δ i s) ((liftMap s).comp (faceMap i))
    (fun t => (projects s _).trans (face_eval i s t).symm)
  simp only [ContinuousMap.comp_apply,faceMap,ContinuousMap.coe_mk,StdSimplex.map_single] at side
  rw [side 0,side 1,side 2]
  change (_ - _) - (_ - _) + (_ - _) = (0 : ℤ)
  dsimp [Fin.succAbove]
  abel

private noncomputable def cochain : (chains circleSpace).X 1 ⟶ coeff :=
  Sigma.desc fun s : (Sing circleSpace) _⦋1⦌ => winding s • 𝟙 coeff

private theorem generator (s : (Sing circleSpace) _⦋1⦌) :
    (Sing circleSpace).ιChainComplex s ≫ cochain = winding s • 𝟙 coeff := Sigma.ι_comp_desc ..

private theorem closed : (chains circleSpace).d 2 1 ≫ cochain = 0 := by
  apply SSet.chainComplex_hom_ext
  intro t
  rw [← Category.assoc,SSet.ιChainComplex_d,Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp,generator,comp_zero]
  rw [Fin.sum_univ_three]
  have h := congrArg (fun d : ℤ => d • (𝟙 coeff)) (winding_cocycle t)
  simpa [sub_eq_add_neg,add_zsmul,add_assoc] using h

/-- The winding number reduced modulo two evaluates an actual singular homology class. -/
noncomputable def onHomology : H₁ circleSpace ⟶ coeff :=
  (chains circleSpace).homologyι 1 ≫
    (chains circleSpace).descOpcycles cochain 2 (ChainComplex.prev ℕ 1) closed

theorem onHomology_class (c : coeff ⟶ (chains circleSpace).X 1) (hc) :
    onHomology (singularClass circleSpace c hc) = (c ≫ cochain) (1 : F₂) := by
  let lift := (chains circleSpace).liftCycles c 0 (ChainComplex.next_nat_succ 0) hc
  change ((lift ≫ (chains circleSpace).homologyπ 1) ≫ onHomology) (1 : F₂) = _
  apply congrArg (fun g : coeff ⟶ coeff => g (1 : F₂))
  let K := chains circleSpace
  let d := K.descOpcycles cochain 2 (ChainComplex.prev ℕ 1) closed
  have mid : K.homologyπ 1 ≫ K.homologyι 1 ≫ d = K.iCycles 1 ≫ cochain :=
    (Category.assoc ..).symm.trans <| (congrArg (fun a => a ≫ d) (K.homology_π_ι 1)).trans <|
      (Category.assoc ..).trans <| congrArg (K.iCycles 1 ≫ ·) (K.p_descOpcycles cochain 2 _ closed)
  exact (Category.assoc lift (K.homologyπ 1) _).trans <| (congrArg (lift ≫ ·) mid).trans <|
    (Category.assoc ..).symm.trans (congrArg (· ≫ cochain) (K.liftCycles_i c 0 _ hc))

/-- Integer sum of the prescribed edge winding numbers on a selected edge set. -/
def weightSum (w : Fin m → ℤ) (z : BitVec m) : ℤ :=
  ∑ e : Fin m, if z.getLsbD e.val then w e else 0

theorem onHomology_edges {E : Type} [Fintype E] (s : E → (Sing circleSpace) _⦋1⦌) (a : E → Bool)
    (c : coeff ⟶ (chains circleSpace).X 1) (hc)
    (eq : c = ∑ e, if a e then (Sing circleSpace).ιChainComplex (s e) else 0) :
    onHomology (singularClass circleSpace c hc) = ((∑ e, if a e then winding (s e) else 0 : ℤ) : F₂) := by
  rw [onHomology_class,eq,Preadditive.sum_comp]
  have term (e : E) :
      (if a e then (Sing circleSpace).ιChainComplex (s e) else 0) ≫ cochain =
        (if a e then winding (s e) else (0 : ℤ)) • 𝟙 coeff := by
    cases a e <;> simp [generator]
  simp only [term,← Finset.sum_smul]
  change (∑ e, if a e then winding (s e) else 0 : ℤ) • (1 : F₂) = _
  simp [zsmul_eq_mul]

theorem onHomology_factor {G : Presentation m} {I : Incidence G} (P : Drawing I circleSpace)
    (z : G.Cycle) : onHomology (factorClass P z) = (weightSum (fun e => winding (P.edge e)) z.val : F₂) :=
  onHomology_edges P.edge _ _ _ (edgeChain_eq_sum P z.val)

end HomologicalSnark.Singular.Winding
