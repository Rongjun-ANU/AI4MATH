import Toroidal.CupIntersection
import Toroidal.FactorIntersection

/-! Identify the Poincaré dual of the actual bicolored graph chain on a
surface class represented by a collar band and triangles off the factor.
Edge directions need not give an orientation of the factor. -/
namespace Toroidal.GraphBand
open CategoryTheory Limits Cellular Cellular.Rotation SingularCurves SingularCup
open CollarIntersection CupIntersection FactorIntersection Set Convexity
open scoped Simplicial
noncomputable section
private abbrev I := unitInterval
variable {S : TopCat.{0}} {B : Type} [TopologicalSpace B] (C : Collar B S)

private theorem core_in_range : C.core ⊆ range C.chart := by
  rintro _ ⟨b, rfl⟩; exact ⟨(b, CollarDuality.center), rfl⟩

private def base : C(C.core,B) where
  toFun x := (C.embedded.isEmbedding.toHomeomorph.symm ⟨x.val, core_in_range C x.property⟩).1
  continuous_toFun := continuous_fst.comp (C.embedded.isEmbedding.toHomeomorph.symm.continuous.comp
    (continuous_subtype_val.subtype_mk fun x : C.core => core_in_range C x.property))

private theorem base_center (x : C.core) : C.chart (base C x, CollarDuality.center) = x.val := by
  obtain ⟨x,b,rfl⟩ := x
  let h := C.embedded.isEmbedding.toHomeomorph
  have eq := h.symm_apply_apply (b, CollarDuality.center)
  change C.chart ((h.symm (h (b, CollarDuality.center))).1, CollarDuality.center) = _
  rw [eq]
  rfl

private def layer (q : C(I,B)) (s : I) : C(I,S) :=
  ⟨fun t => C.chart (q t,s), C.embedded.continuous.comp (q.continuous.prodMk continuous_const)⟩

private def transverse (b : B) : C(I,S) :=
  ⟨fun t => C.chart (b,Icc.convexComb CollarDuality.center 1 t),
    C.embedded.continuous.comp (continuous_const.prodMk (by fun_prop))⟩

private theorem level_difference (q : C(I,B)) (β : Cochain S 1) (hb : Closed β) :
    β (CollarDuality.edge (layer C q 1)) - β (CollarDuality.edge (layer C q CollarDuality.center)) =
    β (CollarDuality.edge (transverse C (q 1))) - β (CollarDuality.edge (transverse C (q 0))) := by
  let F : C(I×I,S) := ⟨fun z => C.chart (q z.1, Icc.convexComb CollarDuality.center 1 z.2),
    C.embedded.continuous.comp (by fun_prop)⟩
  simpa only [F, layer, transverse, ContinuousMap.coe_mk, Icc.convexComb_one, Icc.convexComb_zero]
    using CollarDuality.square_boundary β hb F

variable {V E : Type} [Fintype V] [Fintype E] {M : Rotation V E}
variable (c : Tait M) (pt : V → S)
  (P : ∀ e : E, Path (pt (Drawing.graphEnds M e false)) (pt (Drawing.graphEnds M e true)))
abbrev FactorEdge (c : Tait M) := {e : E // c.color e ≠ .flat}

def Carries := ∀ x, x ∈ C.core ↔ ∃ e, c.color e ≠ .flat ∧ x ∈ range (P e)
variable (core : Carries C c pt P)

/-- The lift uses the entire original edge with its prescribed parametrization. -/
def edgeBase (e : FactorEdge c) : C(I,B) :=
  (base C).comp ⟨fun t => ⟨P e.1 t, (core _).2 ⟨e.1, e.2, t, rfl⟩⟩,
    (P e.1).continuous.subtype_mk _⟩

omit [Fintype V] [Fintype E] in
private theorem actual_center (e : FactorEdge c) :
    layer C (edgeBase C c pt P core e) CollarDuality.center = (P e.1).toContinuousMap := by
  ext t; exact base_center C _

omit [Fintype V] in
private theorem factor_sum (f : E → F₂) : (∑ e : FactorEdge c, f e.val) =
    ∑ e, (c.bicolored .flat).val e * f e := by
  classical
  rw [← Finset.sum_subtype (p := fun e => c.color e ≠ .flat)
    (Finset.univ.filter fun e => c.color e ≠ .flat) (fun e => by simp) f, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  change (if c.color e ≠ .flat then f e else 0) = (if c.color e = .flat then 0 else 1) * f e
  by_cases h : c.color e = .flat <;> simp [h]

private theorem endpoint_balance (z : M.cycles) (w : V → F₂) :
    (∑ e, z.val e * (w (Drawing.graphEnds M e true) - w (Drawing.graphEnds M e false))) = 0 := by
  let g (p : E×Bool) := z.val p.1 * w (Drawing.graphEnds M p.1 p.2)
  have zero (v : V) : (∑ d : Dir, M.slots z v d) = 0 := by
    change (∑ d ∈ ({.flat,.left,.up} : Finset Dir), M.slots z v d) = 0
    simpa [Cellular.Rotation.closed, add_assoc] using z.property v
  calc
    _ = ∑ p : E×Bool, g p := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, g, show ∀ a b : F₂, a-b=a+b by decide, mul_add, add_comm]
    _ = ∑ p : V×Dir, g (M.incidence p) := (Equiv.sum_comp M.incidence g).symm
    _ = ∑ v, (∑ d : Dir, M.slots z v d) * w v := by
      rw [Fintype.sum_prod_type]
      simp [g, Drawing.graphEnds, slots, Cellular.Rotation.edge, Finset.sum_mul]
    _ = 0 := by simp [zero]

private theorem upper_sum (β : Cochain S 1) (hb : Closed β) :
    (∑ e : FactorEdge c, β (CollarDuality.edge (layer C (edgeBase C c pt P core e) 1))) =
      IntersectionTrace.functional β hb ((Drawing.ofPaths M S pt P).curveClass (c.bicolored .flat)) := by
  classical
  let w (x : S) := if hx : x ∈ C.core then β (CollarDuality.edge (transverse C (base C ⟨x,hx⟩))) else 0
  have at_edge (e : FactorEdge c) (t : I) :
      β (CollarDuality.edge (transverse C (edgeBase C c pt P core e t))) = w (P e.val t) := by
    simp only [w, dite_eq_left ((core _).2 ⟨e.val, e.property, t, rfl⟩)]; rfl
  have diff (e : FactorEdge c) := level_difference C (edgeBase C c pt P core e) β hb
  simp only [actual_center, at_edge, Path.source, Path.target] at diff
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun e _ => diff e)
  rw [factor_sum c (fun e => w (pt (Drawing.graphEnds M e true)) - w (pt (Drawing.graphEnds M e false)))] at sum
  have balance := endpoint_balance (c.bicolored .flat) (w ∘ pt)
  simp only [Function.comp_apply] at balance
  rw [balance] at sum
  rw [Finset.sum_sub_distrib, sub_eq_zero] at sum
  rw [sum, IntersectionTrace.eval_curve]
  exact factor_sum c (fun e => β (CollarDuality.edge (P e).toContinuousMap))

def bandChain {n : ℕ} (outside : Fin n → (Sing S) _⦋2⦌) : R ⟶ (K S).X 2 :=
  (∑ e : FactorEdge c, CollarDuality.rectangle C (edgeBase C c pt P core e)) +
    ∑ j, (Sing S).ιChainComplex (outside j)

/-- A condition on a homology class, independent of all cup products and
crossing numbers. The cycle may be replaced by any homologous cycle. -/
def Represents (F : (K S).homology 2) : Prop :=
  ∃ (n : ℕ) (outside : Fin n → (Sing S) _⦋2⦌)
    (_ : ∀ j t, S.toSSetObjEquiv _ (outside j) t ∉ C.core)
    (closed : bandChain C c pt P core outside ≫ (K S).d 2 1 = 0),
    ((K S).liftCycles' (bandChain C c pt P core outside) 1 rfl closed ≫ (K S).homologyπ 2) (1 : F₂) = F

/-- The graph's own second bicolored class has the normal cochain as
its cup dual for every two-class represented by the indicated band. -/
theorem dual_factor {F : (K S).homology 2} (rep : Represents C c pt P core F) :
    ∃ (τ : Cochain S 1) (ht : Closed τ),
      IntersectionTrace.functional τ ht = IntersectionTrace.functional _ (closed_winding C.normalMap) ∧
      DualTo F ((Drawing.ofPaths M S pt P).curveClass (c.bicolored .flat)) τ ht := by
  obtain ⟨n, outside, miss, cycle, rfl⟩ := rep
  obtain ⟨τ, ht, off, normal, same⟩ := RelativeIntersection.normalized_cocycle C
  refine ⟨τ, ht, same, fun β hb => ?_⟩
  have extZero (i : Fin n) : aw τ β (outside i) = 0 := by
    unfold aw; rw [off _ (fun t => miss i (StdSimplex.map (2 : Fin 3).succAbove t)), zero_mul]
  have compute :
      ((K S).liftCycles' (bandChain C c pt P core outside) 1 rfl cycle ≫ (K S).homologyπ 2) ≫
        homologyCup τ β ht hb =
      (∑ e : FactorEdge c, β (CollarDuality.edge (layer C (edgeBase C c pt P core e) 1))) • 𝟙 R := by
    unfold homologyCup
    rw [Category.assoc, ← Category.assoc ((K S).homologyπ 2), HomologicalComplex.homology_π_ι]
    simp only [HomologicalComplex.descOpcycles', HomologicalComplex.liftCycles', ← Category.assoc,
      HomologicalComplex.liftCycles_i]
    rw [Category.assoc, HomologicalComplex.p_descOpcycles]
    simp only [bandChain, Preadditive.add_comp, Preadditive.sum_comp,
      CollarDuality.rectangle_cup C _ τ β off normal, simplex_evaluate, extZero, zero_smul,
      Finset.sum_const_zero, add_zero, Finset.sum_smul, layer]
  exact (congrArg (fun f : R ⟶ R => f (1 : F₂)) compute).trans
    (by simpa using upper_sum C c pt P core β hb)

/-- The absolute signature of Theorem 2.2 for the original pair of graph
classes, with the surface class specified by a geometric band representative. -/
theorem signature (mark : Marking C c pt P) {F : (K S).homology 2} (rep : Represents C c pt P mark.core F)
    (emb : Topology.IsEmbedding (TopologicalGraph.realize (Drawing.graphEnds M) pt P)) :
    IntersectionValue F ((Drawing.ofPaths M S pt P).curveClass (c.bicolored .left))
      ((Drawing.ofPaths M S pt P).curveClass (c.bicolored .flat))
      ((Fintype.card V / 2 : ℕ) + ∑ v, if Ribbon.reverseBit (c.frame v) then 1 else 0) := by
  obtain ⟨τ, ht, same, dual⟩ := dual_factor C c pt P mark.core rep
  refine ⟨τ, ht, dual, ?_⟩
  rw [same]
  exact (marked_parity C c pt P emb mark).trans c.formula

end
end Toroidal.GraphBand
