import Toroidal.IntersectionTrace
import Toroidal.TorusCover
import Mathlib.Algebra.Order.Floor.Ring

namespace Toroidal.CollarIntersection
open CategoryTheory Cellular SingularCurves SingularCup TorusCover Convexity Topology Set
open scoped Simplicial
noncomputable section
private abbrev grid := Int.castAddHom ℝ
private abbrev evenPeriod := (Int.castAddHom F₂).ker
abbrev Circle := ℝ ⧸ grid.range
private abbrev Double := ℝ ⧸ evenPeriod.map grid
private abbrev q := QuotientAddGroup.mk' grid.range
private abbrev doubleQ := QuotientAddGroup.mk' (evenPeriod.map grid)
private abbrev proj := projection grid evenPeriod
private instance : Finite (ℤ ⧸ evenPeriod) :=
  Finite.of_injective _ (QuotientAddGroup.quotientKerEquivRange (Int.castAddHom F₂)).injective
private theorem cover : IsCoveringMap proj := (covering grid evenPeriod Int.isClosedEmbedding_coe_real).1
private theorem onto : Function.Surjective proj := (quotient_map grid evenPeriod).surjective

private theorem shift {x y : ℝ} {n : ℤ} (h : (n:ℝ)=x-y) :
    (⌊x⌋ : F₂)=(⌊y⌋ : F₂)+(n:F₂) := by
  rw [show x=y+(n:ℝ) by linarith,Int.floor_add_intCast,Int.cast_add]

private def label : Double → F₂ := Quotient.lift (fun x : ℝ => (⌊x⌋ : F₂)) (by
  intro x y h
  have hq : doubleQ x=doubleQ y := Quotient.sound h
  have hz : x-y ∈ evenPeriod.map grid := (QuotientAddGroup.eq_zero_iff _).1
    (show doubleQ (x-y)=0 by rw [map_sub,hq,sub_self])
  obtain ⟨n,hn,eq⟩ := hz
  change (n:F₂)=0 at hn
  rw [shift eq,hn,add_zero])

private theorem separate (x y : Double) (h : proj x=proj y) (eq : label x=label y) : x=y := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  change q x=q y at h
  have hz : x-y ∈ grid.range := (QuotientAddGroup.eq_zero_iff _).1
    (show q (x-y)=0 by rw [map_sub,h,sub_self])
  obtain ⟨n,hn⟩ := hz
  change (⌊x⌋ : F₂)=(⌊y⌋ : F₂) at eq
  have par : (n:F₂)=0 := add_left_cancel (show (⌊y⌋:F₂)+(n:F₂)=(⌊y⌋:F₂)+0 by simpa using (shift hn).symm.trans eq)
  apply sub_eq_zero.mp; rw [←map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).2 ⟨n,par,hn⟩

private abbrev base := TopCat.of Circle
private def marker := @CoverCocycle.sheetChange base Double _ proj cover onto label

variable {S : TopCat.{0}}
private abbrev induced (f : C(S,Circle)) := TopCat.toSSet.map (TopCat.ofHom f : S ⟶ base)

/-- Pullback of the mod-two winding cocycle by a circle-valued function. -/
def winding (f : C(S,Circle)) : Cochain S 1 := fun s => marker ((induced f).app _ s)

theorem closed_winding (f : C(S,Circle)) : Closed (winding f) := by
  intro t
  have h := @CoverCocycle.closed_sheetChange base Double _ proj cover onto label separate ((induced f).app _ t)
  have nat (i : Fin 3) : (induced f).app _ ((Sing S).δ i t) =
      (Sing base).δ i ((induced f).app _ t) := ConcreteCategory.congr_hom ((induced f).naturality (SimplexCategory.δ i).op) t
  simpa only [winding,nat,marker] using h

theorem winding_lift (f : C(S,Circle)) (s : (Sing S) _⦋1⦌) (G : C(StdSimplex ℝ (Fin 2),ℝ))
    (h : ∀ t, q (G t)=f (S.toSSetObjEquiv _ s t)) :
    winding f s=(⌊G (.single 0)⌋:F₂)+(⌊G (.single 1)⌋:F₂) := by
  let F : C(StdSimplex ℝ (Fin 2),Double) := (⟨doubleQ,QuotientAddGroup.continuous_mk⟩ : C(ℝ,Double)).comp G
  apply (@CoverCocycle.on_lift base Double _ proj cover onto label separate ((induced f).app _ s) F _)
  exact funext h

/-- A closed bicollar, with its open strip contained in the interior of the image. -/
structure Collar (B : Type*) [TopologicalSpace B] (S : TopCat.{0}) where
  chart : B × unitInterval → S
  embedded : IsClosedEmbedding chart
  inside : ∀ b t, 0<t.val → t.val<1 → chart (b,t)∈interior (range chart)

namespace Collar
variable {B : Type*} [TopologicalSpace B] (C : Collar B S)

private theorem collapse_ends {b : B} {t : unitInterval} (outside : C.chart (b,t)∉interior (range C.chart)) :
    q t.val=0 := by
  by_cases h₀ : 0<t.val
  · have e : t.val=1 := by
      have := fun (ht : t.val<1) => outside (C.inside b t h₀ ht)
      exact le_antisymm t.property.2 (le_of_not_gt this)
    rw [e]; exact (QuotientAddGroup.eq_zero_iff _).2 ⟨1,by norm_num⟩
  · rw [le_antisymm (le_of_not_gt h₀) t.property.1,map_zero]

private def value (x : S) : Circle := by
  classical
  exact if h : x∈range C.chart then q h.choose.2.val else 0

private theorem value_at (b : B) (t : unitInterval) : C.value (C.chart (b,t))=q t.val := by
  classical
  have h := mem_range_self (b,t) (f:=C.chart)
  simp only [value,dite_eq_left h]
  exact congrArg (fun z : B × unitInterval => q z.2.val) (C.embedded.injective h.choose_spec)

private theorem value_off {x : S} (hx : x∉interior (range C.chart)) : C.value x=0 := by
  by_cases h : x∈range C.chart
  · obtain ⟨⟨b,t⟩,rfl⟩ := h
    rw [value_at]; exact C.collapse_ends hx
  · simp [value,h]

/-- The normal coordinate covers the circle once across the collar and is zero outside. -/
def normalMap : C(S,Circle) where
  toFun := C.value
  continuous_toFun := by
    let U := range C.chart
    let V := (interior U)ᶜ
    have hU := C.embedded.isClosed_range
    have hV : IsClosed V := isOpen_interior.isClosed_compl
    have onU : ContinuousOn C.value U := by
      rw [continuousOn_iff_continuous_domRestrict]
      let h := C.embedded.isEmbedding.toHomeomorph
      have eq : U.domRestrict C.value=(fun z : B × unitInterval => q z.2.val) ∘ h.symm := by
        funext x; obtain ⟨z,rfl⟩ := h.surjective x
        change C.value (C.chart z)=q ((h.symm (h z)).2.val)
        rw [h.symm_apply_apply]; exact C.value_at z.1 z.2
      rw [eq]; exact (QuotientAddGroup.continuous_mk.comp (continuous_subtype_val.comp continuous_snd)).comp h.symm.continuous
    have onV : ContinuousOn C.value V := continuousOn_const.congr fun x hx => C.value_off hx
    apply continuousOn_univ.mp
    have all : U∪V=univ := by
      apply eq_univ_of_forall; intro x
      by_cases hx : x∈interior U
      · exact Or.inl (interior_subset hx)
      · exact Or.inr hx
    rw [←all]; exact onU.union_of_isClosed onV hU hV

theorem on_strip (b : B) (t : unitInterval) : C.normalMap (C.chart (b,t))=q t.val := C.value_at b t
theorem on_complement (x : S) (hx : x∉interior (range C.chart)) : C.normalMap x=0 := C.value_off hx

/-- A single transverse normal arc contributes one to the genuine singular cocycle. -/
theorem across (b : B) (s : (Sing S) _⦋1⦌)
    (h : ∀ t, S.toSSetObjEquiv _ s t=C.chart (b,StdSimplex.homeomorphI t)) :
    winding C.normalMap s=1 := by
  let z : C(StdSimplex ℝ (Fin 2),ℝ) := ⟨fun t => (StdSimplex.homeomorphI t).val,by fun_prop⟩
  rw [winding_lift C.normalMap s z (fun t => by rw [h,C.on_strip]; rfl)]
  norm_num [z]

theorem avoids (s : (Sing S) _⦋1⦌)
    (off : ∀ t, S.toSSetObjEquiv _ s t∉interior (range C.chart)) : winding C.normalMap s=0 := by
  rw [winding_lift C.normalMap s (ContinuousMap.const _ 0) (fun t => by
    rw [C.on_complement _ (off t)]; exact map_zero _)]
  norm_num

/-- A normal circle coordinate on a supplied bicollar gives a functional on
the actual ambient singular homology. Only the crossing traces of the selected
physical edges enter its evaluation. -/
theorem signature {V E : Type} [Fintype V] [Fintype E] {M : Rotation V E}
    (D : Drawing M S) (c : Rotation.Tait M)
    (traces : ∀ e, (c.bicolored .left).val e≠0 →
      ∃ F : C(StdSimplex ℝ (Fin 2),ℝ),
        (∀ t, q (F t)=C.normalMap (S.toSSetObjEquiv _ (D.path e) t)) ∧
        (⌊F (.single 0)⌋:F₂)+(⌊F (.single 1)⌋:F₂)=c.crossingEdge e) :
    IntersectionTrace.functional _ (closed_winding C.normalMap) (D.curveClass (c.bicolored .left)) =
      (Fintype.card V / 2 : ℕ)+∑ v, if Ribbon.reverseBit (c.frame v) then 1 else 0 := by
  rw [IntersectionTrace.eval_curve,←c.formula,←c.sum_crossing_edges]
  apply Finset.sum_congr rfl; intro e _
  by_cases zero : (c.bicolored .left).val e=0
  · rw [zero,zero_mul,zero_mul]
  · obtain ⟨F,h,crossing⟩ := traces e zero
    rw [winding_lift _ _ F h,crossing]

end Collar
end
end Toroidal.CollarIntersection
