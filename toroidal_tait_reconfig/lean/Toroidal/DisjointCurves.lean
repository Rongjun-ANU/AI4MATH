import Toroidal.MatchingWinding
import Mathlib.Topology.Instances.AddCircle.Defs

/-! Intersection with the core of a specified two-sided collar, for a
graph cycle disjoint from the core. The cycle can enter the collar. -/
namespace Toroidal.CollarIntersection.Collar
open CategoryTheory Cellular Cellular.Rotation SingularCurves SingularCup Convexity Topology Set
open scoped Simplicial
noncomputable section
private abbrev q := QuotientAddGroup.mk' (Int.castAddHom ℝ).range
private def half : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
variable {B : Type*} [TopologicalSpace B] {S : TopCat.{0}} (C : Collar B S)

def core : Set S := range (fun b : B => C.chart (b,half))

private theorem unit_period : (Int.castAddHom ℝ).range=AddSubgroup.zmultiples (1:ℝ) := by
  ext t
  change (∃ n : ℤ, (n:ℝ)=t) ↔ _
  rw [AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul,mul_one]

private def branchExists (K : AddSubgroup ℝ) : Prop :=
  ∃ L : C(({QuotientAddGroup.mk' K (1/2)}ᶜ : Set (ℝ ⧸ K)),ℝ),
    ∀ z, QuotientAddGroup.mk' K (L z)=z.val

/-- The normal circle admits one continuous real coordinate off its middle value. -/
theorem punctured_lift :
    ∃ L : C(({q (1/2)}ᶜ : Set Circle),ℝ), ∀ z, q (L z)=z.val := by
  change branchExists (Int.castAddHom ℝ).range
  rw [unit_period]; unfold branchExists
  let branch := AddCircle.equivIco (1:ℝ) (1/2:ℝ)
  let U : Set (AddCircle (1:ℝ)) := {(↑(1/2:ℝ) : AddCircle (1:ℝ))}ᶜ
  have cont : Continuous (fun z : U => branch z.val) := continuous_iff_continuousAt.mpr
    (fun z => (AddCircle.continuousAt_equivIco 1 (1/2) (show z.val ≠ ↑(1/2:ℝ) from z.property)).comp continuous_subtype_val.continuousAt)
  refine ⟨⟨fun z => (branch z.val).val,continuous_subtype_val.comp cont⟩,fun _ => ?_⟩
  exact AddCircle.coe_equivIco

/-- The only points that map to the middle value of the normal circle
coordinate are the points of the geometric core of the given collar. -/
theorem normal_half_iff (x : S) : C.normalMap x=q (1/2) ↔ x∈C.core := by
  constructor
  · intro eq
    by_cases hx : x∈range C.chart
    · obtain ⟨⟨b,t⟩,rfl⟩ := hx
      rw [C.on_strip] at eq
      have diff : t.val-1/2∈(Int.castAddHom ℝ).range := (QuotientAddGroup.eq_zero_iff _).1
        (show q (t.val-1/2)=0 by rw [map_sub,eq,sub_self])
      obtain ⟨n,hn⟩ := diff
      change (n:ℝ)=t.val-1/2 at hn
      have lo : (-1:ℝ)<n := by linarith [t.property.1]
      have hi : (n:ℝ)<1 := by linarith [t.property.2]
      have l : (-1:ℤ)<n := by exact_mod_cast lo
      have h : n<(1:ℤ) := by exact_mod_cast hi
      have hz : n=0 := by omega
      rw [hz,Int.cast_zero] at hn
      exact ⟨b,congrArg (fun t => C.chart (b,t)) (Subtype.ext (by change 1/2=t.val; linarith))⟩
    · have zero := C.on_complement x (fun interior => hx (interior_subset interior))
      have mem := (QuotientAddGroup.eq_zero_iff _).1 (eq.symm.trans zero)
      obtain ⟨n,hn⟩ := mem
      change (n:ℝ)=1/2 at hn
      have lo : (0:ℝ)<n := by linarith
      have hi : (n:ℝ)<1 := by linarith
      have l : (0:ℤ)<n := by exact_mod_cast lo
      have h : n<(1:ℤ) := by exact_mod_cast hi
      omega
  · rintro ⟨b,rfl⟩; exact C.on_strip b half

/-- An edge of nonzero weight either lies in the core or misses it. A single
real branch off the core makes the winding an endpoint coboundary. The
coordinate is constant on the core. The sum cancels at every vertex. -/
theorem core_or_disjoint_cycle {V E : Type} [Fintype V] [Fintype E] {M : Rotation V E}
    (pts : V → S)
    (paths : ∀ e, Path (pts (Drawing.graphEnds M e false)) (pts (Drawing.graphEnds M e true)))
    (x : M.cycles) (separation : ∀ e, x.val e≠0 → (∀ t, paths e t∈C.core) ∨ (∀ t, paths e t∉C.core)) :
    IntersectionTrace.functional _ (closed_winding C.normalMap)
      ((Drawing.ofPaths M S pts paths).curveClass x)=0 := by
  classical
  obtain ⟨L,lift⟩ := punctured_lift
  let potential (v : V) : F₂ := if h : C.normalMap (pts v)≠q (1/2) then (⌊L ⟨_,h⟩⌋:F₂) else 0
  let term (p : E × Bool) := x.val p.1 * potential (M.incidence.symm p).1
  have edge (e : E) : x.val e * winding C.normalMap ((Drawing.ofPaths M S pts paths).path e)=
      term (e,false)+term (e,true) := by
    by_cases he : x.val e=0
    · simp [term,he]
    rcases separation e he with included|disjoint
    · have mid (t) := (C.normal_half_iff _).2 (included t)
      have st : C.normalMap (pts (Drawing.graphEnds M e false))=q (1/2) := (paths e).source ▸ mid 0
      have en : C.normalMap (pts (Drawing.graphEnds M e true))=q (1/2) := (paths e).target ▸ mid 1
      have p₀ : potential (Drawing.graphEnds M e false)=0 := dite_eq_right (not_not_intro st)
      have p₁ : potential (Drawing.graphEnds M e true)=0 := dite_eq_right (not_not_intro en)
      have winding₀ : winding C.normalMap ((Drawing.ofPaths M S pts paths).path e)=0 := by
        rw [winding_lift C.normalMap ((Drawing.ofPaths M S pts paths).path e) (ContinuousMap.const _ (1/2))
          (fun z => (mid (StdSimplex.homeomorphI z)).symm)]
        norm_num
      change _=x.val e*potential (Drawing.graphEnds M e false)+x.val e*potential (Drawing.graphEnds M e true)
      rw [winding₀,p₀,p₁,mul_zero,add_zero]
    have miss (t) : C.normalMap (paths e t)≠q (1/2) := fun h => disjoint t ((C.normal_half_iff _).1 h)
    let P : C(unitInterval,({q (1/2)}ᶜ : Set Circle)) :=
      ⟨fun t => ⟨C.normalMap (paths e t),miss t⟩,(C.normalMap.continuous.comp (paths e).continuous).subtype_mk _⟩
    let F := (L.comp P).comp (↑StdSimplex.homeomorphI : C(StdSimplex ℝ (Fin 2),unitInterval))
    have start : C.normalMap (pts (Drawing.graphEnds M e false))≠q (1/2) := (paths e).source ▸ miss 0
    have finish : C.normalMap (pts (Drawing.graphEnds M e true))≠q (1/2) := (paths e).target ▸ miss 1
    have a₀ : F (.single 0)=L ⟨_,start⟩ := by
      change L (P (StdSimplex.homeomorphI _))=_
      rw [StdSimplex.homeomorphI_single_zero]; exact congrArg L (Subtype.ext (congrArg C.normalMap (paths e).source))
    have a₁ : F (.single 1)=L ⟨_,finish⟩ := by
      change L (P (StdSimplex.homeomorphI _))=_
      rw [StdSimplex.homeomorphI_single_one]; exact congrArg L (Subtype.ext (congrArg C.normalMap (paths e).target))
    rw [winding_lift C.normalMap ((Drawing.ofPaths M S pts paths).path e) F (fun t => lift (P (StdSimplex.homeomorphI t))),a₀,a₁,mul_add]
    change _=x.val e*potential (Drawing.graphEnds M e false)+x.val e*potential (Drawing.graphEnds M e true)
    simp only [potential,dite_eq_left start,dite_eq_left finish]
  rw [IntersectionTrace.eval_curve]
  calc
    _ = ∑ e, (term (e,false)+term (e,true)) := Finset.sum_congr rfl (fun e _ => edge e)
    _ = ∑ p : E × Bool, term p := by
      rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]
      apply Finset.sum_congr rfl; intro e _; exact add_comm _ _
    _ = ∑ p : V × Dir, term (M.incidence p) := (Equiv.sum_comp M.incidence term).symm
    _ = ∑ v, (∑ d : Dir, M.slots x v d)*potential v := by
      rw [Fintype.sum_prod_type]
      simp [term,Finset.sum_mul,Cellular.Rotation.slots,Cellular.Rotation.edge]
    _ = 0 := by
      have hz (v : V) : (∑ d : Dir, M.slots x v d)=0 := by
        change (∑ d ∈ ({.flat,.left,.up} : Finset Dir), M.slots x v d)=0
        simpa [Cellular.Rotation.closed,add_assoc] using x.property v
      simp [hz]

/-- A cycle may enter the collar arbitrarily often while missing its core. -/
theorem disjoint_cycle {V E : Type} [Fintype V] [Fintype E] {M : Rotation V E}
    (pts : V → S)
    (paths : ∀ e, Path (pts (Drawing.graphEnds M e false)) (pts (Drawing.graphEnds M e true)))
    (x : M.cycles) (disjoint : ∀ e, x.val e≠0 → ∀ t, paths e t∉C.core) :
    IntersectionTrace.functional _ (closed_winding C.normalMap)
      ((Drawing.ofPaths M S pts paths).curveClass x)=0 :=
  C.core_or_disjoint_cycle pts paths x fun e h => Or.inr (disjoint e h)

/-- For a Kempe switch in an embedded graph, a collar whose core is the
selected component has zero winding on the whole bicolored factor. The
embedding and the switch force the disjointness of the other components. -/
theorem switch_component {V E : Type} [Fintype V] [Fintype E] {M : Rotation V E}
    (pts : V → S)
    (paths : ∀ e, Path (pts (Drawing.graphEnds M e false)) (pts (Drawing.graphEnds M e true)))
    (embedded : IsEmbedding (TopologicalGraph.realize (Drawing.graphEnds M) pts paths))
    (c g : Tait M) (inside : V → Bool) (sw : c.switchOn g .flat .left inside)
    (core_eq : ∀ p, p∈C.core ↔ ∃ e, (c.selectedCycle g inside sw).val e≠0 ∧ p∈range (paths e)) :
    IntersectionTrace.functional _ (closed_winding C.normalMap)
      ((Drawing.ofPaths M S pts paths).curveClass (c.bicolored .up))=0 := by
  apply C.core_or_disjoint_cycle
  intro e used
  have color : c.color e≠.up := by
    intro ce; apply used
    change (if c.color e=.up then (0:F₂) else 1)=0
    rw [ite_eq_left ce]
  have member {f : E} (hf : c.color f≠.up) (b : Bool) :
      inside (Drawing.graphEnds M f b)=inside (Drawing.graphEnds M f false) := by
    cases b with
    | false => rfl
    | true => exact sw.2 f true (by cases t : c.color f <;> simp_all)
  by_cases yes : inside (Drawing.graphEnds M e false)=true
  · left; intro t; apply (core_eq _).2
    refine ⟨e,?_,mem_range_self _⟩
    change (if c.color e=.up then (0:F₂) else if inside (Drawing.graphEnds M e false) then 1 else 0)≠0
    simp [color,yes]
  right; intro t h
  obtain ⟨f,sel,u,eq⟩ := (core_eq _).1 h
  change (if c.color f=.up then (0:F₂) else if inside (Drawing.graphEnds M f false) then 1 else 0)≠0 at sel
  have cf : c.color f≠.up := by intro h; simp [h] at sel
  have yf : inside (Drawing.graphEnds M f false)=true := by
    by_contra hn; simp [cf,hn] at sel
  have different : e≠f := by rintro rfl; exact yes yf
  have ends (i j : Bool) : Drawing.graphEnds M e i≠Drawing.graphEnds M f j := by
    intro h; apply yes
    exact (member color i).symm.trans ((congrArg inside h).trans ((member cf j).trans yf))
  have avoid := TopologicalGraph.disjoint_edges (Drawing.graphEnds M) different ends
  have collide : TopologicalGraph.edge (Drawing.graphEnds M) f u=TopologicalGraph.edge (Drawing.graphEnds M) e t :=
    embedded.injective eq
  exact disjoint_left.mp avoid (mem_range_self _) ⟨u,collide⟩

end
end Toroidal.CollarIntersection.Collar
