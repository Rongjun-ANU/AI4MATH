import Toroidal.DisjointCurves

/-! A relative singular one-cocycle for the core of an actual two-sided
collar. It vanishes on every singular edge in the complement and evaluates
to one on each normal fibre. Its absolute functional is the normal winding. -/
namespace Toroidal.RelativeIntersection
open CategoryTheory Limits Cellular SingularCurves SingularCup CollarIntersection Convexity Topology Set
open scoped Simplicial
noncomputable section
variable {S : TopCat.{0}}

private def adjust (α : Cochain S 1) (v : Cochain S 0) : Cochain S 1 :=
  fun s => α s+v ((Sing S).δ 0 s)-v ((Sing S).δ 1 s)

private theorem closed_adjust (α : Cochain S 1) (ha : Closed α) (v : Cochain S 0) :
    Closed (adjust α v) := by
  intro s
  have a : (Sing S).δ 0 ((Sing S).δ 0 s)=(Sing S).δ 0 ((Sing S).δ 1 s) :=
    (Sing S).δ_comp_δ_self_apply (i:=(0:Fin 2)) s
  have b : (Sing S).δ 0 ((Sing S).δ 2 s)=(Sing S).δ 1 ((Sing S).δ 0 s) :=
    (Sing S).δ_comp_δ_apply (i:=(0:Fin 2)) (j:=(1:Fin 2)) (by decide) s
  have c : (Sing S).δ 1 ((Sing S).δ 1 s)=(Sing S).δ 1 ((Sing S).δ 2 s) :=
    (Sing S).δ_comp_δ_self_apply (i:=(1:Fin 2)) s
  unfold adjust; rw [a,b,c]
  linear_combination ha s

private theorem evaluate_adjust (α : Cochain S 1) (v : Cochain S 0) :
    evaluate (adjust α v)=evaluate α+(K S).d 1 0 ≫ evaluate v := by
  apply (Sing S).chainComplex_hom_ext; intro s
  rw [Preadditive.comp_add,←Category.assoc,SSet.ιChainComplex_d]
  change _=_+(∑ i : Fin 2,(-1:ℤ)^i.val • (Sing S).ιChainComplex ((Sing S).δ i s)) ≫ _
  rw [Fin.sum_univ_two]
  simp only [one_zsmul,Fin.val_zero,pow_zero,Fin.val_one,pow_one,neg_one_zsmul,Preadditive.add_comp,
    Preadditive.neg_comp,simplex_evaluate,←neg_smul,←add_smul]
  congr 1
  unfold adjust; abel

private theorem on_cycles (α : Cochain S 1) (ha : Closed α) :
    (K S).homologyπ 1 ≫ IntersectionTrace.functional α ha=(K S).iCycles 1 ≫ evaluate α := by
  unfold IntersectionTrace.functional HomologicalComplex.descOpcycles'
  change (K S).homologyπ 1 ≫ ((K S).homologyι 1 ≫ (K S).descOpcycles _ _ _ _) = _
  rw [←Category.assoc,HomologicalComplex.homology_π_ι,Category.assoc,HomologicalComplex.p_descOpcycles]

private theorem same_homology (α : Cochain S 1) (ha : Closed α) (v : Cochain S 0) :
    IntersectionTrace.functional _ (closed_adjust α ha v)=IntersectionTrace.functional α ha := by
  apply (cancel_epi ((K S).homologyπ 1)).mp
  rw [on_cycles,on_cycles,evaluate_adjust,Preadditive.comp_add,←Category.assoc,HomologicalComplex.iCycles_d,
    zero_comp,add_zero]

private theorem endpoint {s : (Sing S) _⦋1⦌} (i : Fin 2) :
    TopCat.toSSetObj₀Equiv ((Sing S).δ i s)=S.toSSetObjEquiv _ s (.single (i.succAbove 0)) := by
  change S.toSSetObjEquiv _ ((Sing S).δ i s) default=_
  rw [TopCat.toSSetObjEquiv_δ_apply,Subsingleton.elim (default : StdSimplex ℝ (Fin 1)) (StdSimplex.single 0),StdSimplex.map_single]

/-- A difference given by a potential at the two endpoints vanishes on
every absolute singular homology class. -/
theorem functional_eq_of_endpoint_difference (α β : Cochain S 1) (ha : Closed α) (hb : Closed β)
    (v : S → F₂) (ends : ∀ s, α s-β s =
      v (S.toSSetObjEquiv _ s (.single 1))-v (S.toSSetObjEquiv _ s (.single 0))) :
    IntersectionTrace.functional α ha=IntersectionTrace.functional β hb := by
  let p : Cochain S 0 := fun s => v (TopCat.toSSetObj₀Equiv s)
  have eq : α = adjust β p := by
    funext s
    simp only [adjust,p,endpoint]
    change α s=β s+v (S.toSSetObjEquiv _ s (.single 1))-v (S.toSSetObjEquiv _ s (.single 0))
    linear_combination ends s
  subst α
  exact same_homology β hb p

variable {B : Type*} [TopologicalSpace B] (C : Collar B S)
private abbrev q := QuotientAddGroup.mk' (Int.castAddHom ℝ).range

/-- A closed relative singular cochain with its normal-fibre normalization.
The equality of functionals holds on the full singular homology of the
ambient space, with no restriction to cycles supported on a graph. -/
theorem normalized_cocycle :
    ∃ (τ : Cochain S 1) (closed : Closed τ),
      (∀ s, (∀ t, S.toSSetObjEquiv _ s t∉C.core) → τ s=0) ∧
      (∀ b s, (∀ t, S.toSSetObjEquiv _ s t=C.chart (b,StdSimplex.homeomorphI t)) → τ s=1) ∧
      IntersectionTrace.functional τ closed=IntersectionTrace.functional _ (closed_winding C.normalMap) := by
  classical
  obtain ⟨L,lift⟩ := Collar.punctured_lift
  let value (x : Circle) : F₂ := if h : x≠q (1/2) then (⌊L ⟨_,h⟩⌋:F₂) else 0
  let v : Cochain S 0 := fun s => value (C.normalMap (TopCat.toSSetObj₀Equiv s))
  let τ := adjust (winding C.normalMap) v
  have ends (s : (Sing S) _⦋1⦌) : τ s=winding C.normalMap s+
      value (C.normalMap (S.toSSetObjEquiv _ s (.single 1)))-
      value (C.normalMap (S.toSSetObjEquiv _ s (.single 0))) := by
    unfold τ adjust v; rw [endpoint,endpoint]; rfl
  refine ⟨τ,closed_adjust _ (closed_winding _) v,?_,?_,same_homology _ _ v⟩
  · intro s disjoint
    let F := C.normalMap.comp (S.toSSetObjEquiv _ s)
    have miss (t) : F t≠q (1/2) := fun h => disjoint t ((C.normal_half_iff _).1 h)
    let P : C(StdSimplex ℝ (Fin 2),({q (1/2)}ᶜ : Set Circle)) := ⟨fun t => ⟨F t,miss t⟩,F.continuous.subtype_mk _⟩
    rw [ends,winding_lift C.normalMap s (L.comp P) (fun t => lift (P t))]
    change (⌊L (P (.single 0))⌋:F₂)+(⌊L (P (.single 1))⌋:F₂)+value (F (.single 1))-value (F (.single 0))=0
    simp only [value,dite_eq_left (miss _)]
    exact (show ∀ a b : F₂, a+b+b-a=0 by decide) _ _
  · intro b s fiber
    rw [ends,C.across b s fiber,fiber,fiber,StdSimplex.homeomorphI_single_one,StdSimplex.homeomorphI_single_zero,
      C.on_strip,C.on_strip]
    have one : q 1=0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨1,by norm_num⟩
    change 1+value (q 1)-value (q 0)=1
    rw [one,map_zero]; abel

end
end Toroidal.RelativeIntersection
