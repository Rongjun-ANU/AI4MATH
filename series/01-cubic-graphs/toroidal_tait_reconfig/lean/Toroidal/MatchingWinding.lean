import Toroidal.GraphHomology
import Toroidal.CollarIntersection

/-! The winding calculation for a resolved shared matching edge, including
leading and trailing arcs outside a collar. All computations use the actual
singular mod-two class. -/
namespace Toroidal.MatchingWinding
open CategoryTheory Cellular Cellular.Rotation SingularCurves SingularCup CollarIntersection
open Convexity MatchingDisks Topology Set
open scoped Simplicial
noncomputable section
private abbrev quotientMap := QuotientAddGroup.mk' (Int.castAddHom ℝ).range
variable {S : TopCat.{0}}

/-- The transverse coordinate for the second strand of a matching rectangle.
It is constant beyond both sides of the normal strip. -/
def normal (u v : Bool) (p : ℝ × ℝ) : ℝ :=
  max 0 (min 1 ((p.2-(otherStrand u v p.1).2+1)/2))

theorem normal_winding (u v : Bool) (f : C(S,Circle)) (s : (Sing S) _⦋1⦌)
    (chart : ∀ z, f (S.toSSetObjEquiv _ s z)=quotientMap (normal u v (strand u v (StdSimplex.homeomorphI z).val))) :
    winding f s=(if u=v then 1 else 0) := by
  let F : C(StdSimplex ℝ (Fin 2),ℝ) := ⟨fun z => normal u v (strand u v (StdSimplex.homeomorphI z).val),by
    unfold normal strand otherStrand; fun_prop⟩
  rw [winding_lift f s F (fun z => (chart z).symm)]
  cases u <;> cases v <;> norm_num [F,normal,strand,otherStrand,MatchingDisks.height] <;> decide

private def bitHeight (b : Bool) : ℝ := if b then 1 else 0
private theorem bit_zero (b : Bool) : quotientMap (bitHeight b)=0 := by
  cases b
  · exact map_zero _
  · exact (QuotientAddGroup.eq_zero_iff _).2 ⟨1,by simp [bitHeight]⟩

/-- The collar's horizontal coordinate can vary arbitrarily. A path may
cross in either direction, return to its starting side, and have exterior
pieces of any length before and after the visit. -/
theorem collar_visit {B : Type*} [TopologicalSpace B] (C : Collar B S)
    {x y z w : S} (before : Path x y) (middle : Path y z) (after : Path z w)
    (left right : Bool) (depth : C(unitInterval,unitInterval))
    (start : (depth 0).val=bitHeight left) (finish : (depth 1).val=bitHeight right)
    (within : ∀ t, ∃ b, middle t=C.chart (b,depth t))
    (outside₀ : ∀ t, before t∉interior (range C.chart))
    (outside₁ : ∀ t, after t∉interior (range C.chart)) :
    winding C.normalMap (Drawing.oneSimplex S ((before.trans middle).trans after))=
      (if left=right then 0 else 1) := by
  let D : Path (bitHeight left) (bitHeight right) :=
    ⟨⟨fun t => (depth t).val,continuous_subtype_val.comp depth.continuous⟩,start,finish⟩
  let A := ((Path.refl (bitHeight left)).trans D).trans (Path.refl (bitHeight right))
  let F := A.toContinuousMap.comp (↑StdSimplex.homeomorphI : C(StdSimplex ℝ (Fin 2),unitInterval))
  have image (t : unitInterval) : quotientMap (A t)=C.normalMap (((before.trans middle).trans after) t) := by
    change quotientMap (((_ : Path _ _).trans _) t)=C.normalMap (((_ : Path _ _).trans _) t)
    rw [Path.trans_apply,Path.trans_apply]; split_ifs with ht
    · rw [Path.trans_apply,Path.trans_apply]; split_ifs with h
      · exact (bit_zero left).trans (C.on_complement _ (outside₀ _)).symm
      · obtain ⟨b,hb⟩ := within _
        rw [hb,C.on_strip]; rfl
    · exact (bit_zero right).trans (C.on_complement _ (outside₁ _)).symm
  rw [winding_lift C.normalMap (Drawing.oneSimplex S ((before.trans middle).trans after)) F
    (fun t => image (StdSimplex.homeomorphI t))]
  have a₀ : F (.single 0)=bitHeight left := by change A (StdSimplex.homeomorphI _) = _; rw [StdSimplex.homeomorphI_single_zero,A.source]
  have a₁ : F (.single 1)=bitHeight right := by change A (StdSimplex.homeomorphI _) = _; rw [StdSimplex.homeomorphI_single_one,A.target]
  rw [a₀,a₁]; cases left <;> cases right <;> norm_num [bitHeight] <;> decide

/-- The local normal coordinates compute the functional on the *original*
edge classes when their replacements lie in the given disks. -/
theorem resolved_signature {V E : Type} [Fintype V] [Fintype E] {M : Rotation V E}
    (c : Tait M) (p : V → S)
    (P Q : ∀ e, Path (p (Drawing.graphEnds M e false)) (p (Drawing.graphEnds M e true)))
    (detours : ∀ e, P e=Q e ∨ ∃ U : Set S, IsSimplyConnected U ∧ (∀ t, P e t∈U) ∧ (∀ t, Q e t∈U))
    (f : C(S,Circle))
    (chart : ∀ e, (c.bicolored .left).val e≠0 → c.color e=.up →
      let u := Ribbon.reverseBit (c.frame (Drawing.graphEnds M e false))
      let v := Ribbon.reverseBit (c.frame (Drawing.graphEnds M e true))
      ∀ t : unitInterval, f (Q e t)=quotientMap (normal u v (strand u v t.val)))
    (outside : ∀ e, (c.bicolored .left).val e≠0 → c.color e≠.up → ∀ t : unitInterval, f (Q e t)=0) :
    IntersectionTrace.functional _ (closed_winding f) ((Drawing.ofPaths M S p P).curveClass (c.bicolored .left)) =
      (Fintype.card V / 2 : ℕ)+∑ v, if Ribbon.reverseBit (c.frame v) then 1 else 0 := by
  rw [Drawing.reroute_in_disks p P Q detours,IntersectionTrace.eval_curve,←c.formula,←c.sum_crossing_edges]
  apply Finset.sum_congr rfl; intro e _
  by_cases skip : (c.bicolored .left).val e=0
  · rw [skip,zero_mul,zero_mul]
  by_cases shared : c.color e=.up
  · let u := Ribbon.reverseBit (c.frame (Drawing.graphEnds M e false))
    let v := Ribbon.reverseBit (c.frame (Drawing.graphEnds M e true))
    have val := normal_winding u v f ((Drawing.ofPaths M S p Q).path e) (fun z => chart e skip shared (StdSimplex.homeomorphI z))
    have eq : Ribbon.alternating (Ribbon.exits u v)=(decide (u=v)) := by cases u <;> cases v <;> decide
    change _*winding f _=_*c.crossingEdge e
    rw [val]; unfold Tait.crossingEdge; rw [ite_eq_left shared]
    change _*_= _*(if Ribbon.alternating (Ribbon.exits u v) then 1 else 0)
    rw [eq]; simp
  · have val := winding_lift f ((Drawing.ofPaths M S p Q).path e) (ContinuousMap.const _ 0)
      (fun z => (map_zero _).trans (outside e skip shared (StdSimplex.homeomorphI z)).symm)
    simp only [ContinuousMap.const_apply,Int.floor_zero,Int.cast_zero,add_zero] at val
    change _*winding f _=_*c.crossingEdge e
    rw [val]; simp [Tait.crossingEdge,shared]

end
end Toroidal.MatchingWinding
