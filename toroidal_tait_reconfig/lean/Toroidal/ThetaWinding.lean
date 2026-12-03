import Toroidal.MarkedSkeleton
import Toroidal.MatchingWinding

/-! A nonzero test for Theorem 2.2 using an actual embedded theta graph, two
real torus coordinates, and the singular homology classes of its three edges. -/
namespace Toroidal.ThetaWinding
open CategoryTheory Cellular Cellular.Rotation SingularCurves TorusCover FlatHexagons EmbeddedHoneycomb
open MarkedSkeleton CollarIntersection Dir Convexity Topology
noncomputable section
private abbrev period := (Int.castAddHom ℝ).range
private abbrev q := QuotientAddGroup.mk' period
abbrev S := TopCat.of (Realization (⊤ : AddSubgroup Grid))
private def coordinate (b : Bool) : Plane →+ ℝ := if b then AddMonoidHom.snd ℝ ℝ else AddMonoidHom.fst ℝ ℝ
private def coord (b : Bool) : C(S,Circle) where
  toFun := QuotientAddGroup.lift _ (q.comp (coordinate b)) (by
    rintro z ⟨w,_,rfl⟩
    apply (QuotientAddGroup.eq_zero_iff _).2
    cases b
    · exact ⟨w.1,rfl⟩
    · exact ⟨w.2,rfl⟩)
  continuous_toFun := continuous_quot_lift _ (by
    cases b
    · exact QuotientAddGroup.continuous_mk.comp continuous_fst
    · exact QuotientAddGroup.continuous_mk.comp continuous_snd)

private def theta : Rotation Bool Dir := ⟨Equiv.prodComm _ _⟩
private def paint : Tait theta := ⟨id,fun _ => Equiv.refl _,fun _ _ => rfl⟩
private def D : Drawing theta S := Drawing.ofPaths theta S thetaPt thetaArc
private def bit (b : Bool) (d : Dir) : F₂ := if b then (if d=left then 1 else 0) else (if d=up then 1 else 0)

private theorem edge_value (b : Bool) (d : Dir) : winding (coord b) (D.path d)=bit b d := by
  let L (t : unitInterval) : Plane := standardA+t.val • (standardB+integerGrid (HexagonCover.generator d)-standardA)
  let F : C(StdSimplex ℝ (Fin 2),ℝ) :=
    ⟨fun s => coordinate b (L (StdSimplex.homeomorphI s)),by cases b <;> unfold coordinate L <;> dsimp <;> fun_prop⟩
  apply (winding_lift (coord b) (D.path d) F (fun t => ?_)).trans
  · cases b <;> cases d <;> norm_num [F,L,coordinate,standardA,standardB,integerGrid,HexagonCover.generator,bit] <;> decide
  · change q (coordinate b (L (StdSimplex.homeomorphI t)))=coord b (thetaArc d (StdSimplex.homeomorphI t))
    rw [thetaArc_formula]; rfl

def periodFunctional (b : Bool) : H₁ S ⟶ SingularCurves.R :=
  IntersectionTrace.functional _ (closed_winding (coord b))

/-- The determinant of the two mod-two coordinate winding vectors. -/
def coordinateIntersection : Surface.Pairing (H₁ S) where
  form x y := periodFunctional false x * periodFunctional true y - periodFunctional true x * periodFunctional false y
  addL x y z := by simp only [map_add]; ring
  addR x y z := by simp only [map_add]; ring
  alt x := by ring

private theorem periods (b : Bool) (k : Dir) :
    periodFunctional b (D.curveClass (paint.bicolored k))=∑ d : Dir, (paint.bicolored k).val d * bit b d := by
  unfold periodFunctional; rw [IntersectionTrace.eval_curve]; simp only [edge_value]

/-- Two independent winding vectors yield intersection one, the signature of
the standard theta coloring. Lean also checks that the graph drawing is an embedding. -/
theorem embedded_theta_signature :
    IsEmbedding (TopologicalGraph.realize (Drawing.graphEnds theta) thetaPt thetaArc) ∧
    coordinateIntersection.form (D.curveClass (paint.bicolored left)) (D.curveClass (paint.bicolored flat))=1 ∧
    paint.parity=1 := by
  refine ⟨theta_embeds,?_,by decide⟩
  change periodFunctional false (D.curveClass (paint.bicolored left))*periodFunctional true (D.curveClass (paint.bicolored flat))-
    periodFunctional true (D.curveClass (paint.bicolored left))*periodFunctional false (D.curveClass (paint.bicolored flat))=1
  rw [periods,periods,periods,periods]; decide

/-- An alternating bilinear form supplied solely by its algebraic axioms can
miss the signature even for this embedded graph in a torus. -/
theorem embedding_and_pairing_axioms_insufficient :
    IsEmbedding (TopologicalGraph.realize (Drawing.graphEnds theta) thetaPt thetaArc) ∧
    ∃ ω : Surface.Pairing (H₁ S),
      ω.form (D.curveClass (paint.bicolored left)) (D.curveClass (paint.bicolored flat)) ≠ paint.parity := by
  let zero : Surface.Pairing (H₁ S) :=
    ⟨fun _ _ => 0,by intros; simp,by intros; simp,fun _ => rfl⟩
  exact ⟨theta_embeds,zero,by change (0:F₂)≠paint.parity; rw [embedded_theta_signature.2.2]; decide⟩

private def atEnd (v : Bool) : Equiv.Perm Dir := if v then Equiv.swap left up else 1
private def reorder : Equiv.Perm (Bool × Dir) where
  toFun x := (x.1,atEnd x.1 x.2)
  invFun x := (x.1,(atEnd x.1).symm x.2)
  left_inv := by rintro ⟨v,d⟩; simp
  right_inv := by rintro ⟨v,d⟩; simp
private def flipped : Rotation Bool Dir := ⟨reorder.trans (Equiv.prodComm _ _)⟩
private def flippedPaint : Tait flipped := ⟨id,atEnd,fun _ _ => rfl⟩
private def flippedDrawing : Drawing flipped S := Drawing.ofPaths flipped S thetaPt thetaArc

/-- Keeping the actual embedded torus graph, paths, and coloring while
reversing one stored cyclic order preserves every singular class and its
two-coordinate determinant. It changes the vertex signature. -/
theorem one_reversed_order :
    IsEmbedding (TopologicalGraph.realize (Drawing.graphEnds flipped) thetaPt thetaArc) ∧
    (∀ k, flippedDrawing.curveClass (flippedPaint.bicolored k)=D.curveClass (paint.bicolored k)) ∧
    coordinateIntersection.form (flippedDrawing.curveClass (flippedPaint.bicolored left))
      (flippedDrawing.curveClass (flippedPaint.bicolored flat))=1 ∧ flippedPaint.parity=0 := by
  exact ⟨theta_embeds,fun _ => rfl,embedded_theta_signature.2.1,by decide⟩

end
end Toroidal.ThetaWinding
