import Toroidal.SingularCup
import Toroidal.SwitchCurves
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

namespace Toroidal.SingularCurves.Drawing
open CategoryTheory Cellular Cellular.Rotation Convexity
open scoped Simplicial
noncomputable section
variable {V E : Type} (M : Rotation V E) (S : TopCat.{0})

def oneSimplex {x y : S} (p : Path x y) : (Sing S) _⦋1⦌ :=
  (S.toSSetObjEquiv _).symm (p.toContinuousMap.comp (↑StdSimplex.homeomorphI))

theorem endpoint {x y : S} (p : Path x y) (i : Fin 2) :
    (Sing S).δ i (oneSimplex S p) =
      TopCat.toSSetObj₀Equiv.symm (if i=0 then y else x) := by
  apply TopCat.toSSetObj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  change S.toSSetObjEquiv _ ((Sing S).δ i (oneSimplex S p)) default = _
  rw [TopCat.toSSetObjEquiv_δ_apply, Subsingleton.elim (default : StdSimplex ℝ (Fin 1)) (StdSimplex.single 0),
    StdSimplex.map_single]
  unfold oneSimplex
  rw [Equiv.apply_symm_apply]
  fin_cases i
  · change p (StdSimplex.homeomorphI (StdSimplex.single 1)) = y
    rw [StdSimplex.homeomorphI_single_one,p.target]
  · change p (StdSimplex.homeomorphI (StdSimplex.single 0)) = x
    rw [StdSimplex.homeomorphI_single_zero,p.source]

/-- Direct construction from the actual vertex points and the parametrized
continuous edge paths, including loops or parallel edges. -/
def ofPaths (pt : V → S) (arc : ∀ e : E,
    Path (pt (M.incidence.symm (e,false)).1) (pt (M.incidence.symm (e,true)).1)) : Drawing M S where
  vertex v := TopCat.toSSetObj₀Equiv.symm (pt v)
  path e := oneSimplex S (arc e)
  finish e := by simpa using endpoint S (arc e) 0
  start e := by simpa using endpoint S (arc e) 1

variable {M S} [Fintype V] [Fintype E] (D : Drawing M S)

/-- The symmetry argument of line 116 on the actual singular edge classes. -/
theorem singular_symmetry (ω : Surface.Pairing (H₁ S)) (c : Tait M) :
    ω.form (D.curveClass (c.bicolored .left)) (D.curveClass (c.bicolored .flat)) =
      ω.form (D.curveClass (c.bicolored .left)) (D.curveClass (c.bicolored .up)) ∧
    ω.form (D.curveClass (c.bicolored .left)) (D.curveClass (c.bicolored .flat)) =
      ω.form (D.curveClass (c.bicolored .flat)) (D.curveClass (c.bicolored .up)) := by
  rw [← D.three_singular_classes c]
  exact ω.pair_independent _ _

/-- The two switched chains give the asserted sums in actual singular homology. -/
theorem singular_switch (c g : Tait M) (inside : V → Bool) (sw : c.switchOn g .flat .left inside)
    (d : Dir) (hd : d≠.up) : D.curveClass (g.bicolored d) =
      D.curveClass (c.bicolored d)+D.curveClass (c.selectedCycle g inside sw) := by
  rw [c.switch_chain g inside sw d hd,D.curveClass_add]

end
end Toroidal.SingularCurves.Drawing

namespace Toroidal.SingularCup.FlagDrawing
open CategoryTheory SingularCurves Cellular Cellular.Rotation Dir
open scoped Simplicial
noncomputable section
variable {V E I G : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype G]
  {M : Rotation V E} {A : Rotation (V ⊕ I) G} {S : TopCat.{0}}

/-- The singular cup evaluator of the flag cycle equals the signature whenever
the two singular cocycles restrict on flags to the two specified edge cochains. -/
theorem singular_signature (D : FlagDrawing A S) (J : Carrier M A) (c : Tait M)
    (α β : Cochain S 1) (ha : Closed α) (hb : Closed β)
    (hα : ∀ v d b, α ((Sing S).δ 2 (D.triangle ((v,d),b))) =
      cornerMid (A.slots (J.extend (c.bicolored left)) v) d (A.incidence (v,d)).2 b)
    (hβ : ∀ v d b, β ((Sing S).δ 0 (D.triangle ((v,d),b))) =
      midCenter (A.slots (J.extend (c.bicolored flat)) v) d (A.incidence (v,d)).2) :
    D.orientationCycle ≫ homologyCup α β ha hb =
      ((Fintype.card V/2 : ℕ)+∑ v, if Ribbon.reverseBit (c.frame v) then 1 else 0 : F₂) • 𝟙 R := by
  rw [D.geometric_evaluation _ _ α β ha hb hα hβ,J.ambient_cup_formula]

end
end Toroidal.SingularCup.FlagDrawing
