import Toroidal.SingularPaths
import Mathlib.Topology.Homotopy.Lifting

namespace Toroidal.CoverCocycle
open SingularCurves SingularCup Cellular CategoryTheory Convexity
open scoped Simplicial
noncomputable section
variable {S : TopCat.{0}} {T : Type} [TopologicalSpace T] {p : T → S}
private abbrev Δ (n : ℕ) := StdSimplex ℝ (Fin (n+1))

/-- Shrinking a standard singular simplex to its zeroth vertex. -/
private def radial (n : ℕ) : C(unitInterval × Δ n, Δ n) where
  toFun z := convexCombPair (R:=ℝ) (unitInterval.symm z.1) z.1
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (.single 0) z.2
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
    unfold Function.comp
    apply continuous_pi; intro i
    simp only [unitInterval.coe_symm_eq,StdSimplex.weights_convexCombPair,Finsupp.coe_add,
      Finsupp.coe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop

theorem lift_simplex (hp : IsCoveringMap p) (sur : Function.Surjective p) {n : ℕ}
    (s : (Sing S) _⦋n⦌) : ∃ F : C(Δ n,T), p ∘ F=S.toSSetObjEquiv _ s := by
  let f := S.toSSetObjEquiv _ s
  let H := f.comp (radial n)
  obtain ⟨e,he⟩ := sur (f (.single 0))
  have h₀ : ∀ x, H (0,x)=p ((ContinuousMap.const (Δ n) e) x) := by
    intro x; simpa [H,radial] using he.symm
  let L := hp.liftHomotopy H _ h₀
  let F := L.comp ((ContinuousMap.const (Δ n) 1).prodMk (ContinuousMap.id _))
  refine ⟨F,funext fun x => ?_⟩
  have h := congrFun (hp.liftHomotopy_lifts H _ h₀) (1,x)
  simpa [F,L,H,radial,Function.comp_def] using h

/-- Two lifts of a path in a double cover give the same sheet change even if
different arbitrary names for the two sheets have been chosen at every point. -/
private theorem ends {A : Type} [TopologicalSpace A] [PreconnectedSpace A]
    (hp : IsCoveringMap p) (label : T → F₂) (sep : ∀ e f, p e=p f → label e=label f → e=f)
    (F G : C(A,T)) (h : p ∘ F=p ∘ G) (x y : A) :
    label (F x)+label (F y)=label (G x)+label (G y) := by
  by_cases hx : F x=G x
  · have eq := hp.eq_of_comp_eq F.continuous G.continuous h x hx
    rw [hx,congrFun eq y]
  · have diff (z : A) : label (F z)≠label (G z) := by
      intro eq; exact hx (congrFun (hp.eq_of_comp_eq F.continuous G.continuous h z
        (sep _ _ (congrFun h z) eq)) x)
    exact (show ∀ a b c d : F₂, a≠c → b≠d → a+b=c+d by decide) _ _ _ _ (diff x) (diff y)

def sheetChange (hp : IsCoveringMap p) (sur : Function.Surjective p) (label : T → F₂) : Cochain S 1 :=
  fun s => let F := (lift_simplex hp sur s).choose
           label (F (.single 0))+label (F (.single 1))

theorem on_lift (hp : IsCoveringMap p) (sur : Function.Surjective p) (label : T → F₂)
    (sep : ∀ e f, p e=p f → label e=label f → e=f) (s : (Sing S) _⦋1⦌)
    (F : C(Δ 1,T)) (hF : p ∘ F=S.toSSetObjEquiv _ s) :
    sheetChange hp sur label s=label (F (.single 0))+label (F (.single 1)) :=
  ends hp label sep _ F ((lift_simplex hp sur s).choose_spec.trans hF.symm) _ _

/-- Homotopy lifting on the *whole triangle* proves the singular cocycle identity. -/
theorem closed_sheetChange (hp : IsCoveringMap p) (sur : Function.Surjective p) (label : T → F₂)
    (sep : ∀ e f, p e=p f → label e=label f → e=f) : Closed (sheetChange hp sur label) := by
  intro s
  obtain ⟨F,hF⟩ := lift_simplex hp sur s
  have side (i : Fin 3) : sheetChange hp sur label ((Sing S).δ i s)=
      label (F (.single (i.succAbove 0)))+label (F (.single (i.succAbove 1))) := by
    let G := F.comp (⟨StdSimplex.map i.succAbove,StdSimplex.continuous_map _ _⟩ : C(Δ 1,Δ 2))
    have lifts : p ∘ G = S.toSSetObjEquiv _ ((Sing S).δ i s) := by
      funext x; exact congrFun hF (StdSimplex.map i.succAbove x)
    simpa [G] using on_lift hp sur label sep _ G lifts
  rw [side,side,side]
  change (label (F (.single 1))+label (F (.single 2))) -
    (label (F (.single 0))+label (F (.single 2))) +
    (label (F (.single 0))+label (F (.single 1)))=0
  exact (show ∀ x y z : F₂, (y+z)-(x+z)+(x+y)=0 by decide) _ _ _

end
end Toroidal.CoverCocycle
