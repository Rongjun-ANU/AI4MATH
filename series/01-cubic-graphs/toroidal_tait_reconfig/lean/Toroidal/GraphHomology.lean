import Toroidal.TopologicalGraph
import Toroidal.SingularPaths
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-! The classes of the drawn curves are images of classes on the realized
multigraph. A deformation specified on vertices and edges preserves these
actual ambient singular homology classes. -/
namespace Toroidal.SingularCurves.Drawing
open CategoryTheory Cellular Cellular.Rotation TopologicalGraph
open scoped Simplicial
noncomputable section
variable {V E : Type} {M : Rotation V E} {S T : TopCat.{0}}

def graphEnds (M : Rotation V E) (e : E) (s : Bool) : V := (M.incidence.symm (e,s)).1
abbrev graphSpace (M : Rotation V E) := TopCat.of (Space (graphEnds M))

variable [Fintype V] [Fintype E]

def intrinsic (M : Rotation V E) : Drawing M (graphSpace M) :=
  ofPaths M _ (TopologicalGraph.vertex (graphEnds M)) (arc (graphEnds M))

def push (D : Drawing M S) (f : S ⟶ T) : Drawing M T where
  vertex v := (TopCat.toSSet.map f).app _ (D.vertex v)
  path e := (TopCat.toSSet.map f).app _ (D.path e)
  finish e := by rw [← SSet.δ_naturality_apply,D.finish]
  start e := by rw [← SSet.δ_naturality_apply,D.start]

theorem natural_class (D : Drawing M S) (f : S ⟶ T) (x : M.cycles) :
    (D.push f).classMap x = D.classMap x ≫
      HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map f) R) 1 := by
  let F := SSet.chainComplexMap (TopCat.toSSet.map f) R
  have chains : D.chain x ≫ F.f 1=(D.push f).chain x := by
    simp [chain,Preadditive.sum_comp,Linear.smul_comp,F,SSet.ι_chainComplexMap_f,push]
  unfold classMap
  rw [Category.assoc,HomologicalComplex.homologyπ_naturality,← Category.assoc]
  congr 1
  apply (cancel_mono ((K T).iCycles 1)).mp
  simp only [Category.assoc,HomologicalComplex.cyclesMap_i,HomologicalComplex.liftCycles_i,
    HomologicalComplex.liftCycles_i_assoc]
  exact chains.symm

omit [Fintype V] [Fintype E] in
theorem realize_drawing (pt : V → S)
    (paths : ∀ e, Path (pt (graphEnds M e false)) (pt (graphEnds M e true))) :
    (intrinsic M).push (TopCat.ofHom (realize (graphEnds M) pt paths)) = ofPaths M S pt paths := by
  rfl

/-- The equality is in singular homology of the actual ambient space. The
homotopy can move the vertices along with the edges. -/
theorem homotopic_images (D : Drawing M S) {f g : S ⟶ T} (H : TopCat.Homotopy f g)
    (x : M.cycles) : (D.push f).curveClass x=(D.push g).curveClass x := by
  apply congrArg (fun h : R ⟶ H₁ T => h (1 : F₂))
  rw [natural_class,natural_class]
  exact congrArg (fun h => D.classMap x ≫ h) (H.congr_homologyMap_singularChainComplexFunctor R 1)

/-- A compatible family of edge squares interpolates between the two given
drawings. This derives equality for every cycle from the local deformation. -/
theorem deformation_classes (p q : V → S)
    (P : ∀ e, Path (p (graphEnds M e false)) (p (graphEnds M e true)))
    (Q : ∀ e, Path (q (graphEnds M e false)) (q (graphEnds M e true)))
    (track : V → C(unitInterval,S)) (sweep : E → C(unitInterval × unitInterval,S))
    (left : ∀ e t, sweep e (0,t)=track (graphEnds M e false) t)
    (right : ∀ e t, sweep e (1,t)=track (graphEnds M e true) t)
    (v₀ : ∀ v, track v 0=p v) (v₁ : ∀ v, track v 1=q v)
    (e₀ : ∀ e u, sweep e (u,0)=P e u) (e₁ : ∀ e u, sweep e (u,1)=Q e u)
    (x : M.cycles) : (ofPaths M S p P).curveClass x=(ofPaths M S q Q).curveClass x := by
  let ends := graphEnds M
  let f := TopCat.ofHom (realize ends p P)
  let g := TopCat.ofHom (realize ends q Q)
  let H : TopCat.Homotopy f g :=
    { toContinuousMap := deformation ends track sweep left right
      map_zero_left := by
        intro w; induction w using Quotient.inductionOn with
        | _ w => rcases w with ⟨v,⟨⟩⟩|⟨e,u⟩
                 · exact v₀ v
                 · exact e₀ e u
      map_one_left := by
        intro w; induction w using Quotient.inductionOn with
        | _ w => rcases w with ⟨v,⟨⟩⟩|⟨e,u⟩
                 · exact v₁ v
                 · exact e₁ e u }
  exact homotopic_images (intrinsic M) H x

/-- Fixed-endpoint replacements inside a simply connected part of the actual
ambient space preserve every cycle class, even with a different disk per edge. -/
theorem reroute_in_disks (p : V → S)
    (P Q : ∀ e, Path (p (graphEnds M e false)) (p (graphEnds M e true)))
    (localData : ∀ e, P e=Q e ∨ ∃ U : Set S, IsSimplyConnected U ∧
      (∀ t, P e t∈U) ∧ (∀ t, Q e t∈U)) (x : M.cycles) :
    (ofPaths M S p P).curveClass x=(ofPaths M S p Q).curveClass x := by
  classical
  have hom (e : E) : (P e).Homotopic (Q e) := by
    rcases localData e with eq|⟨U,hU,hP,hQ⟩
    · rw [eq]
    let a : U := ⟨p (graphEnds M e false),(P e).source ▸ hP 0⟩
    let b : U := ⟨p (graphEnds M e true),(P e).target ▸ hP 1⟩
    let restrict (T : Path (p (graphEnds M e false)) (p (graphEnds M e true)))
        (hT : ∀ t,T t∈U) : Path a b :=
      ⟨⟨fun t => ⟨T t,hT t⟩,T.continuous.subtype_mk _⟩,Subtype.ext T.source,Subtype.ext T.target⟩
    let := hU.simplyConnectedSpace
    exact (SimplyConnectedSpace.paths_homotopic (restrict _ hP) (restrict _ hQ)).map
      (⟨Subtype.val,continuous_subtype_val⟩ : C(U,S))
  let F (e : E) := (hom e).some
  apply deformation_classes p p P Q (fun v => ContinuousMap.const _ (p v))
    (fun e => (F e).toHomotopy.toContinuousMap.comp ⟨Prod.swap,continuous_swap⟩)
  · exact fun e t => (F e).source t
  · exact fun e t => (F e).target t
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact fun e u => (F e).toHomotopy.map_zero_left u
  · exact fun e u => (F e).toHomotopy.map_one_left u

end
end Toroidal.SingularCurves.Drawing
