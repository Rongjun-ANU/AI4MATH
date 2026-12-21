/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SourceExact
import JFlat.GeometricChain
import JFlat.PLClasses
import JFlat.GeometricResults
import JFlat.DirectionLink

/-! The diagram and its zero composites precede any use of the
closed-foam theorem. The W4 degree calculation has a separate input
at L₀ only. The whole-square inputs give the graded conclusions. -/
namespace JFlat.Disk.MarkedInput
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn.Film.Boundary
open Cellular

def OnSource {t u v : Frame} (p : wFrames = some (t,u,v)) :=
  let G := w_geometry p
  ∀ S, AtCorner G G.x S → Checked S → Sheet.KR.ClosedFormula S

theorem source_law {t u v : Frame} (p : wFrames = some (t,u,v)) (H : OnSource p) :
    Foam.FormulaAt (w_geometry p) (w_geometry p).x := by
  intro X Y e _
  have a : AtCorner (w_geometry p) (w_geometry p).x (X.sheet Y e) := ⟨X,Y,e,rfl⟩
  exact H _ a (coverage (w_realized p) (w_corners p) _ (.inl a))

def SourceResult {t u v : Frame} (p : wFrames = some (t,u,v)) :=
  WordBlocks p ∧ ∀ H : OnSource p,
    WPoints p ∧ Sharp p ∧ SourceBasis p (source_law p H) ∧
    Module.finrank F ((sourceDegree p (source_law p H)).piece (-1)) = 19

theorem source_result {t u v : Frame} (p : wFrames = some (t,u,v))
    (w : WordBlocks p) : SourceResult p := by
  refine ⟨w,fun h => ?_⟩
  obtain ⟨d,b,r⟩ := source_exact p (source_law p h) w
  exact ⟨ordinary_points p (source_law p h),r,b,d⟩

def foamGrading {t : Frame} {G : Geometry t.input} (g : Realized G) (c : Corners t.input)
    (ok : Interface.allFour t = true) (H : Cellular.ClosedInput G) : Grading (physical G c ok) :=
  grading g c ok (use_closed (coverage g c) H)

def SewnComplex {t : Frame} (G : Geometry t.input) (c : Corners t.input)
    (ok : Interface.allFour t = true) :=
  Coverage G ∧ RegisteredDrawings G ∧ ClassLaws G ∧ LocalModels G ∧
    Cuts G c ok ∧ Cellular.Complex (physical G c ok)

theorem marked_foams :
    (∃ (t : Frame) (p : cFrame = some t),
      let G := c_geometry p
      let c := c_corners p
      let i := Interface.c30 p
      Drawings G 1 pentagon ∧ Realized G ∧ SewnComplex G c i ∧
      ∀ H : Cellular.ClosedInput G, CConclusion (foamGrading (c_realized p) c i H)) ∧
    (∃ (t u v : Frame) (p : wFrames = some (t,u,v)),
      let G := w_geometry p
      let c := w_corners p
      let i := (Interface.w4 p).1
      Notebook.Matches t.input ∧ Drawings G 1 Notebook.exterior ∧ Realized G ∧
      SewnComplex G c i ∧ SourceResult p ∧
      ∀ H : Cellular.ClosedInput G, WConclusion (foamGrading (w_realized p) c i H)) := by
  obtain ⟨⟨t,p,a,b,g,h⟩,⟨u,v,w,q,d,e,f,k,l⟩⟩ := geometric_squares
  exact ⟨⟨t,p,a,b,⟨g,register_drawings _,class_laws _,local_models _,cuts _ _ _,complex _ _ _⟩,h⟩,
    ⟨u,v,w,q,d,e,f,⟨k,register_drawings _,class_laws _,local_models _,cuts _ _ _,complex _ _ _⟩,source_result q (word_blocks q),fun H => (l H).2.2⟩⟩

end
end JFlat.Disk.MarkedInput
