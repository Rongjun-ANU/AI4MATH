/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CorrespondenceCycles
import JFlat.GradedCases

/-! Compare two four-periodic presentations on generators. Neither
a choice of basis nor an assumption of finite dimension is needed. -/
namespace JFlat.Disk.MarkedInput
noncomputable section
open Correspondence

variable {D E : Diagram} {A : Grading D} {B : Grading E}

structure Presents (A : Grading D) (B : Grading E) where
  x : Correspondence D.L0 E.L0
  y : Correspondence D.L1 E.L1
  z : Correspondence D.K0 E.K0
  w : Correspondence D.K1 E.K1
  xwt : x.Graded A.x B.x
  ywt : y.Graded A.y B.y
  zwt : z.Graded A.z B.z
  wwt : w.Graded A.w B.w
  ih : x.Matches y D.a E.a
  unzip : y.Matches z D.b E.b
  saddle : z.Matches w D.c E.c
  zip : w.Matches x D.d E.d

/-- The three conclusions of the marked C30 square. -/
def CConclusion (B : Grading E) :=
  E.Ordinary cDims cRanks cHom ∧ B.ProfileAt cProfile ∧
    quotientDim E.d.induced E.a.induced ≠ quotientDim E.b.induced E.c.induced

/-- Only the first corner and its incident ranks can vary between
the two outcomes. The vanishing statements hold in either case. -/
def WConclusion (B : Grading E) :=
  Module.finrank F (B.x.piece (-1)) = 19 ∧ B.NoZero ∧
  ((E.Ordinary wSmall wRanks wHom ∧ B.ProfileAt wProfile) ∨
    E.Ordinary wDims wGeneric acyclic) ∧
  (Module.finrank F E.L0.State = 178 ∨ Module.finrank F E.L0.State = 180) ∧
  quotientDim E.d.induced E.a.induced = 0 ∧ quotientDim E.b.induced E.c.induced = 0

namespace Presents
variable (P : Presents A B)
include P

theorem ordinary {n r h : Quad} (v : D.Ordinary n r h) : E.Ordinary n r h :=
  ⟨corner P.zip P.ih v.1,corner P.ih P.unzip v.2.1,corner P.unzip P.saddle v.2.2.1,
    corner P.saddle P.zip v.2.2.2⟩

theorem profile {p : Profile} (v : A.ProfileAt p) : B.ProfileAt p :=
  ⟨graded_cycles P.zip P.ih P.xwt v.1,graded_cycles P.ih P.unzip P.ywt v.2.1,
    graded_cycles P.unzip P.saddle P.zwt v.2.2.1,graded_cycles P.saddle P.zip P.wwt v.2.2.2⟩

theorem c30 (v : D.Ordinary cDims cRanks cHom) (t : A.ProfileAt cProfile) :
    CConclusion B := by
  have q := P.ordinary v
  refine ⟨q,P.profile t,?_⟩
  rw [q.1.2.2.2.2,q.2.2.1.2.2.2.2]
  decide

theorem w4 (d : Module.finrank F (A.x.piece (-1)) = 19) (t : A.NoZero)
    (v : (D.Ordinary wSmall wRanks wHom ∧ A.ProfileAt wProfile) ∨
          D.Ordinary wDims wGeneric acyclic) : WConclusion B := by
  refine ⟨(P.x.dimension P.xwt _).trans d,exact_at P.saddle P.zip P.wwt t,?_⟩
  rcases v with ⟨e,s⟩ | e
  · have q := P.ordinary e
    exact ⟨.inl ⟨q,P.profile s⟩,.inl q.1.1,q.1.2.2.2.2,q.2.2.1.2.2.2.2⟩
  · have q := P.ordinary e
    exact ⟨.inr q,.inr q.1.1,q.1.2.2.2.2,q.2.2.1.2.2.2.2⟩

end Presents
end
end JFlat.Disk.MarkedInput
