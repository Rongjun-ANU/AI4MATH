/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MarkedLaw

/-! Apply the replayed two-point certificate to the actual common
input. The two branches refer to a single diagram, including its maps. -/
namespace JFlat.Disk.MarkedInput.Theory
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary W4Index Family.ClosedLaw
variable {t s e : Frame} {G : Geometry t.input} {T : Testers} {h : Corners t.input}
  (P : Theory G T h) (trace : wFrames = some (t,s,e))

include trace in
theorem x_rank : P.x.law.Rank 180 := by
  have q := P.fx
  rw [← h.x.colors,(w_count trace).a0] at q
  exact q

def raw (p : P.x.law.Rank 180) (r : Rows t 0 180) :=
  inclusion ((P.x.law.fromRank p).free (size_eq r)) (P.x.law.place r (contains h.x r))

def Result (proof : wFrames = some (t,s,e)) : Prop :=
  let M := P.raw (P.x_rank proof) (w_rows proof).1
  let D := P.diagram (Interface.w4 proof).1
  Module.finrank F (degreeMinusOne P.x.law.boundary
      (fun a : ((G.sources T).family G.x h.x.marked).Generator => a.val.degree)) = 19 ∧
    ((M.det = 1 ∧ D.Ordinary wSmall wRanks wHom) ∨
      ((∃ V, Integral.Replaced M V first) ∧ D.Ordinary wDims wGeneric acyclic))

set_option maxRecDepth 3500 in
theorem classify (H : Points.Data t.input (Points.sample t.input)) : P.Result trace := by
  obtain ⟨_,qs,qe⟩ := w_input trace
  obtain ⟨a,l,u,v,i⟩ := t
  obtain ⟨b,m,w,x,j⟩ := s
  obtain ⟨c,n,y,z,k⟩ := e
  change a = b at qs
  change a = c at qe
  subst b c
  let d : Frame := ⟨a,m,w,x,j⟩
  let f : Frame := ⟨a,n,y,z,k⟩
  have card := w_count trace
  obtain ⟨R,S,E⟩ := w_rows trace
  have ok := Interface.w4 trace
  let B := P.x.law.fromRank (P.x_rank trace)
  let family := G.sources T
  let tests := Points.Data.evaluations P.x B H (family.includes G.x h.x.marked) (size_eq R)
  exact W4Index.ordinary P.x.law B R (contains h.x R) trace Points.bits tests.twoPoint
    (family.rail (hw:=h.x.marked)) (family.add (hw:=h.x.marked))
    (stage (t:=d) P ok.2.1 S card.a1 card.a2 card.a3)
    (stage (t:=f) P ok.2.2 E card.a1 card.a2 card.a3) rfl

theorem w4 : P.Result trace := P.classify trace (Points.actual trace)

end
end JFlat.Disk.MarkedInput.Theory

namespace JFlat.Disk.MarkedInput.Laws
noncomputable section
variable {t s e : Frame} {G : Geometry t.input} {T : Testers} {h : Corners t.input}
  (P : Laws G T h)

/-- All four maps are induced by the specified strips. Their ordinary
    dimensions, ranks and homologies use only the closed laws. -/
theorem c30 (trace : cFrame = some t) :
    ((P.theory (P.c_ranks trace)).diagram (Interface.c30 trace)).Ordinary cDims cRanks cHom :=
  (P.theory (P.c_ranks trace)).c30 trace

theorem w4 (trace : wFrames = some (t,s,e)) :
    (P.theory (P.w_ranks trace)).Result trace :=
  (P.theory (P.w_ranks trace)).w4 trace

end
end JFlat.Disk.MarkedInput.Laws
