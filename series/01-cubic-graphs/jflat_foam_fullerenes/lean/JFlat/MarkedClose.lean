/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.GradedCases
import JFlat.ClosedPolynomial

/-! From closed foams to the graded squares. The two inputs at a closed
stack are evenness of the three Euler characteristics and homogeneous
polynomiality. For the disk generators and their closure under sewing
and dots the former follows from the boundary residues. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Family
noncomputable section
open Points
variable {w : Web} {V : View w} (C : Family V)

def EvenSurfaces : Prop :=
  ∀ (a b : C.Generator) (f : C.Coloring a b), 2 ∣ C.chi a b f 0 ∧
    2 ∣ C.chi a b f 1 ∧ 2 ∣ C.chi a b f 2

theorem even_iff : C.EvenSurfaces ↔ ∀ a b, ∀ u ∈ C.observed a b, u.even := by
  constructor
  · intro h a b u hu
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hu
    exact h a b f
  · intro h a b f
    exact h a b _ (C.occurs a b f)

structure ClosedInput : Prop where
  even : C.EvenSurfaces
  poly : C.Polynomiality

def specialize (H : C.ClosedInput) : Expansion C where
  monomials a b := (C.polynomial a b H.poly).choose
  weight a b := (C.polynomial a b H.poly).choose_spec.1
  even := C.even_iff.mp H.even
  value a b p hp := (C.polynomial a b H.poly).choose_spec.2 p
    (hp.elim (fun e => e.symm ▸ parameters.2.2.1) (fun e => e.symm ▸ parameters.2.2.2))

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Family

namespace JFlat.Disk.MarkedInput
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary
variable {a : Input} {t s e : Frame} {T : Testers}

structure AtCorners (G : Geometry a) (T : Testers) (h : Corners a)
    (Q : ∀ {w : Web} {V : View w}, Ordinary.Family V → Prop) : Prop where
  x : Q ((G.sources T).family G.x h.x.marked)
  y : Q ((G.sources T).family G.y h.y.marked)
  z : Q ((G.sources T).family G.z h.z.marked)
  w : Q ((G.sources T).family G.w h.w.marked)

abbrev Closed (G : Geometry a) (T : Testers) (h : Corners a) :=
  AtCorners G T h Family.ClosedInput

abbrev Polynomial (G : Geometry a) (T : Testers) (h : Corners a) :=
  AtCorners G T h Family.Polynomiality

def laws {G : Geometry a} {h : Corners a} (H : Closed G T h) : Laws G T h :=
  ⟨Family.specialize _ H.x,Family.specialize _ H.y,Family.specialize _ H.z,
    Family.specialize _ H.w⟩

variable {G : Geometry t.input} {h : Corners t.input}

theorem of_residues (H : Polynomial G T h) (ok : Compatible T)
    (sq : Parity.squareOK t = true) : Closed G T h := by
  have E := G.parity ok sq
  exact ⟨⟨(Family.even_iff _).mpr E.even,H.x⟩,⟨(Family.even_iff _).mpr E.even,H.y⟩,
    ⟨(Family.even_iff _).mpr E.even,H.z⟩,⟨(Family.even_iff _).mpr E.even,H.w⟩⟩

def ResultC (trace : cFrame = some t) (H : Closed G T (c_corners trace)) : Prop :=
  let P := laws H
  let A := P.theory (P.c_ranks trace)
  let ok := Interface.c30 trace
  (A.diagram ok).Ordinary cDims cRanks cHom ∧ (A.grading ok).ProfileAt cProfile

def ResultW (trace : wFrames = some (t,s,e)) (H : Closed G T (w_corners trace)) : Prop :=
  let P := laws H
  (P.theory (P.w_ranks trace)).GradedResult trace

theorem graded_c30 (trace : cFrame = some t) (H : Closed G T (c_corners trace)) :
    ResultC trace H :=
  let A := (laws H).theory ((laws H).c_ranks trace)
  ⟨A.c30 trace,A.c_profile trace⟩

theorem graded_w4 (trace : wFrames = some (t,s,e)) (H : Closed G T (w_corners trace)) :
    ResultW trace H :=
  ((laws H).theory ((laws H).w_ranks trace)).w_graded trace

def generated : Testers := fun _ => False

theorem generated_ok : Compatible generated := fun _ h => False.elim h

end
end JFlat.Disk.MarkedInput
