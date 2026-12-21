/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnScreen
import JFlat.MarkedStage

/-! Direct realization of the two marked squares. Only the underlying
    web, its four ordered ports and the marked edge enter the geometric
    computation. In particular the W4 strips are shared between all
    three frames. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
open Rays

def verify (a : Input) (j : Nat) :=
  test (scene a j) && joined a j && rails a j

def verifyFour (a : Input) :=
  (List.range 4).all fun j => sighted a.web[j]! && verify a j

noncomputable section
variable {a : Input} {j : Nat}

def strip (v : verify a j = true) (l : sighted a.web[j]! = true)
    (r : sighted a.web[(j+1)%4]! = true) :
    Strip a j (chart _ l) (chart _ r) := by
  obtain ⟨q,h⟩ := Bool.and_eq_true_iff.mp v
  obtain ⟨ok,g⟩ := Bool.and_eq_true_iff.mp q
  refine {
    support := support (scene a j)
    compact := (support_finite _).1
    polyhedral := (support_finite _).2
    bounds := fun _ => support_bounds ok
    regular := regular a j (scene a j)
    subset := fun _ m => m.1
    collar := ?_
    openEdge := ?_
    face := face ok g
    contact := ?_
    meets := meets ok g
    ends := fun e f k => ⟨(crossing ok g e f k).1,(crossing ok g e f k).2.1⟩
    widths := eq_of_beq (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp g).1).1).2
    connected := fun e f k => (crossing ok g e f k).2.2
    only := only ok g }
  · intro o u t ht lt
    cases o
    · exact support_slice (o:=false) ok h l ht lt
    · exact support_slice (o:=true) ok h r ht lt
  · intro o u t ht lt
    cases o
    · exact regular_slice (o:=false) ok h l g ht lt
    · exact regular_slice (o:=true) ok h r g ht lt
  · intro o e he x m y
    cases o
    · exact contact (o:=false) ok h l g he m y
    · exact contact (o:=true) ok h r g he m y

def square (p : verifyFour a = true) : MarkedInput.Geometry a := by
  have atCorner (i : Nat) (h : i < 4) : sighted a.web[i]! = true ∧ verify a i = true :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp p i (List.mem_range.mpr h))
  obtain ⟨x,i⟩ := atCorner 0 (by decide)
  obtain ⟨y,u⟩ := atCorner 1 (by decide)
  obtain ⟨z,s⟩ := atCorner 2 (by decide)
  obtain ⟨w,r⟩ := atCorner 3 (by decide)
  exact ⟨chart _ x,chart _ y,chart _ z,chart _ w,strip i x y,strip u y z,strip s z w,strip r w x⟩

theorem data_only (a : Input) :
    verifyFour ⟨#[],a.web,#[],a.ports,a.mark,#[],#[]⟩ = verifyFour a := by rfl

theorem from_frame {t : Frame} {w : Web} {m : Nat} {d : Quad} {b : Bool}
    (h : t.source w m d b = true) (p : verifyFour (baseInput w m) = true) :
    verifyFour t.input = true := by
  simp only [Frame.source,Bool.and_eq_true,beq_iff_eq] at h
  rw [← data_only t.input,h.1.1.1.1.1]
  rw [baseInput,h.1.1.1.1.2] at p
  exact p

end

theorem eight_movies :
    (verifyFour (baseInput JFlat.c30 15) && verifyFour (baseInput JFlat.w4 4)) = true := by
  native_decide

end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film

namespace JFlat.Disk.MarkedInput
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary.Sewn.Film

def c_geometry {t : Frame} (trace : cFrame = some t) : Geometry t.input := by
  apply Spherical.Fixed.Ordinary.Sewn.Film.square
  obtain ⟨_,g,_⟩ := c30_certificate
  have src := (Bool.and_eq_true_iff.mp four_replay).1
  rw [trace,g] at src
  exact from_frame (Bool.and_eq_true_iff.mp src).1 (Bool.and_eq_true_iff.mp eight_movies).1

def w_geometry {t s e : Frame} (trace : wFrames = some (t,s,e)) : Geometry t.input := by
  apply Spherical.Fixed.Ordinary.Sewn.Film.square
  obtain ⟨_,g,_⟩ := w4_certificate
  have src := (Bool.and_eq_true_iff.mp four_replay).2
  rw [trace,g] at src
  simp only [wPass,Bool.and_eq_true] at src
  rw [(w_input trace).2.1]
  exact from_frame src.1.1.1.2 (Bool.and_eq_true_iff.mp eight_movies).2

end
end JFlat.Disk.MarkedInput
