/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CutSquare

/-! Degree checks for the two corners adjacent to the marked W4 web.
The check concerns the undivided rows of the small frame. -/
namespace JFlat.Disk.MarkedInput.CutTests
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint Unbounded.Shell.Joint.Tables
open Standard Standard.Slab Standard.Slab.WebObject
open Cellular.Intrinsic JFlat.Boundary.Restriction
variable {t : Frame} {G : Geometry t.input} {l : Corners t.input}
namespace Oblique
open W4Index
variable {s e : Frame}

def census := [(294,4248,180,0),(14,168,168,0),(8,72,72,0),(7,84,84,0)]

def gapAt (s : Frame) (j n : ℕ) :=
  (List.finRange n).all fun i => (s.v j i.val).degree != -6

def verify (fs : Option (Frame × Frame × Frame)) :=
  match fs with
  | none => false
  | some (t,s,_) => Tables.census t.input.web == census &&
    (Disk.marked.all fun u => u.1 != t.input.web[0]! || u.2) &&
    gapAt s 1 168 && gapAt s 3 84

theorem replay : verify wFrames = true := by native_decide

theorem data (p : wFrames = some (t,s,e)) :
    Tables.census t.input.web = census ∧
    (∀ b, (t.input.web[0]!,b) ∈ Disk.marked → b = true) ∧
    (∀ i : Fin 168, (s.v 1 i.val).degree ≠ -6) ∧
    (∀ i : Fin 84, (s.v 3 i.val).degree ≠ -6) := by
  have h := replay
  rw [p] at h
  simp only [verify,gapAt,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,bne_iff_ne] at h
  refine ⟨h.1.1.1,?_,fun i => h.1.2 i (List.mem_finRange i),fun i => h.2 i (List.mem_finRange i)⟩
  intro b hb
  simpa using h.1.1.2 _ hb

end Oblique

end
end JFlat.Disk.MarkedInput.CutTests
