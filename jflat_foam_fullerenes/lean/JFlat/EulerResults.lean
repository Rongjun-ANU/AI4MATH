/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PageEvaluation

/-! The closed sum uses the Euler integral of each retained subset of
three-space. The internal count field no longer occurs in the external
polynomial identity or in the parity condition. The geometric status
of a chosen class and its permitted colorings is a separate question. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Sewn
variable {a : Input} {G : Geometry a} {D : Body V} {C : Class}

open Sheet.KR Sewn.Film.Boundary

def exponent (S : Sheet) (f : S.Color) (k : ℕ) :=
  Sweep.euler (band f.val (· ≠ k))

def integralSum (S : Sheet) : Frac :=
  let _ := S.enumeration
  ∑ f : S.Color, (S.dots.map fun v => var (f.val (atom v.property))).prod /
    ((var 1 + var 2)^(exponent S f 0 / 2) * (var 0 + var 2)^(exponent S f 1 / 2) *
      (var 0 + var 1)^(exponent S f 2 / 2))

def Formula (S : Sheet) : Prop :=
  (∀ f : S.Color, 2 ∣ exponent S f 0 ∧ 2 ∣ exponent S f 1 ∧ 2 ∣ exponent S f 2) ∧
  ∃ P : Elementary, integralSum S = emb (insertElems P)

variable {S : Sheet}

theorem read_count (e : Evaluated S) (f : S.Color) {k : ℕ} (h : k < 3) :
    exponent S f k = S.chi f k := Sweep.read (e f k h).2

theorem rational_eq (e : Evaluated S) : integralSum S = rational S := by
  simp only [integralSum,rational,read_count e _ (by decide : 0 < 3),
    read_count e _ (by decide : 1 < 3),read_count e _ (by decide : 2 < 3)]

theorem formula_iff (e : Evaluated S) : Formula S ↔ ClosedFormula S := by
  simp only [Formula,ClosedFormula,Sheet.Admissible,rational_eq e,
    read_count e _ (by decide : 0 < 3),read_count e _ (by decide : 1 < 3),
    read_count e _ (by decide : 2 < 3)]

def Computed (F : Family V) :=
  ∀ X Y, let S := F.sheet X Y
    Evaluated S ∧ S.SeamChart ∧ Uniform S ∧ integralSum S = rational S

def Given (F : Family V) := ∀ X Y, Formula (F.sheet X Y)

def Hypothesis (G : Geometry a) (C : Class) (l : Corners a) :=
  AtCorners G (start C) l Given

theorem at_view (g : Realized G) (l : Corners a) (u : ExactCuts G) {b : Bool}
    (m : (w,b) ∈ Disk.marked) (p : ExactCut V) : Computed (family G C V m) := by
  intro X Y
  have i := evaluated g l u PageCount.disk_euler m p X Y
  have r := checked g l m X Y
  exact ⟨i,r.1,r.2.1,rational_eq i⟩

theorem at_corners (g : Realized G) (l : Corners a) (u : ExactCuts G) :
    AtCorners G (start C) l Computed :=
  ⟨at_view g l u l.x.marked u.x,at_view g l u l.y.marked u.y,
   at_view g l u l.z.marked u.z,at_view g l u l.w.marked u.w⟩

theorem use_formula {F : Family V} (i : Computed F) (p : Given F) : InputAt F :=
  fun X Y _ => (formula_iff (i X Y).1).mp (p X Y)

theorem input {l : Corners a} (i : AtCorners G (start C) l Computed)
    (p : Hypothesis G C l) : KR G C l :=
  ⟨use_formula i.x p.x,use_formula i.y p.y,use_formula i.z p.z,use_formula i.w p.w⟩

theorem marked_euler :
    (∃ (t : Frame) (p : cFrame = some t),
      Drawings (c_geometry p) 1 pentagon ∧ Realized (c_geometry p) ∧ Four (c_geometry p) ∧
      ExactCuts (c_geometry p) ∧
      ∀ C : Selection, ∃ i : AtCorners (c_geometry p) (start C.extend) (c_corners p) Computed,
        ∀ h : Hypothesis (c_geometry p) C.extend (c_corners p), First p (input i h)) ∧
    (∃ (t u v : Frame) (p : wFrames = some (t,u,v)),
      Notebook.Matches t.input ∧ Drawings (w_geometry p) 1 Notebook.exterior ∧
      Realized (w_geometry p) ∧ Four (w_geometry p) ∧ ExactCuts (w_geometry p) ∧
      ∀ C : Selection, ∃ i : AtCorners (w_geometry p) (start C.extend) (w_corners p) Computed,
        ∀ h : Hypothesis (w_geometry p) C.extend (w_corners p), Second p (input i h)) := by
  obtain ⟨⟨_,p,d,g,b,e,y⟩,⟨_,_,_,q,n,j,m,k,t,z⟩⟩ := verified_marked
  exact ⟨⟨_,p,d,g,b,e.1,fun C => ⟨at_corners g _ e.1,fun _ => y C _⟩⟩,
    ⟨_,_,_,q,n,j,m,k,t.1,fun C => ⟨at_corners m _ t.1,fun _ => z C _⟩⟩⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
