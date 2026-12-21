/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PageCollar

/-! The comparison of Euler counts is separate from the closed
evaluation input. The latter gives the two conclusions on the
generator quotients. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Sewn
variable {a : Input} {G : Geometry a} {D : Body V} {C : Class}

open Film Film.Boundary Extension
open PL (xy atLevel)
variable {c : Paint} {k : ℕ} {b : Bool} {e : Expression}

def PageFormula : Prop :=
  ∀ {w : Web} {b : Bool} {e : Expression} (P : Supported w b e)
    (u : Supported.Index e) (V : View w) {c : Paint} (F : (P.exhibit V u).Color c)
    (k : ℕ), k < 3 → Value (pages (P.alignment u) V F.property.1.choose k)
      (Retain.pageEuler (P.atlas u).grid F.property.1.choose k)

theorem disks_of_pages (p : PageFormula) : Disks := by
  intro w b e P u V c F k hk
  let D := P.exhibit V u
  have a : D.Collared := fun s z lo hi => (disk_chart P V u).collar z s lo.le hi
  refine attach_lid F (P.traced V u) a (section_data P V c k).1 (lid_trace P V D) ?_
  have eq : D.squeeze 1 '' D.retained F k = pages (P.alignment u) V F.property.1.choose k := by
    rw [pages,← (P.alignment u).retained_pages V (P.rim_ok u) u.val.dots F k,image_image]
    exact image_congr fun x hx => D.end_map (D.contained F k hx)
  rw [base,← D.retract a F k,eq]
  exact p P u V F k hk

def SurfaceAt (F : Family V) := ∀ X Y, Evaluated (F.sheet X Y)

def Evaluations (G : Geometry a) (l : Corners a) :=
  ExactCuts G ∧ ∀ (C : Class), PageFormula → AtCorners G (start C) l SurfaceAt

theorem conclusions (g : Realized G) (l : Corners a) (cut : ExactCuts G) : Evaluations G l :=
  ⟨cut,fun _ d => ⟨evaluated g l cut (disks_of_pages d) l.x.marked cut.x,
    evaluated g l cut (disks_of_pages d) l.y.marked cut.y,
    evaluated g l cut (disks_of_pages d) l.z.marked cut.z,
    evaluated g l cut (disks_of_pages d) l.w.marked cut.w⟩⟩

theorem verified_marked :
    (∃ (t : Frame) (p : cFrame = some t),
      Drawings (c_geometry p) 1 pentagon ∧ Realized (c_geometry p) ∧ Four (c_geometry p) ∧
      Evaluations (c_geometry p) (c_corners p) ∧
      ∀ (C : Selection) (H : KR (c_geometry p) C.extend (c_corners p)), First p H) ∧
    (∃ (t u v : Frame) (p : wFrames = some (t,u,v)),
      Notebook.Matches t.input ∧ Drawings (w_geometry p) 1 Notebook.exterior ∧
      Realized (w_geometry p) ∧ Four (w_geometry p) ∧ Evaluations (w_geometry p) (w_corners p) ∧
      ∀ (C : Selection) (H : KR (w_geometry p) C.extend (w_corners p)), Second p H) := by
  obtain ⟨⟨_,p,d,g,b,y⟩,⟨_,_,_,q,n,j,m,k,z⟩⟩ := marked_representatives
  exact ⟨⟨_,p,d,g,b,conclusions g (c_corners p) (film_cuts _ g (c_corners p) d),y⟩,
    ⟨_,_,_,q,n,j,m,k,conclusions m (w_corners q) (film_cuts _ m (w_corners q) j),z⟩⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
