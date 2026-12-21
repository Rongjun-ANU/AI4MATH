/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.TwoPointMatrices
import JFlat.SurfaceAssembly

/-! Geometry and numerical conclusions for the eight marked corners.
The only external evaluation concerns the actual closed pairs of
histories. Their retained subsets and Euler calculations are supplied
to the application, along with the joint charts. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
noncomputable section
open MarkedInput
variable {w : Web} {V : View w} {a : Input} {G : Geometry a}

def Checked (S : Sheet) :=
  Assembled all S ∧ S.SeamChart ∧ CountedSheet S ∧ Sheet.KR.Uniform S

def AtCorner (G : Geometry a) (V : View w) (S : Sheet) :=
  ∃ (X Y : Foam G V) (ok : Exhaust.Exact w (enumerate w).toList), S = X.sheet Y ok

def Occurs (G : Geometry a) (S : Sheet) :=
  AtCorner G G.x S ∨ AtCorner G G.y S ∨ AtCorner G G.z S ∨ AtCorner G G.w S

def Coverage (G : Geometry a) := ∀ S, Occurs G S → Checked S

theorem corner (g : Realized G) (l : Corners a) {b : Bool} (m : (w,b) ∈ Disk.marked)
    {S : Sheet} (h : AtCorner G V S) : Checked S := by
  obtain ⟨X,Y,e,rfl⟩ := h
  have q := X.assembled Y g l e
  exact ⟨q,q.chart,Foam.counted g l m X Y,q.uniform⟩

theorem coverage (g : Realized G) (l : Corners a) : Coverage G := by
  rintro S (h|h|h|h)
  · exact corner g l l.x.marked h
  · exact corner g l l.y.marked h
  · exact corner g l l.z.marked h
  · exact corner g l l.w.marked h

def ClosedInput (G : Geometry a) :=
  ∀ S, Occurs G S → Checked S → Sheet.KR.ClosedFormula S

theorem use_closed (v : Coverage G) (h : ClosedInput G) : Formula G := by
  have k (S : Sheet) (r : Occurs G S) := h S r (v S r)
  exact ⟨fun X Y e _ => k _ (.inl ⟨X,Y,e,rfl⟩),
    fun X Y e _ => k _ (.inr (.inl ⟨X,Y,e,rfl⟩)),
    fun X Y e _ => k _ (.inr (.inr (.inl ⟨X,Y,e,rfl⟩))),
    fun X Y e _ => k _ (.inr (.inr (.inr ⟨X,Y,e,rfl⟩)))⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular

namespace JFlat.Disk.MarkedInput
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn.Film.Boundary

theorem geometric_squares :
    (∃ (t : Frame) (p : cFrame = some t),
      Drawings (c_geometry p) 1 pentagon ∧ Realized (c_geometry p) ∧
      Cellular.Coverage (c_geometry p) ∧
      ∀ H : Cellular.ClosedInput (c_geometry p),
        CConclusion (Cellular.grading (c_realized p) (c_corners p) (Interface.c30 p)
          (Cellular.use_closed (Cellular.coverage (c_realized p) (c_corners p)) H))) ∧
    (∃ (t u v : Frame) (p : wFrames = some (t,u,v)),
      Notebook.Matches t.input ∧ Drawings (w_geometry p) 1 Notebook.exterior ∧
      Realized (w_geometry p) ∧ Cellular.Coverage (w_geometry p) ∧
      ∀ H : Cellular.ClosedInput (w_geometry p), WPoints p ∧ Sharp p ∧
        WConclusion (Cellular.grading (w_realized p) (w_corners p) (Interface.w4 p).1
          (Cellular.use_closed (Cellular.coverage (w_realized p) (w_corners p)) H))) := by
  obtain ⟨⟨t,p,a,b,k⟩,⟨u,v,w,q,d,e,f,_⟩⟩ := cellular_squares
  have c := Cellular.coverage b (c_corners p)
  have r := Cellular.coverage f (w_corners q)
  refine ⟨⟨t,p,a,b,c,fun H => k (Cellular.use_closed c H)⟩,⟨u,v,w,q,d,e,f,r,?_⟩⟩
  intro H
  have L := Cellular.use_closed r H
  exact ⟨ordinary_points q L.x,two_point_rank q L,ordinary_w4 q L⟩

end
end JFlat.Disk.MarkedInput
