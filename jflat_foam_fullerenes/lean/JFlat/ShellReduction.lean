/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellOrders
import JFlat.ShellClass

/-! The polygon path without panels, and its use for selecting panels.
The sketches and their vertices at every stage are constructed from the
initial labelled drawing. A panel may be chosen after these sketches. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Splice
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open Exhaust Cells
open Terminal (Strand Ends)
open scoped Classical
variable {w v r : Web} {z : Patch} {R : Sketch} {D V W S T : Set Space}
  {x y u : Space} {i j k : ℕ} {l : List ℕ}

open Rotation
variable {a b c t : Vertex} {P : Prescribed.Diagram} {U : Set PL.Plane} {h : ℝ}


variable {p : Path} {b₀ : Bool} {w₀ : Web} {R₀ : Sketch} {V₀ : Set Space}

theorem same_lower (s : Step w z v l) (h : z.r.length ≠ 1) (D : Set Space) :
    lower R z D = lower R z ∅ := by
  simp only [lower,(polygon_data s h).board,planarBoard]

theorem same_vertices (s : Step w z v l) (h : z.r.length ≠ 1) (D : Set Space) :
    vertices R V z D = vertices R V z ∅ := by
  simp only [vertices,same_lower s h D]

/-- A sequence of embedded graphs on the original sphere. The
lower drawing uses precisely the relabelled traces in the recipe.
The final assertion is a homeomorphism onto the whole circle trace. -/
inductive Reductions (w₀ : Web) (R₀ : Sketch) (V₀ : Set Space) :
    Web → Path → Sketch → Set Space → Prop
  | last {w : Web} {R : Sketch} {V : Set Space} {z : Patch} (d : Net w R V) (r : Inherited w₀ R₀ V₀ w R V)
      (s : Step w z [] [z.cap]) (h : z.r.length ≠ 1)
      (loop : Terminal.Loop (showAt all (lower R z ∅))) :
      Reductions w₀ R₀ V₀ w [z] R V
  | next {w : Web} {R : Sketch} {V : Set Space} {z : Patch} {v : Web} {p : Path} (d : Net w R V) (r : Inherited w₀ R₀ V₀ w R V)
      (s : Step w z v []) (h : z.r.length ≠ 1)
      (tail : Reductions w₀ R₀ V₀ v p (lower R z ∅) (vertices R V z ∅)) :
      Reductions w₀ R₀ V₀ w (z::p) R V

theorem reductions (j : History w b₀ p) (nz : b₀ = false)
    (d : Net w R V) (r : Inherited w₀ R₀ V₀ w R V) :
    Reductions w₀ R₀ V₀ w p R V := by
  induction j generalizing R V with
  | @fill w z b a g n s =>
    have h : z.r.length ≠ 1 := by simpa using g.trans nz
    refine .last d r s h ?_
    rw [lower,← relabel _ _ (plain z)]
    exact Terminal.polygon_loop s h a.paired d.toDrawing d.embedded ∅
  | @add w v z b p a g n s t ih =>
    have h : z.r.length ≠ 1 := by simpa using g.trans nz
    exact .next d r s h (ih rfl (reduce s h d t.start.loopless ∅)
      (r.trans (rotation s h d t.start.loopless ∅)))

theorem plane_reductions (d : Prescribed.PlaneDrawing P w U) (j : History w false p) :
    ∃ k, Prescribed.Positioned k P (Prescribed.raise k P) ∧
      Prescribed.large k '' Prescribed.lens.diagram (Prescribed.put k '' U) = U ∧
      Reductions w (Prescribed.raise k P) (Prescribed.put k '' U)
        w p (Prescribed.raise k P) (Prescribed.put k '' U) := by
  obtain ⟨k,m,b,t⟩ := lift d j.start.loopless
  exact ⟨k,m,t,reductions j rfl b (.refl ..)⟩

/-- Geometric input on a single drawing. This condition has no
conclusion about the reduced drawing, or about any later move. -/
def Panels (w₀ : Web) (R₀ : Sketch) (V₀ : Set Space) :=
  ∀ {w R V z v l}, Inherited w₀ R₀ V₀ w R V → Net w R V →
    PlanarWeb w → Step w z v l → z.r.length ≠ 1 → (l = [] → Unlooped v) →
    ∃ x, EmptySector R V z x ∧
      SectorData (removeRim R z (closure (openFace R x))) V (ridges R V z) (!l.isEmpty)

theorem framed (f : Panels w₀ R₀ V₀) (j : History w b₀ p) (nz : b₀ = false)
    (d : Net w R V) (r : Inherited w₀ R₀ V₀ w R V) :
    Framed w b₀ p R V := by
  induction j generalizing R V with
  | @fill w z b a g n s =>
    have h : z.r.length ≠ 1 := by simpa using g.trans nz
    obtain ⟨x,m,k⟩ := f r d a s h (by simp)
    exact .fill g n s a.loopless d.toDrawing (.polygon h m) k.panel
      (k.cap z (Terminal.polygon_loop s h a.paired d.toDrawing d.embedded _))
  | @add w v z b p a g n s t ih =>
    have h : z.r.length ≠ 1 := by simpa using g.trans nz
    have u := t.start.loopless
    obtain ⟨x,m,k⟩ := f r d a s h (fun _ => u)
    let D := closure (openFace R x)
    exact .add g n s a.loopless d.toDrawing (.polygon h m) k.panel
      (ih rfl (reduce s h d u D) (r.trans (rotation s h d u D)))

theorem plane_formula (d : Prescribed.PlaneDrawing P w U) (j : History w false p)
    (f : ∀ k, Prescribed.Positioned k P (Prescribed.raise k P) →
      Panels w (Prescribed.raise k P) (Prescribed.put k '' U)) :
    Standard.ClassFormula P w p U := by
  obtain ⟨k,m,r,_,_,g⟩ := Standard.from_plane d
  exact g false p _ m.matching
    (framed (f k m) j rfl (lift_net d j.start.loopless m r) (.refl ..))

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
