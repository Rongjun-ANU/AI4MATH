/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellCW
import JFlat.ShellRelative
import JFlat.ShellDrawingLift

/-! The class is chosen before the boundary coloring, the coefficient
field and specialization. Its coordinate is defined by a sum on the
quotient of actual dotted representatives. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Standard
noncomputable section
open Set Topology
open JFlat.PL (Space Plane atLevel xy)
open JFlat.Disk.Spherical.Fixed (Components atom transfer transfer_at)
open JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
open Sweep
open JFlat.Disk.Unbounded.Shell.Boundary
open Prescribed (Plan view)
open scoped Classical
variable {S Z U F G V : Set Space} {P : Prescribed.Diagram} {W : Set Plane}
  {w : Web} {p : Path} {c : Paint} {b : Bool} {R : Sketch}

open Exhaust Cells

theorem Representative.cellular (A : Representative P W) (a : Plan P) (v : W.Finite) :
    ∃ F G, Extension P W A.support A.seams A.regular F G ∧
      CellularModel P W A.support A.seams F G := by
  obtain ⟨F,G,e⟩ := A.extension
  exact ⟨F,G,e,e.cellular a v⟩

def ClassFormula (P : Prescribed.Diagram) (w : Web) (p : Path) (W : Set Plane) :=
  ∀ ds ∈ dots (p.countP fun z => z.r.length == 2),
    ∃ A : Representative P W, A.marks.length = ds.sum ∧
      (∃ F G, Extension P W A.support A.seams A.regular F G ∧
        CellularModel P W A.support A.seams F G) ∧
      Nonempty (Unbounded.Piece w p ≃ Components A.regular) ∧
      ∀ f, Tait w f → ∃ c, (∀ i ∈ edges w, hue c i = f i) ∧
        (Passes p f ↔ ∃! g, Color w P A.regular A.seams c g) ∧
        (Passes p f → (Word.mk p ds).deg =
          2 * (A.marks.length : ℤ) - 2 * Sweep.euler A.support - Sweep.euler A.seams) ∧
        (∀ g, Color w P A.regular A.seams c g → ∀ k < 3,
          Sweep.euler (Spherical.Fixed.band g (· ≠ k)) = Disk.euler p c k) ∧
        ∀ {K : Type} [Field K] (s : Specialization K),
          let v := coordinate w c s (Quot.mk related A)
          v = s.coordinate p c ds ∧
          (Passes p f → v = s.product c p ds) ∧ (¬Passes p f → v = 0)

theorem on_quotient (h : RealizesCW P w p W) : ClassFormula P w p W := by
  obtain ⟨S,Z,U,F,G,e,d,_,a,k⟩ := h
  intro ds m
  obtain ⟨X,n,t,r,y⟩ := k ds m
  have l : ∀ x ∈ X, PL.up x.val ∈ Ioo (0:ℝ) 1 := by
    intro x i
    obtain ⟨u,v⟩ := t x i
    constructor <;> linarith
  let A : Representative P W := ⟨S,Z,U,⟨F,G,e⟩,X,n,l⟩
  refine ⟨A,r,⟨F,G,e,d⟩,a,?_⟩
  intro f i
  obtain ⟨c,q,b,j,z,y₀,g⟩ := y f i
  refine ⟨c,q,b,j,z,?_⟩
  intro K inst s
  let _ : Fintype (A.Painting w c) := y₀
  dsimp only
  rw [on_class,A.formula]
  exact g s

theorem prescribed_class (a : Plan P) :
    ∃ k, Prescribed.Positioned k P (Prescribed.raise k P) ∧ Curves (Prescribed.raise k P) ∧
    ∀ w b p R V, Prescribed.Matches k P R → Framed w b p R V →
      ClassFormula P w p (Prescribed.large k '' Prescribed.lens.diagram V) := by
  obtain ⟨k,u,v,m⟩ := prescribed_cw a
  exact ⟨k,u,v,fun w b p R V e h => on_quotient (m w b p R V e h)⟩

/-- The web and the vertex set are fixed in the plane first. Any
subdivision preserving each labelled trace can be used at the first
cut. The yet-to-be-constructed data are the local planar reductions. -/
theorem from_plane (d : Prescribed.PlaneDrawing P w W) :
    ∃ k, Prescribed.Positioned k P (Prescribed.raise k P) ∧
      Drawing w (Prescribed.raise k P) (Prescribed.put k '' W) ∧
      Terminal.Embedded w (Prescribed.raise k P) (Prescribed.put k '' W) ∧
      (∀ I, Prescribed.large k '' Prescribed.lens.diagram (showAt I (Prescribed.raise k P)) =
        view P I) ∧
      ∀ b p R, Prescribed.Matches k P R → Framed w b p R (Prescribed.put k '' W) →
        ClassFormula P w p W := by
  obtain ⟨k,m,r,i,h,t⟩ := d.prepare_lift
  refine ⟨k,m,r,i,t,?_⟩
  intro b p R j q
  have pos : Prescribed.Positioned k P R := ⟨m.pos,m.fits,j⟩
  obtain ⟨A,Z,u,v⟩ := q.stack
  have e := realizes (pos.half u v)
  rw [h] at e
  exact on_quotient (e.cellular d.plan d.finite)

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard
