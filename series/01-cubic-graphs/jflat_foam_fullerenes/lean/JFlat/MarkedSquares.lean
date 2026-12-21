/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MarkedClose
import JFlat.SewnGeometry
import JFlat.MarkedExterior
import JFlat.DiskRegistration

/-! Actual projected inputs for the two marked squares. Each of the
two assertions quantifies over arbitrary additional tests. The final
specializations take just the closure of all supported words under
the two sewing directions and insertion of three dots. -/
namespace JFlat.Disk.MarkedInput
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary.Sewn
open Film.Boundary
variable {a : Input} {t u v : Frame} {s : ℤ} {r : Spherical.Ring}

structure Drawings (G : Geometry a) (s : ℤ) (r : Spherical.Ring) : Prop where
  x : Drawing G.x s r
  y : Drawing G.y s r
  z : Drawing G.z s r
  w : Drawing G.w s r

theorem plane_square (h : Film.verifyFour a = true) (q : Film.Boundary.all a s r = true) :
    Drawings (Film.square h) s r := by
  have point (j : ℕ) (hj : j < 4) :=
    drawing (List.all_eq_true.mp q j (List.mem_range.mpr hj))
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h j (List.mem_range.mpr hj))).1
  exact ⟨point 0 (by decide),point 1 (by decide),point 2 (by decide),point 3 (by decide)⟩

theorem from_source {w : Web} {m : ℕ} {d : Quad} {b : Bool}
    (h : t.source w m d b = true) (p : Film.Boundary.all (Film.baseInput w m) s r = true) :
    Film.Boundary.all t.input s r = true := by
  simp only [Frame.source,Bool.and_eq_true,beq_iff_eq] at h
  rw [Film.Boundary.all,Film.baseInput,h.1.1.1.1.2] at p
  exact p

theorem c_drawings (trace : cFrame = some t) :
    Drawings (c_geometry trace) 1 pentagon := by
  obtain ⟨_,g,_⟩ := c30_certificate
  have src := (Bool.and_eq_true_iff.mp four_replay).1
  rw [trace,g] at src
  exact plane_square _ (from_source (Bool.and_eq_true_iff.mp src).1
    (Bool.and_eq_true_iff.mp all_drawings).1)

theorem w_drawings (trace : wFrames = some (t,u,v)) :
    Drawings (w_geometry trace) 1 hexagon := by
  obtain ⟨_,g,_⟩ := w4_certificate
  have src := (Bool.and_eq_true_iff.mp four_replay).2
  rw [trace,g] at src
  simp only [wPass,Bool.and_eq_true] at src
  apply plane_square
  rw [(w_input trace).2.1]
  exact from_source src.1.1.1.2 (Bool.and_eq_true_iff.mp all_drawings).2

theorem w_notebook (trace : wFrames = some (t,u,v)) : Notebook.Matches t.input := by
  obtain ⟨_,g,_⟩ := w4_certificate
  have src := (Bool.and_eq_true_iff.mp four_replay).2
  rw [trace,g] at src
  simp only [wPass,Bool.and_eq_true] at src
  rw [(w_input trace).2.1]
  exact Notebook.from_source src.1.1.1.2

theorem marked_squares :
    (∃ (t : Frame) (p : cFrame = some t),
      Drawings (c_geometry p) 1 pentagon ∧
      ∀ (T : Testers) (H : Closed (c_geometry p) T (c_corners p)), ResultC p H) ∧
    (∃ (t u v : Frame) (p : wFrames = some (t,u,v)),
      Drawings (w_geometry p) 1 hexagon ∧
      ∀ (T : Testers) (H : Closed (w_geometry p) T (w_corners p)), ResultW p H) := by
  obtain ⟨⟨a,l⟩,⟨b,c,d,m⟩⟩ := actual_frames
  exact ⟨⟨a,l,c_drawings l,fun _ => graded_c30 l⟩,⟨b,c,d,m,w_drawings m,fun _ => graded_w4 m⟩⟩

theorem c_generated (p : cFrame = some t)
    (H : Polynomial (c_geometry p) generated (c_corners p)) :
    ResultC p (of_residues H generated_ok (Parity.c30_ok p)) :=
  graded_c30 p _

theorem w_generated (p : wFrames = some (t,u,v))
    (H : Polynomial (w_geometry p) generated (w_corners p)) :
    ResultW p (of_residues H generated_ok (Parity.w4_ok p).1) :=
  graded_w4 p _

end
end JFlat.Disk.MarkedInput
