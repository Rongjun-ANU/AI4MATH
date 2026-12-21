/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.W4Support
import JFlat.W4IndexOne
import JFlat.Seam

/-! Apply the three forced coordinates to one and the same ordinary
half-foam. Each nonzero sum gives at least one extending coloring.
The three choices need satisfy no extra compatibility condition. -/
namespace JFlat.Disk.MarkedInput.CutTests.Oblique
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint Unbounded.Shell.Joint.Tables
open Standard Standard.Slab Standard.Slab.WebObject
open Cellular.Intrinsic JFlat.Boundary.Restriction W4Index
variable {t s e : Frame}

theorem extends_of_nonzero {w : Web} {V : View w} (B : Rep V) (a : Paint)
    (nz : B.value w a (atCube Scalar64.roots) ≠ 0) : Nonempty (B.Painting w a) := by
  by_contra empty
  apply nz
  let _ := B.enumeration w a
  rw [B.formula]
  exact Finset.sum_eq_zero (fun u _ => (empty ⟨u⟩).elim)

section
variable {G : Geometry t.input} {l : Corners t.input}
    (S : Sites G l) (P : Theory G (start chosen.extend) l)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 800000 in
theorem no_generator (p : wFrames = some (t,s,e))
    (seams : ∀ B : Rep G.x, Nonempty (Seam.Incidence B))
    (i : S.x.Tests) (wt : (S.x.pick G i).val.degree = -5) :
    P.x.law.boundary.classOf (P.x.law.boundary.gen (S.x.pick G i)) = 0 := by
  let R := (w_rows p).1
  have n : t.input.colors[0]!.size = 180 := (w_count p).a0
  have dim : (enumerate t.input.web[0]!).size = 180 := by rwa [← R.colors]
  obtain ⟨z,result,cert⟩ := w4_certificate
  have d := W4Index.data p result
  have h := Stars.facts p
  let v := S.x.pick G i
  apply vanishing P.x.law v dim
  by_contra ne
  obtain ⟨ha,hb,hc⟩ := Stars.forced R n d cert h _ ne
    (row_orthogonal R (contains l.x R) P.x.law n d h v wt)
  let B := S.x.rep i
  have offer (j : Fin 180) (nz : vectorAtOne v j ≠ 0) :
      Nonempty (B.Painting t.input.web[0]! (Stars.paint t j)) := by
    apply extends_of_nonzero
    intro eq
    apply nz
    exact (Film.Boundary.toHalf_entries l.x.marked S.x.draw B S.x.rim S.x.shape
      Scalar64.roots j.val (by rw [dim]; exact j.isLt)).trans eq
  obtain ⟨inc⟩ := seams B
  exact (SeamAtlas.ofSite S.x inc).no_triple (offer _ ha) (offer _ hb) (offer _ hc) h.odd

end
end
end JFlat.Disk.MarkedInput.CutTests.Oblique
