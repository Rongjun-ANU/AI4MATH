/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.StateCycle
import JFlat.MarkedResults

/-! One grading for the four ordinary spaces and their saddle maps.
Each degree list indexes a basis in the quotient of the actual kernel
by the actual incoming range. -/
namespace JFlat.Disk.MarkedInput
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary StateDegree W4Index
open scoped Classical

structure Grading (D : Diagram) where
  x : StateDegree D.L0
  y : StateDegree D.L1
  z : StateDegree D.K0
  w : StateDegree D.K1
  ih : x.Shifts y D.a 1
  unzip : y.Shifts z D.b 1
  saddle : z.Shifts w D.c 2
  zip : w.Shifts x D.d 1

variable {D : Diagram}
def Grading.ProfileAt (A : Grading D) (p : Profile) :=
  Cycles A.x D.d D.a p.x ∧ Cycles A.y D.a D.b p.y ∧
  Cycles A.z D.b D.c p.z ∧ Cycles A.w D.c D.d p.w

theorem Grading.k1_zero (A : Grading D) (H : A.ProfileAt wProfile) :
    ∀ v ∈ A.w.piece 0, D.d.induced v = 0 → v ∈ LinearMap.range D.c.induced := by
  intro v h e
  exact H.2.2.2.exact A.saddle (by decide) h e

namespace Theory
variable {t s e : Frame} {G : Geometry t.input} {T : Testers} {h : Corners t.input}
  (P : Theory G T h) (ok : Interface.allFour t = true)

def grading : Grading (P.diagram ok) where
  x := ofLaw P.x.law
  y := ofLaw P.y.law
  z := ofLaw P.z.law
  w := ofLaw P.w.law
  ih a := G.ih.degree false a.val (((G.sources T).family G.x h.x.marked).trace _ a.property)
  unzip a := G.unzip.degree false a.val (((G.sources T).family G.y h.y.marked).trace _ a.property)
  saddle a := G.saddle.degree false a.val (((G.sources T).family G.z h.z.marked).trace _ a.property)
  zip a := G.zip.degree false a.val (((G.sources T).family G.w h.w.marked).trace _ a.property)

variable {d r hom : Quad} {q : Square} {p : Profile} {web : Web} {m : ℕ}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem profile (R : All t d) (b : t.input.colors[1]!.size = d.b)
    (c : t.input.colors[2]!.size = d.c) (f : t.input.colors[3]!.size = d.d)
    (cap : P.x.law.boundary.Bound d.a)
    (prep : t.source web m d false = true)
    (g : Pairings Scalar64.roots t d q) (form : Realizes q d) (chain : Chain q d r hom)
    (fits : p.fits hom) (check : t.witnesses d q p = true) : (P.grading ok).ProfileAt p := by
  let U := P.stage ok R b c f
  simp only [Frame.source,Bool.and_eq_true] at prep
  have lx : U.placement.Lifts := fun i hi => False.elim (undivided prep.1.1.1.2 i hi)
  have ly : U.y.placement.Lifts := fun i hi => False.elim (undivided prep.1.1.2 i hi)
  have lz : U.z.placement.Lifts := fun i hi => False.elim (undivided prep.1.2 i hi)
  have lw : U.w.placement.Lifts := fun i hi => False.elim (undivided prep.2 i hi)
  have gx := U.placement.gram lx g.g0
  have gy := U.y.placement.gram ly g.g1
  have gz := U.z.placement.gram lz g.g2
  have gw := U.w.placement.gram lw g.g3
  obtain ⟨⟨ry,ey⟩,⟨rz,ez⟩,⟨rw',ew⟩,⟨rx,ex⟩⟩ := form
  have cy := reduced_bound U.y.reduction
  have cz := reduced_bound U.z.reduction
  have cw := reduced_bound U.w.reduction
  have ix := (P.x.law.boundary.saturation cap gx rx).1
  have iy := (U.y.boundary.saturation cy gy ry).1
  have iz := (U.z.boundary.saturation cz gz rz).1
  have iw := (U.w.boundary.saturation cw gw rw').1
  have A := (P.diagram ok).a.recover cy gy ry (U.a.images (by decide)
    (Roots.cert_at ok (by decide : 0 < 4)) U.placement U.y.placement lx ly g.ih) ey
  have B := (P.diagram ok).b.recover cz gz rz (U.b.images (by decide)
    (Roots.cert_at ok (by decide : 1 < 4)) U.y.placement U.z.placement ly lz g.unzip) ez
  have C := (P.diagram ok).c.recover cw gw rw' (U.c.images (by decide)
    (Roots.cert_at ok (by decide : 2 < 4)) U.z.placement U.w.placement lz lw g.saddle) ew
  have E := (P.diagram ok).d.recover cap gx rx (U.e.images (by decide)
    (Roots.cert_at ok (by decide : 3 < 4)) U.w.placement U.placement lw lx g.zip) ex
  simp only [Frame.witnesses,Bool.and_eq_true] at check
  obtain ⟨⟨⟨wx,wy⟩,wz⟩,ww⟩ := check
  exact ⟨represented (cs:=t.values[0]!) iw ix iy (placed P.x.law R.x (contains h.x R.x) lx)
      E A chain.1 fits.1 wx,
    represented (cs:=t.values[1]!) ix iy iz (placed P.y.law R.y (contains h.y R.y) ly)
      A B chain.2.1 fits.2.1 wy,
    represented (cs:=t.values[2]!) iy iz iw (placed P.z.law R.z (contains h.z R.z) lz)
      B C chain.2.2.1 fits.2.2.1 wz,
    represented (cs:=t.values[3]!) iz iw ix (placed P.w.law R.w (contains h.w R.w) lw)
      C E chain.2.2.2 fits.2.2.2 ww⟩

end Theory
end
end JFlat.Disk.MarkedInput
