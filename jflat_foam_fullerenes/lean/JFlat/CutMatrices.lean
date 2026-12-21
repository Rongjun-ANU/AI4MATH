/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CutSquare

/-! All eight closed matrices use a common ordered set of generic
cuts at each corner. A nonzero size bound is derived from the
one-variable form, and the Gram certificate gives a basis. -/
namespace JFlat.Disk.MarkedInput.CutTests
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint Unbounded.Shell.Joint.Tables
open Standard Standard.Slab Standard.Slab.WebObject
open Cellular.Intrinsic JFlat.Boundary.Restriction
variable {t : Frame} {G : Geometry t.input} {l : Corners t.input}

namespace Sites
variable (S : Sites G l) (P : Theory G (start chosen.extend) l)
  (ok : Interface.allFour t = true)

def Bases (D : S.Maps P) (d : Quad) (q : Square) :=
  ∃ (x : Fin d.a → S.x.Tests)
      (y : Fin d.b → S.y.Tests)
      (z : Fin d.c → S.z.Tests)
      (w : Fin d.d → S.w.Tests),
    S.x.Ordered (M:=l.x) x ∧
    S.y.Ordered (M:=l.y) y ∧
    S.z.Ordered (M:=l.z) z ∧
    S.w.Ordered (M:=l.w) w ∧
    Function.Bijective ((S.x.space P.x).sample (fun i => (S.x.space P.x).gen (x i))) ∧
    Function.Bijective ((S.y.space P.y).sample (fun i => (S.y.space P.y).gen (y i))) ∧
    Function.Bijective ((S.z.space P.z).sample (fun i => (S.z.space P.z).gen (z i))) ∧
    Function.Bijective ((S.w.space P.w).sample (fun i => (S.w.space P.w).gen (w i))) ∧
    (∀ i a, (S.x.space P.x).closed (x a) (x i) = decode d.a d.a q.g[0]! i a) ∧
    (∀ i a, (S.y.space P.y).closed (y a) (y i) = decode d.b d.b q.g[1]! i a) ∧
    (∀ i a, (S.z.space P.z).closed (z a) (z i) = decode d.c d.c q.g[2]! i a) ∧
    (∀ i a, (S.w.space P.w).closed (w a) (w i) = decode d.d d.d q.g[3]! i a) ∧
    ImageEntries D.ih x y (decode d.b d.a q.p[0]!) ∧
    ImageEntries D.unzip y z (decode d.c d.b q.p[1]!) ∧
    ImageEntries D.saddle z w (decode d.d d.c q.p[2]!) ∧
    ImageEntries D.zip w x (decode d.a d.d q.p[3]!)

open W4Index
variable {q : Square} {d : Quad} {web : Web} {m : ℕ}

theorem spans (r : RealizedWords G) (card : Count t.input d)
    (prep : t.source web m d false = true) (g : Pairings Scalar64.roots t d q)
    (f : JFlat.Realizes q d) : S.Spans P := by
  have u := prep
  simp only [Frame.source,Bool.and_eq_true] at u
  exact ⟨S.x.full (M:=l.x) r.1 P.x P.fx card.a0 g.a u.1.1.1.2 g.g0 f.2.2.2.1,
    S.y.full (M:=l.y) r.2.1 P.y P.fy card.a1 g.b u.1.1.2 g.g1 f.1.1,
    S.z.full (M:=l.z) r.2.2.1 P.z P.fz card.a2 g.c u.1.2 g.g2 f.2.1.1,
    S.w.full (M:=l.w) r.2.2.2 P.w P.fw card.a3 g.e u.2 g.g3 f.2.2.1.1⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem bases (h : S.Spans P) (r : RealizedWords G) (card : Count t.input d)
    (prep : t.source web m d false = true) (g : Pairings Scalar64.roots t d q)
    (f : JFlat.Realizes q d) : S.Bases P (S.maps P ok h) d q := by
  have u := prep
  simp only [Frame.source,Bool.and_eq_true] at u
  let R : All t d := ⟨g.a,g.b,g.c,g.e⟩
  let U := P.stage ok R card.a1 card.a2 card.a3
  have lx : U.placement.Lifts := fun i hi => False.elim (undivided u.1.1.1.2 i hi)
  have ly : U.y.placement.Lifts := fun i hi => False.elim (undivided u.1.1.2 i hi)
  have lz : U.z.placement.Lifts := fun i hi => False.elim (undivided u.1.2 i hi)
  have lw : U.w.placement.Lifts := fun i hi => False.elim (undivided u.2 i hi)
  obtain ⟨x,ox,ex⟩ := S.x.samples (M:=l.x) P.x r.1 g.a u.1.1.1.2 lx
  obtain ⟨y,oy,ey⟩ := S.y.samples (M:=l.y) P.y r.2.1 g.b u.1.1.2 ly
  obtain ⟨z,oz,ez⟩ := S.z.samples (M:=l.z) P.z r.2.2.1 g.c u.1.2 lz
  obtain ⟨w,ow,ew⟩ := S.w.samples (M:=l.w) P.w r.2.2.2 g.e u.2 lw
  have gx := U.placement.gram lx g.g0
  have gy := U.y.placement.gram ly g.g1
  have gz := U.z.placement.gram lz g.g2
  have gw := U.w.placement.gram lw g.g3
  have bx := (P.x.law.boundary.saturation (reduced_bound (P.x.law.bound
    (by rw [← card.a0,l.x.colors]; exact P.fx))) gx f.2.2.2.1).1
  have basisY := (P.y.law.boundary.saturation (reduced_bound (P.y.law.bound
    (by rw [← card.a1,l.y.colors]; exact P.fy))) gy f.1.1).1
  have bz := (P.z.law.boundary.saturation (reduced_bound (P.z.law.bound
    (by rw [← card.a2,l.z.colors]; exact P.fz))) gz f.2.1.1).1
  have bw := (P.w.law.boundary.saturation (reduced_bound (P.w.law.bound
    (by rw [← card.a3,l.w.colors]; exact P.fw))) gw f.2.2.1.1).1
  exact ⟨x,y,z,w,ox,oy,oz,ow,
    ex.basis h.x bx,
    ey.basis h.y basisY,
    ez.basis h.z bz,
    ew.basis h.w bw,
    ex.gram h.x gx,
    ey.gram h.y gy,
    ez.gram h.z gz,
    ew.gram h.w gw,
    ex.images ey h.x h.y (U.a.images (by decide)
      (Roots.cert_at ok (by decide : 0 < 4)) U.placement U.y.placement lx ly g.ih),
    ey.images ez h.y h.z (U.b.images (by decide)
      (Roots.cert_at ok (by decide : 1 < 4)) U.y.placement U.z.placement ly lz g.unzip),
    ez.images ew h.z h.w (U.c.images (by decide)
      (Roots.cert_at ok (by decide : 2 < 4)) U.z.placement U.w.placement lz lw g.saddle),
    ew.images ex h.w h.x (U.e.images (by decide)
      (Roots.cert_at ok (by decide : 3 < 4)) U.w.placement U.placement lw lx g.zip)⟩

end Sites

end
end JFlat.Disk.MarkedInput.CutTests
