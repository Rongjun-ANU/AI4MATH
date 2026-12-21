/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.DirectSewing
import JFlat.FoamSquare

/-! The four strips already form a complex on the quotients defined
by the closed scalar. No dimension, polynomiality or parity input
is needed for the four zero composites. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
noncomputable section
open MarkedInput Sewn

variable {t : Frame} (G : Geometry t.input) (c : Corners t.input) (ok : Interface.allFour t = true)

def physical : Diagram where
  L0 := Foam.boundary G G.x (Exhaust.all_eight c.x.marked)
  L1 := Foam.boundary G G.y (Exhaust.all_eight c.y.marked)
  K0 := Foam.boundary G G.z (Exhaust.all_eight c.z.marked)
  K1 := Foam.boundary G G.w (Exhaust.all_eight c.w.marked)
  a := Foam.direct c.x c.y G.ih .ih ok (by decide)
  b := Foam.direct c.y c.z G.unzip .unzip ok (by decide)
  c := Foam.direct c.z c.w G.saddle .saddle ok (by decide)
  d := Foam.direct c.w c.x G.zip .zip ok (by decide)

def Complex (D : Diagram) :=
  D.b.induced.comp D.a.induced = 0 ∧ D.c.induced.comp D.b.induced = 0 ∧
  D.d.induced.comp D.c.induced = 0 ∧ D.a.induced.comp D.d.induced = 0

theorem complex : Complex (physical G c ok) :=
  ⟨Foam.adjacent c.x c.y G.ih .ih ok (by decide) c.z G.unzip .unzip (by decide),
   Foam.adjacent c.y c.z G.unzip .unzip ok (by decide) c.w G.saddle .saddle (by decide),
   Foam.adjacent c.z c.w G.saddle .saddle ok (by decide) c.x G.zip .zip (by decide),
   Foam.adjacent c.w c.x G.zip .zip ok (by decide) c.y G.ih .ih (by decide)⟩

theorem identical (g : Realized G) (H : Formula G) : physical G c ok = square g c ok H := rfl

def Cuts : Prop :=
  (∀ D E, Sewn.Cut.Same
    ((Foam.forward c.x c.y G.ih .ih ok (by decide) D).sheet E (Exhaust.all_eight c.y.marked))
    (D.sheet (Foam.backward c.x c.y G.ih .ih ok (by decide) E) (Exhaust.all_eight c.x.marked))) ∧
  (∀ D E, Sewn.Cut.Same
    ((Foam.forward c.y c.z G.unzip .unzip ok (by decide) D).sheet E (Exhaust.all_eight c.z.marked))
    (D.sheet (Foam.backward c.y c.z G.unzip .unzip ok (by decide) E) (Exhaust.all_eight c.y.marked))) ∧
  (∀ D E, Sewn.Cut.Same
    ((Foam.forward c.z c.w G.saddle .saddle ok (by decide) D).sheet E (Exhaust.all_eight c.w.marked))
    (D.sheet (Foam.backward c.z c.w G.saddle .saddle ok (by decide) E) (Exhaust.all_eight c.z.marked))) ∧
  (∀ D E, Sewn.Cut.Same
    ((Foam.forward c.w c.x G.zip .zip ok (by decide) D).sheet E (Exhaust.all_eight c.x.marked))
    (D.sheet (Foam.backward c.w c.x G.zip .zip ok (by decide) E) (Exhaust.all_eight c.w.marked)))

theorem cuts : Cuts G c ok :=
  ⟨Foam.change_cut c.x c.y G.ih .ih ok (by decide),
   Foam.change_cut c.y c.z G.unzip .unzip ok (by decide),
   Foam.change_cut c.z c.w G.saddle .saddle ok (by decide),
   Foam.change_cut c.w c.x G.zip .zip ok (by decide)⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
