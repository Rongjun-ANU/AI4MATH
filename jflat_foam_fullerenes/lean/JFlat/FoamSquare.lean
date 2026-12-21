/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.FoamSewing

/-! The ordinary square on geometric histories. The source and target
of every map retain their original attachments. The comparison to the
polynomial presentation is constructed on all four corners. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
noncomputable section
open MarkedInput
variable {t : Frame} {G : Geometry t.input}
  (g : Realized G) (c : Corners t.input) (ok : Interface.allFour t = true) (H : Formula G)

def laws (g : Realized G) (c : Corners t.input) (H : Formula G) :
    MarkedInput.Laws G (initial all) c :=
  ⟨Foam.expansion c.x.marked g c H.x,Foam.expansion c.y.marked g c H.y,
   Foam.expansion c.z.marked g c H.z,Foam.expansion c.w.marked g c H.w⟩

def square : Diagram where
  L0 := Foam.boundary G G.x (Exhaust.all_eight c.x.marked)
  L1 := Foam.boundary G G.y (Exhaust.all_eight c.y.marked)
  K0 := Foam.boundary G G.z (Exhaust.all_eight c.z.marked)
  K1 := Foam.boundary G G.w (Exhaust.all_eight c.w.marked)
  a := Foam.saddle c.x c.y G.ih .ih ok (by decide) g c H.x H.y
  b := Foam.saddle c.y c.z G.unzip .unzip ok (by decide) g c H.y H.z
  c := Foam.saddle c.z c.w G.saddle .saddle ok (by decide) g c H.z H.w
  d := Foam.saddle c.w c.x G.zip .zip ok (by decide) g c H.w H.x

def grading : Grading (square g c ok H) where
  x := Foam.graded c.x.marked g c H.x
  y := Foam.graded c.y.marked g c H.y
  z := Foam.graded c.z.marked g c H.z
  w := Foam.graded c.w.marked g c H.w
  ih := Foam.shifts c.x c.y G.ih .ih ok (by decide) g c H.x H.y
  unzip := Foam.shifts c.y c.z G.unzip .unzip ok (by decide) g c H.y H.z
  saddle := Foam.shifts c.z c.w G.saddle .saddle ok (by decide) g c H.z H.w
  zip := Foam.shifts c.w c.x G.zip .zip ok (by decide) g c H.w H.x

def compare (P : Theory G (initial all) c) : Presents (P.grading ok) (grading g c ok H) where
  x := Foam.relation c.x.marked g c H.x P.x
  y := Foam.relation c.y.marked g c H.y P.y
  z := Foam.relation c.z.marked g c H.z P.z
  w := Foam.relation c.w.marked g c H.w P.w
  xwt := Foam.weights c.x.marked g c H.x P.x
  ywt := Foam.weights c.y.marked g c H.y P.y
  zwt := Foam.weights c.z.marked g c H.z P.z
  wwt := Foam.weights c.w.marked g c H.w P.w
  ih := Foam.matching c.x c.y G.ih .ih ok (by decide) g c H.x H.y P.x P.y
  unzip := Foam.matching c.y c.z G.unzip .unzip ok (by decide) g c H.y H.z P.y P.z
  saddle := Foam.matching c.z c.w G.saddle .saddle ok (by decide) g c H.z H.w P.z P.w
  zip := Foam.matching c.w c.x G.zip .zip ok (by decide) g c H.w H.x P.w P.x

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
