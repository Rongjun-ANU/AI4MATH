/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.FoamHistory

/-! The universal construction on the histories uses the constant
coefficient of the actual closed pigment polynomial. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam
noncomputable section
open MarkedInput Points W4Index
variable {w : Web} {V : View w} {a : Input} {G : Geometry a} {b : Bool}
  (m : (w,b) ∈ Disk.marked) (g : Realized G) (c : Corners a) (H : FormulaAt G V)

def expansion : Expansion ((sources G).family V m) :=
  Family.specialize _ (input m g c H)

def graded : StateDegree (boundary G V (Exhaust.all_eight m)) where
  wt x := (x : Foam G V).body.degree
  pair X Y h := by
    let L := expansion m g c H
    apply (StateDegree.ofLaw L.law).pair ((X : Foam G V).forget m) ((Y : Foam G V).forget m)
    exact fun z => h ((pair X Y m g c H L).symm.trans z)

theorem weights (L : Points.Expansion ((sources G).family V m)) :
    (relation m g c H L).Graded (StateDegree.ofLaw L.law) (graded m g c H) := by
  rintro _ Y rfl
  rfl

include g c H in
theorem two_points (X Y : Foam G V) (dim : (enumerate w).size = 180)
    (deg : X.body.degree + Y.body.degree = 0) (p : Point) (hp : p = x ∨ p = y) :
    let C := (sources G).family V m
    dotProduct (Expansion.observe C p (X.forget m)) (Expansion.observe C p (Y.forget m)) =
      bits ((boundary G V (Exhaust.all_eight m)).closed X Y) := by
  obtain ⟨e,s⟩ := formula X Y g c H (Exhaust.all_eight m)
  exact Family.two_points (expansion m g c H) (X.forget m) (Y.forget m) dim deg e s p hp

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam
