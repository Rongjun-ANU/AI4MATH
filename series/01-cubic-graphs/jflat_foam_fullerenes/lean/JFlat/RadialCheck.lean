/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RadialLinks

namespace JFlat.Disk.Spherical.Radial.VertexLink

theorem all_stars : all = true := by native_decide

theorem marked_stars {w : Web} {b : Bool} {p : Path} (hw : (w,b) ∈ marked)
    (hp : p ∈ paths w b) (A : Atlas w p) :
    verify A.grid (A.globe.floors.length + 1) = true := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp all_stars _ hw) p hp
  rw [path,A.rendered] at ok
  exact ok

end JFlat.Disk.Spherical.Radial.VertexLink
