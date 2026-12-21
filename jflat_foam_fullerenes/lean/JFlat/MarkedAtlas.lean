/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.SphereAtlas
import JFlat.AtlasCheck
import JFlat.PolygonCheck
import JFlat.ChartCheck

namespace JFlat.Disk.Spherical
variable {w : Web} {p : Path} {b : Bool}

theorem marked_atlas (hw : (w,b) ∈ marked) (hp : p ∈ paths w b) :
    Nonempty (Atlas w p) := by
  have a := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp globe_replay).1).1
  have c := (Bool.and_eq_true_iff.mp polygon_replay).1
  have d := (Bool.and_eq_true_iff.mp charts_replay).1
  exact atlas_of_words (List.all_eq_true.mp a _ hw) (List.all_eq_true.mp c _ hw)
    (List.all_eq_true.mp d _ hw) hp

theorem extra_atlas {ps : List Path} (hw : (w,ps) ∈ extra) (hp : p ∈ ps) :
    Nonempty (Atlas w p) := by
  have a := (Bool.and_eq_true_iff.mp globe_replay).2
  have c := (Bool.and_eq_true_iff.mp polygon_replay).2
  have d := (Bool.and_eq_true_iff.mp charts_replay).2
  exact atlas_of_words (List.all_eq_true.mp a _ hw) (List.all_eq_true.mp c _ hw)
    (List.all_eq_true.mp d _ hw) hp

end JFlat.Disk.Spherical
