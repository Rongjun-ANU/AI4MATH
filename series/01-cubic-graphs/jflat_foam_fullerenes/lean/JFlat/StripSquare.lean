/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.StripAction
import JFlat.StripLinkData
import JFlat.StripLocal

/-! All four arrows act by actual generic-cut composition on generators
of the four state spaces, with the strip in the forward direction. -/
namespace JFlat.Disk.MarkedInput.CutTests
noncomputable section
open Set Topology
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint
open Standard Standard.Slab Standard.Slab.WebObject
open Cellular Cellular.Intrinsic Film.Boundary
open PL (Space Plane atLevel xy)
open scoped Classical

namespace Stage
variable {a : Input} {j : ℕ} {V : View a.web[j]!} {W : View a.web[(j+1)%4]!}
  {b c : Bool} {m : (a.web[j]!,b) ∈ Disk.marked} {n : (a.web[(j+1)%4]!,c) ∈ Disk.marked}
variable (P : Strip a j V W) (S : Site V m) (T : Site W n)

theorem certified (B : Film.Triangulated P) (v : Film.allFans a = true) (hj : j < 4) :
    Collared P S T :=
  collared P S T B (B.ordinaryOfLinks (Film.fan_models v hj))

end Stage

namespace Sites
variable {t : Frame} {G : Geometry t.input} {l : Corners t.input}
    (S : Sites G l) (P : Theory G (start chosen.extend) l)

structure Composes (D : S.Maps P) : Prop where
  ih : Stage.Acts G.ih S.x S.y P.x P.y D.ih
  unzip : Stage.Acts G.unzip S.y S.z P.y P.z D.unzip
  saddle : Stage.Acts G.saddle S.z S.w P.z P.w D.saddle
  zip : Stage.Acts G.zip S.w S.x P.w P.x D.zip

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem composes (ok : Interface.allFour t = true) (h : S.Spans P) (g : Realized G)
    (q : AtCorners G (start chosen.extend) l Physical) (v : Film.allFans t.input = true)
    (x : Admits S.x.web) :
    S.Composes P (S.maps P ok h) := by
  have i := Stage.certified G.ih S.x S.y g.ih v (by decide)
  have u := Stage.certified G.unzip S.y S.z g.unzip v (by decide)
  have s := Stage.certified G.saddle S.z S.w g.saddle v (by decide)
  have z := Stage.certified G.zip S.w S.x g.zip v (by decide)
  have y := Stage.onward _ _ _ i x
  have a := Stage.onward _ _ _ u y
  have w := Stage.onward _ _ _ s a
  exact ⟨Stage.acts _ _ _ P.x P.y i x q.y h.x h.y (P.diagram ok).a (fun _ => rfl),
    Stage.acts _ _ _ P.y P.z u y q.z h.y h.z (P.diagram ok).b (fun _ => rfl),
    Stage.acts _ _ _ P.z P.w s a q.w h.z h.w (P.diagram ok).c (fun _ => rfl),
    Stage.acts _ _ _ P.w P.x z w q.x h.w h.x (P.diagram ok).d (fun _ => rfl)⟩

end Sites

end
end JFlat.Disk.MarkedInput.CutTests
