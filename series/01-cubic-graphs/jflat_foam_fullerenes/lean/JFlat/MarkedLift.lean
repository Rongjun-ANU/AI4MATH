/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CutComparison
import JFlat.MarkedPrescription
import JFlat.HalfSpace

/-! Use a single boundary and a single lift of the projected drawing
for every word of a corner. Cyclic compatibility refers to that lift. -/
namespace JFlat.Disk.MarkedInput.CutTests
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint Unbounded.Shell.Joint.Tables
open Standard Standard.Slab Standard.Slab.WebObject
open Cellular.Intrinsic Film.Boundary
variable {w : Web} {b : Bool} {V : View w} {m : (w,b) ∈ Disk.marked}

abbrev Rep (V : View w) := Representative (prescription V) (vertexSet V)

structure Site (V : View w) (_m : (w,b) ∈ Disk.marked) where
  ring : Spherical.Ring
  draw : Film.Boundary.Drawing V 1 ring
  rim : AtRim V
  shape : PL.Polygonal V.diagram
  simple : Unlooped w

def site {t : Frame} {j n : ℕ} {r : Spherical.Ring} {X : View t.input.web[j]!}
    (l : Active t.input j) (row : Rows t j n) (pos : 0 < n)
    (d : Film.Boundary.Drawing X 1 r) : Site X l.marked := by
  let P := row.supported ⟨0,pos⟩
  refine ⟨r,d,l.rim _,polygon_of_support P X,?_⟩
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil (t.original j 0).terms (by
    intro h
    have v := (Bool.and_eq_true_iff.mp P.valid).1
    simp [h] at v)
  exact (of_check Tables.checked l.marked (P.paths _ hu)).history.start.loopless

namespace Site
variable (S : Site V m) {o : Splice.Directed.Order}

include S in
theorem plane : Prescribed.PlaneDrawing (prescription V) w (vertexSet V) :=
  prescription_plane m S.draw

def web := WebObject.present (orient S.plane S.simple).some

theorem drawing : S.web.support = Prescribed.view (prescription V) Shell.all := rfl

def Compatible (o : Splice.Directed.Order) :=
  let h := S.plane.prepare_lift.choose
  Splice.Directed.Compatible o w (Prescribed.raise h (prescription V))
    (Prescribed.put h '' vertexSet V)

def Realizes := ∀ u ∈ decorated w b, ∃ A : Rep V, Reads A w u

theorem realize (ds : Splice.Atlas.Triangulation) (s : Splice.Atlas.Separation o)
    (c : Splice.Atlas.Cyclic o) (nb : Splice.Atlas.Collars o) (k : S.Compatible o) :
    Realizes (V:=V) (b:=b) := by
  intro u hu
  have j := (of_check Tables.checked m ((words _).mp hu).1).history
  have a := S.plane.prepare_lift.choose_spec
  exact from_result (e:=S.drawing) m u hu
    (Cut.realization ds s (fun _ => ⟨c,nb⟩) S.plane S.drawing a.1
      a.2.1.curves a.2.1.uses k j)

abbrev Tests := Cut.GenericClass empty S.web
def cut (A : Rep V) : S.Tests := Cut.genericHalf S.web S.drawing (Quot.mk full A)

theorem onto (x : S.Tests) : ∃ A : Rep V, S.cut A = x := by
  obtain ⟨p,rfl⟩ := (Cut.genericHalf S.web S.drawing).surjective x
  induction p using Quot.inductionOn
  exact ⟨_,rfl⟩

def rep (x : S.Tests) := (S.onto x).choose

theorem represent (x : S.Tests) : S.cut (S.rep x) = x := (S.onto x).choose_spec

theorem degree (A : Rep V) :
    Cut.degree (Cut.identify empty S.web (S.cut A)) = Scene.degree (scene A) := by
  obtain ⟨p,e⟩ := Cut.half_mk S.drawing A
  rw [cut,Cut.genericHalf,Equiv.trans_apply,Equiv.apply_symm_apply,e,Cut.degree_mk]
  rfl

end Site

end
end JFlat.Disk.MarkedInput.CutTests
