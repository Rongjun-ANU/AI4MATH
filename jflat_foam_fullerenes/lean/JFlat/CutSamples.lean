/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MarkedLift
import JFlat.MarkedPrescriptionHalf

/-! The unit collar places every generic cut into the same closed
family as the supported disks. Equality of states tests against all
members, including strips sewn on either side. -/
namespace JFlat.Disk.MarkedInput.CutTests
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint Unbounded.Shell.Joint.Tables
open Standard Standard.Slab Standard.Slab.WebObject
open Cellular.Intrinsic Film.Boundary
variable {w : Web} {b : Bool} {V : View w} {m : (w,b) ∈ Disk.marked}

def chosen : Cellular.Intrinsic.Selection where
  accepts {w V} T := ∃ (b : Bool) (m : (w,b) ∈ Disk.marked) (r : Spherical.Ring)
      (d : Film.Boundary.Drawing V 1 r) (A : Rep V), T = toHalf m d A

abbrev familyAt {a : Input} (G : Geometry a) (V : View w) (m : (w,b) ∈ Disk.marked) :=
  family G chosen.extend V m

namespace Site
variable (S : Site V m) {a : Input} (G : Geometry a) {K : Type} [Field K] {R : Roots K}

def enter (A : Rep V) : (familyAt G V m).Generator :=
  generator m S.rim G ((toHalf m S.draw A).collar S.shape)
    (Cellular.Intrinsic.Selection.admits (R:=chosen) ⟨b,m,S.ring,S.draw,A,rfl⟩ S.shape)

def pick (x : S.Tests) := S.enter G (S.rep x)

theorem enter_degree (A : Rep V) :
    (S.enter G A).val.degree = Scene.degree (scene A) :=
  ((toHalf m S.draw A).grade S.shape).trans (toHalf_degree m S.draw A)

theorem pick_degree (x : S.Tests) :
    (S.pick G x).val.degree = Cut.degree (Cut.identify empty S.web x) := by
  rw [pick,enter_degree,← S.degree,S.represent]

theorem pick_entries (x : S.Tests) (R : Roots K) (i : ℕ) (hi : i < (enumerate w).size) :
    R.entriesOf (S.pick G x).val.entries i =
      Cut.genericCoordinate S.drawing w (enumerate w)[i]! (atCube R) x := by
  refine (toHalf_entries m S.draw (S.rep x) S.rim S.shape R i hi).trans ?_
  exact (Cut.on_half S.drawing _ _ _ (S.rep x)).symm.trans
    (congrArg (Cut.genericCoordinate S.drawing w (enumerate w)[i]! (atCube R)) (S.represent x))

variable {G} (L : (familyAt G V m).ClosedLaw R)

theorem represents (A : Rep V) :
    L.boundary.classOf (L.boundary.gen (S.pick G (S.cut A))) =
    L.boundary.classOf (L.boundary.gen (S.enter G A)) := by
  apply same_state L
  · intro i hi
    exact (S.pick_entries G _ R i hi).trans ((Cut.on_half S.drawing _ _ _ A).trans
      (toHalf_entries m S.draw A S.rim S.shape R i hi).symm)
  · exact Or.inl ((S.pick_degree G _).trans ((S.degree A).trans (S.enter_degree G A).symm))

theorem reads_state {e : Expression} (P : Supported w b e) (u : Supported.Index e)
    {A : Rep V} (r : Reads A w u) (y : (familyAt G V m).Generator)
    (d : y.val = P.exhibit V u) :
    L.boundary.classOf (L.boundary.gen (S.enter G A)) = L.boundary.classOf (L.boundary.gen y) := by
  apply same_state L
  · intro i hi
    rw [d,exhibit_entries P u V R _ hi]
    exact (toHalf_entries m S.draw A S.rim S.shape R i hi).trans (r.value _ (enumerated hi) _)
  · by_cases h : ∃ c ∈ (enumerate w).toList, accepts u.val.path c = true
    · obtain ⟨c,hc,p⟩ := h
      exact Or.inl (by rw [enter_degree,r.degree _ hc p,d,P.exhibit_degree])
    · right
      intro i hi
      have bad := Bool.eq_false_iff.mpr (fun p => h ⟨_,enumerated hi,p⟩)
      refine (toHalf_entries m S.draw A S.rim S.shape R i hi).trans
        ((r.value _ (enumerated hi) _).trans ?_)
      simp [Specialization.coordinate,sewn,bad]

theorem supported (h : Realizes (V:=V) (b:=b)) {e : Expression}
    (P : Supported w b e) (u : Supported.Index e) (y : (familyAt G V m).Generator)
    (d : y.val = P.exhibit V u) :
    ∃ A : Rep V, Reads A w u ∧ L.boundary.classOf (L.boundary.gen y) =
      L.boundary.classOf (L.boundary.gen (S.pick G (S.cut A))) := by
  obtain ⟨A,r⟩ := h _ (Tables.selected P u)
  exact ⟨A,r,((S.represents L A).trans (S.reads_state L P u r y d)).symm⟩

end Site

end
end JFlat.Disk.MarkedInput.CutTests
