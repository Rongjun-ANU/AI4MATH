/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MarkedHistory
import JFlat.MarkedStage

/-! The finite input for the unbounded construction. The word counts
use the decorated lists before the choice of a basis. -/
namespace JFlat.Disk.Unbounded.Shell.Joint.Tables
open Spherical.Fixed MarkedInput

def countsAt (w : Web) (b : Bool) :=
  let ps := paths w b
  let cs := enumerate w
  (ps.length, (decorated w b).size, cs.size,
    (ps.filter fun p => !(cs.any (accepts p))).length)

def census (ws : Array Web) :=
  (List.range 4).map fun j => countsAt ws[j]! (j == 0)

def statistics := [(377,4968,132,105),(16,222,222,0),(14,204,204,0),(8,114,114,0)]

def markedData :=
  checkMarked && c30Edges[14]? == some (7,8) &&
    (match JFlat.corners JFlat.c30 15 with
    | none => false
    | some (ws,ps) => ps == #[2,14,16,17] && census ws == statistics)

theorem replay : markedData = true := by native_decide

theorem checked : checkMarked = true := (Bool.and_eq_true_iff.mp
  (Bool.and_eq_true_iff.mp replay).1).1

theorem input {t : Frame} (p : cFrame = some t) :
    c30Edges[14]? = some (7,8) ∧ t.input.mark = 15 ∧
    JFlat.corners JFlat.c30 15 = some (t.input.web,t.input.ports) ∧
    t.input.ports = #[2,14,16,17] ∧ census t.input.web = statistics := by
  obtain ⟨s,e,_⟩ := c30_certificate
  have src := (Bool.and_eq_true_iff.mp four_replay).1
  rw [p,e] at src
  have u := (Bool.and_eq_true_iff.mp src).1
  simp only [Frame.source,Bool.and_eq_true,beq_iff_eq] at u
  have k := u.1.1.1.1
  have a := replay
  simp only [markedData,k.2,Bool.and_eq_true,beq_iff_eq] at a
  exact ⟨a.1.2,k.1,k.2,a.2⟩

theorem words {w : Web} {b : Bool} (u : Word) :
    u ∈ decorated w b ↔ u.path ∈ paths w b ∧
      u.dots ∈ dots (u.path.countP fun z => z.r.length == 2) := by
  cases u
  simp [decorated,List.mem_flatMap]

theorem selected {w : Web} {b : Bool} {e : Expression} (a : Supported w b e)
    (u : Supported.Index e) : u.val ∈ decorated w b :=
  (words _).mpr ⟨a.paths _ u.property,(a.grading u).2⟩

end JFlat.Disk.Unbounded.Shell.Joint.Tables
