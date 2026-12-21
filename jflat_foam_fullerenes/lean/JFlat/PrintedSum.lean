/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Entries

namespace JFlat.Disk.Roots
noncomputable section
open Parity Dart

variable {K : Type} [Field K] (r : Roots K) {t : Frame}

def PrintedSum (t : Frame) : Prop :=
  ∀ i j : Fin 4, r.Filtered t.input.colors[0]!.size
    (across t.input 3 (book t.input 3 ⟨[src j],false⟩))
    (book t.input 0 ⟨[test i],false⟩) 0 ((bitsAt printed j.val).testBit i.val)

theorem printed_sum (h : Interface.allFour t = true) (p : squareOK t = true)
    (pr : probes t = true) (ok : checkedFrame t = true) : r.PrintedSum t := by
  intro i j
  have a := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp pr j (List.mem_finRange j))).1
  have b := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp pr i (List.mem_finRange i))).2
  have s := r.tracked (t:=t) (j:=3) (e:=⟨[src j],false⟩) a
  have d := r.tracked (t:=t) (j:=0) (e:=⟨[test i],false⟩) b
  have c := cert_at h (by decide : 3 < 4)
  have m := r.tracked_push c (side_at p (by decide)) s
  have pair := r.direct_pair (j:=0) m d
  obtain ⟨words,table⟩ := Bool.and_eq_true_iff.mp ok
  have bit := List.all_eq_true.mp (List.all_eq_true.mp table j (List.mem_finRange j))
    i (List.mem_finRange i)
  have value := r.filter_sum pair bit
  have ready (k : Fin 4) := List.all_eq_true.mp words k (List.mem_finRange k)
  simp only [Dart.prepared,Dart.read,Bool.and_eq_true,beq_iff_eq] at ready
  have deg := (r.saddle_action c s.shape).2.1
  rw [deg,(ready j).1.1.2,(ready i).1.2] at value
  exact value

theorem printed_w4 {raw u : Frame} (trace : wFrames = some (raw,t,u)) :
    r.PrintedSum t ∧ r.PrintedSum u := by
  have z := (Bool.and_eq_true_iff.mp printed_replay).2
  rw [trace] at z
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp z
  obtain ⟨_,p,q,s,d⟩ := w4_ok trace
  exact ⟨r.printed_sum (Interface.w4 trace).2.1 p s a,
    r.printed_sum (Interface.w4 trace).2.2 q d b⟩

end
end JFlat.Disk.Roots
