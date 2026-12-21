/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Fibers

/-! Evaluation with the original closed denominators at the three
chosen roots. These identities use the full lists of coloring records.
In particular no pairing or saddle law for ordinary foams is assumed. -/
namespace JFlat.Disk.Roots
noncomputable section
open Parity

variable {K : Type} [Field K] (r : Roots K) {t : Frame} {j : ℕ} {e : Expression}

structure Tracks (a : Input) (j : ℕ) (v : Column) (x : Fibers) : Prop where
  shape : clean a.colors[j]!.size v
  parity : fits a j x
  read : ∀ i < a.colors[j]!.size, r.entries v i = r.entriesOf x i

theorem tracked (ok : selected t.input j e) :
    r.Tracks t.input j (t.observe j e) (book t.input j e) := by
  obtain ⟨c,d⟩ := r.observe t j e
  exact ⟨c,disk_parity ok,fun i hi => (d i hi).trans (r.disk_entries ok i hi).symm⟩

theorem tracked_push (cert : Interface.check t j = true) (pass : side t j = true)
    {v : Column} {x : Fibers} (h : r.Tracks t.input j v x) :
    r.Tracks t.input ((j+1)%4) (t.saddle j v) (across t.input j x) := by
  obtain ⟨c,_,d⟩ := r.saddle_action cert h.shape
  refine ⟨c,saddle_parity (Bool.and_eq_true_iff.mp pass).2 h.parity,?_⟩
  intro i hi
  rw [d i hi,r.action_congr cert h.read,r.middle_formula]

def ActualSum (n : ℕ) (v w : Column) (x y : Fibers) : Prop :=
  (∀ z ∈ cut n x y, z.even) ∧ ((cut n x y).map r.closedTerm).sum = r.val (pairing v w)

theorem direct_pair {a : Input} {v w : Column} {x y : Fibers}
    (hx : r.Tracks a j v x) (hy : r.Tracks a j w y) :
    r.ActualSum a.colors[j]!.size v w x y := by
  have h := seam_even hx.parity hy.parity
  refine ⟨h,?_⟩
  rw [r.cut_formula (List.Perm.refl _) h,(r.dot v w (compatible hx.shape hy.shape)).2,
    r.full_eq hx.shape.1]
  unfold scalar
  congr 1
  exact List.map_congr_left fun i hi => by
    rw [hx.read i (List.mem_range.mp hi),hy.read i (List.mem_range.mp hi)]

theorem cert_at (cert : Interface.allFour t = true) (hj : j < 4) :
    Interface.check t j = true := by
  simp only [Interface.allFour,Bool.and_eq_true] at cert
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · exact cert.1.1.1
  · exact cert.1.1.2
  · exact cert.1.2
  · exact cert.2

theorem side_at (p : squareOK t = true) (hj : j < 4) : side t j = true :=
  List.all_eq_true.mp p j (List.mem_range.mpr hj)

theorem word_at (p : side t j = true) (h : e ∈ t.words[j]!.toList) :
    selected t.input j e :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp p).1).2 _ h

def Direct (t : Frame) : Prop :=
  ∀ j < 4, ∀ e ∈ t.words[j]!.toList,
    (∀ f ∈ t.words[j]!.toList,
      r.ActualSum t.input.colors[j]!.size (t.observe j e) (t.observe j f)
        (book t.input j e) (book t.input j f)) ∧
    ∀ f ∈ t.words[(j+1)%4]!.toList,
      r.ActualSum t.input.colors[(j+1)%4]!.size
        (t.saddle j (t.observe j e)) (t.observe ((j+1)%4) f)
        (across t.input j (book t.input j e)) (book t.input ((j+1)%4) f)

theorem all_direct (cert : Interface.allFour t = true) (p : squareOK t = true) :
    r.Direct t := by
  intro j hj e he
  have s := side_at p hj
  have z := r.tracked (word_at s he)
  refine ⟨fun f hf => r.direct_pair z (r.tracked (word_at s hf)),?_⟩
  intro f hf
  have d := side_at p (Nat.mod_lt (j+1) (by decide : 0 < 4))
  exact r.direct_pair (r.tracked_push (cert_at cert hj) s z) (r.tracked (word_at d hf))

theorem direct_c30 (e : cFrame = some t) : r.Direct t :=
  r.all_direct (Interface.c30 e) (c30_ok e)

theorem direct_w4 {raw u : Frame} (h : wFrames = some (raw,t,u)) :
    r.Direct raw ∧ r.Direct t ∧ r.Direct u := by
  obtain ⟨a,b,c⟩ := Interface.w4 h
  obtain ⟨d,f,g,_⟩ := w4_ok h
  exact ⟨r.all_direct a d,r.all_direct b f,r.all_direct c g⟩

end
end JFlat.Disk.Roots
