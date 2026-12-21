-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Columns
namespace FiveCDC.Parallel
open Graph
abbrev Layer := Nat × Nat
-- Switch disjoint pairs of rows (i,i+d), selected by bit i of p.
def validLayer (w : Nat) (l : Layer) :=
  (l.2 <<< l.1) >>> w = 0 ∧ (l.2 <<< l.1) &&& l.2 = 0
instance (w : Nat) (l : Layer) : Decidable (validLayer w l) :=
  by unfold validLayer; infer_instance
def cross (l : Layer) (x : Nat) :=
  let y := ((x >>> l.1) ^^^ x) &&& l.2
  (x ^^^ y) ^^^ (y <<< l.1)
def route (ls : List Layer) (x : Nat) := ls.foldl (fun x l => cross l x) x
def network (w : Nat) (ls : List Layer) := ∀ l ∈ ls, validLayer w l
instance (w : Nat) (ls : List Layer) : Decidable (network w ls) :=
  by unfold network; infer_instance

theorem layer_spec {w d p : Nat} (h : validLayer w (d,p)) :
    ∃ f : Equiv.Perm (Fin w), ∀ i x, (cross (d,p) x).testBit i.val = x.testBit (f i).val := by
  change (p <<< d) >>> w = 0 ∧ (p <<< d) &&& p = 0 at h
  have low (i : Nat) (b : p.testBit i = true) : i+d < w := by
    by_contra! q
    have a := congrArg (fun t : Nat => t.testBit (i+d-w)) h.1
    simp only [Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Nat.zero_testBit] at a
    rw [show w+(i+d-w) = i+d by omega, Nat.add_sub_cancel, b,
      decide_eq_true (show i+d ≥ d by omega)] at a
    contradiction
  have both (i : Nat) (b : p.testBit i = true) : (p <<< d).testBit i = false := by
    have a := congrArg (fun t : Nat => t.testBit i) h.2
    simpa only [Nat.testBit_and,b,Bool.and_true,Nat.zero_testBit] using a
  let f (i : Fin w) : Fin w :=
    if a : p.testBit i.val then ⟨i.val+d,low _ a⟩
    else if (p <<< d).testBit i.val then ⟨i.val-d,by omega⟩ else i
  have inv : Function.Involutive f := by
    intro i
    by_cases a : p.testBit i.val = true
    · have b : (p <<< d).testBit (i.val+d) = true := by simp [Nat.testBit_shiftLeft,a]
      have c : ¬p.testBit (i.val+d) = true := fun t => by rw [both _ t] at b; contradiction
      apply Fin.ext; simp only [f,dite_eq_left a,dite_eq_right c,ite_eq_left b,Nat.add_sub_cancel]
    by_cases b : (p <<< d).testBit i.val = true
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at b
      have c : (p <<< d).testBit i.val = true := by
        simp [Nat.testBit_shiftLeft,b.1,b.2]
      apply Fin.ext
      simp only [f,dite_eq_right a,ite_eq_left c,dite_eq_left b.2,Nat.sub_add_cancel b.1]
    simp only [f,dite_eq_right a,ite_eq_right b]
  refine ⟨⟨f,f,inv,inv⟩,fun i x => ?_⟩
  change (cross (d,p) x).testBit i.val = x.testBit (f i).val
  simp only [cross,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  have z := both i.val
  rw [Nat.testBit_shiftLeft] at z
  unfold f
  rw [Nat.testBit_shiftLeft]
  by_cases q : d ≤ i.val
  · rw [Nat.add_sub_of_le q]
    simp only [decide_eq_true q,Bool.true_and] at *
    by_cases a : p.testBit i.val = true
    · have u := z a
      simp only [a,u,dite_eq_left,Bool.and_true,Bool.and_false,Bool.xor_false]
      rw [Nat.add_comm d]; cases x.testBit i.val <;> cases x.testBit (i.val+d) <;> rfl
    rw [dite_eq_right a]; simp only [Bool.eq_false_iff.mpr a,Bool.and_false,Bool.xor_false]
    cases p.testBit (i.val-d) <;> simp


  simp only [decide_eq_false q,Bool.false_and,Bool.xor_false]
  by_cases a : p.testBit i.val = true
  · simp only [a,dite_eq_left,Bool.and_true]
    rw [Nat.add_comm d]; cases x.testBit i.val <;> cases x.testBit (i.val+d) <;> rfl
  rw [dite_eq_right a]; simp only [Bool.eq_false_iff.mpr a,Bool.and_false,Bool.xor_false,Bool.false_eq_true,ite_false]


theorem network.spec {w : Nat} {ls : List Layer} (h : network w ls) :
    ∃ f : Equiv.Perm (Fin w), ∀ i x, (route ls x).testBit i.val = x.testBit (f i).val := by
  induction ls with
  | nil => exact ⟨Equiv.refl _,fun _ _ => rfl⟩
  | cons l ls ih =>
    obtain ⟨a,s⟩ := layer_spec (h l (by simp))
    obtain ⟨b,t⟩ := ih (fun i g => h i (List.mem_cons_of_mem _ g))
    exact ⟨b.trans a,fun i x => (t i (cross l x)).trans (s (b i) x)⟩
end FiveCDC.Parallel
