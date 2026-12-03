import Toroidal.CensusUpper

namespace Toroidal.Census
open Dir

private def legal (f : Dir → Dir) : Bool :=
  decide (f flat ≠ f left ∧ f left ≠ f up ∧ f flat ≠ f up)

private def changed (f : Dir → Dir) : ℤ :=
  if f flat ≠ flat ∧ f left ≠ left ∧ f up ≠ up then 1 else 0

private theorem legal_iff : ∀ f : Dir → Dir, legal f = true ↔ Function.Bijective f := by decide
private theorem changed_eq : ∀ f : Dir → Dir, changed f = branching f := by decide

/-- Scan the two local frames at each of the first t cell indices. -/
private def scan (A B : ℕ → Dir → Dir) : ℕ → Bool × ℤ
  | 0 => (true,0)
  | i+1 =>
    let v := scan A B i
    (v.1 && legal (A i) && legal (B i), v.2 + (changed (A i) + changed (B i)))

private theorem scan_legal (A B : ℕ → Dir → Dir) (t : ℕ) (ok : (scan A B t).1=true) :
    ∀ i<t, Function.Bijective (A i) ∧ Function.Bijective (B i) := by
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [scan, Bool.and_eq_true, legal_iff] at ok
    intro i h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with lt|rfl
    · exact ih ok.1.1 i lt
    · exact ⟨ok.1.2,ok.2⟩

private theorem scan_count (A B : ℕ → Dir → Dir) (t : ℕ) :
    (scan A B t).2 = ∑ i ∈ Finset.range t, (branching (A i) + branching (B i)) := by
  induction t with
  | zero => simp [scan]
  | succ t ih => rw [Finset.sum_range_succ]; simp [scan,ih,changed_eq]

def wordCheck (p tw n : ℕ) (word : String) : Bool :=
  let A := fun i : ℕ => wordFrame word (i : ZMod (p+1))
  let B := fun i : ℕ => wordB tw word (i : ZMod (p+1))
  let v := scan A B (p+1)
  decide (word.toUTF8.size=p+1) && v.1 && decide (v.2=n)

theorem wordCheck_sound {p tw n : ℕ} {word : String}
    (ok : wordCheck p tw n word = true) : WordOK (p+1) tw n word := by
  let A := fun i : ℕ => wordFrame word (i : ZMod (p+1))
  let B := fun i : ℕ => wordB tw word (i : ZMod (p+1))
  change (decide (word.toUTF8.size=p+1) && (scan A B _).1 && decide ((scan A B _).2=n))=true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  have frames := scan_legal A B _ ok.1.2
  have castVal (x : ZMod (p+1)) : (x.val : ZMod (p+1))=x := ZMod.natCast_zmod_val x
  refine ⟨ok.1.1,?_,?_,?_⟩
  · intro x; have h := (frames x.val x.val_lt).1; simpa [A,castVal] using h
  · intro x; have h := (frames x.val x.val_lt).2; simpa [B,castVal] using h
  · have sum (f : ZMod (p+1) → ℤ) : (∑ x, f x) = ∑ i ∈ Finset.range (p+1), f i := by
      calc
        _ = ∑ x : Fin (p+1), f (x.val : ZMod (p+1)) := by
          change (∑ x : ZMod (p+1), f x) = ∑ x : ZMod (p+1), f (x.val : ZMod (p+1))
          simp only [castVal]
        _ = _ := Fin.sum_univ_eq_sum_range (fun i : ℕ => f i) (p+1)
    rw [← Finset.sum_add_distrib, sum, ← ok.2]
    exact (scan_count A B _).symm

end Toroidal.Census
