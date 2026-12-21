-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Symmetries
namespace FiveCDC.Parallel
-- Bit r is the value for assignment r. Kernel reduction computes all rows at once.
def ones (w : Nat) := ((1:Nat) <<< w) - 1
theorem bit_ones (w r : Nat) : (ones w).testBit r = decide (r < w) := by
  rw [ones,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]

def col : (n : Nat) → Fin n → Nat
  | 0,i => Fin.elim0 i
  | n+1,i =>
    let w := 2^n
    if t : i.val < n then
      let x := col n ⟨i.val,t⟩
      (x &&& ones w) ||| (x <<< w)
    else ones w <<< w

theorem all_rows (n : Nat) (b : Fin n → Bool) :
    ∃ r < 2^n, ∀ i, (col n i).testBit r = b i := by
  induction n with
  | zero => exact ⟨0,by decide,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨r,h,k⟩ := ih (fun i => b i.castSucc)
    rw [Nat.pow_succ]
    cases e : b (Fin.last n)
    · refine ⟨r,by omega,fun i => ?_⟩
      rw [col]
      dsimp only
      split
      · next t =>
        simp only [Nat.testBit_or,Nat.testBit_and,bit_ones,Nat.testBit_shiftLeft,
          decide_eq_true h,decide_eq_false (show ¬ r ≥ 2^n by omega),k]
        simp
      · next t =>
        have q : i = Fin.last n := Fin.ext (by simp; omega)
        simp [q,e,Nat.testBit_shiftLeft,show ¬ r ≥ 2^n by omega]
    · refine ⟨r+2^n,by omega,fun i => ?_⟩
      rw [col]
      dsimp only
      split
      · next t =>
        simp only [Nat.testBit_or,Nat.testBit_and,bit_ones,Nat.testBit_shiftLeft,
          decide_eq_true (show r+2^n ≥ 2^n by omega),decide_eq_false (show ¬r+2^n < 2^n by omega),
          Nat.add_sub_cancel,k]
        simp
      · next t =>
        have q : i = Fin.last n := Fin.ext (by simp; omega)
        simp [q,e,bit_ones,h]

def threshold (w : Nat) : Nat → List Nat → Nat
  | 0,_ => ones w
  | _+1,[] => 0
  | k+1,x::xs => (x &&& threshold w k xs) ||| threshold w (k+1) xs

theorem threshold_spec (w k r : Nat) (h : r < w) (l : List Nat) :
    (threshold w k l).testBit r = true ↔ k ≤ (l.map (fun x => (x.testBit r).toNat)).sum := by
  induction l generalizing k with
  | nil => cases k <;> simp [threshold,bit_ones,h]
  | cons x l ih =>
    cases k with
    | zero => simp [threshold,bit_ones,h]
    | succ k =>
      rw [threshold,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,ih,ih,
        List.map_cons,List.sum_cons]
      cases x.testBit r <;> simp; omega

def atleast {n : Nat} (w k : Nat) (g : Fin n → Nat) :=
  threshold w k ((List.finRange n).map g)
theorem atleast_spec {n w r : Nat} (h : r < w) (k : Nat) (g : Fin n → Nat) :
    (atleast w k g).testBit r = true ↔ k ≤ Graph.addAll (fun i => ((g i).testBit r).toNat) := by
  rw [atleast,threshold_spec w k r h,List.map_map]
  rfl
end FiveCDC.Parallel
