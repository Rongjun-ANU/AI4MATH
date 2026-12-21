-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.BlanusaSnarks
import FiveCDC.FlowerSnark
import FiveCDC.TwentyASnarks
import FiveCDC.TwentyBSnarks

namespace FiveCDC
open Graph

theorem blanusa_distinct (f : Equiv.Perm (Fin 18)) : ¬ Iso B1.nbr B2.nbr f := by
  intro h
  have := h.invariant
  rw [B1.key,B2.key] at this
  contradiction

def twenty (i : Fin 6) := match i.val with
  | 0 => J.nbr
  | 1 => S1.nbr
  | 2 => S2.nbr
  | 3 => S3.nbr
  | 4 => S4.nbr
  | _ => S5.nbr
def sig20 (i : Fin 6) : Nat := match i.val with
  | 0 => 6490
  | 1 => 8658
  | 2 => 9474
  | 3 => 9728
  | 4 => 9940
  | _ => 10562
theorem sig_twenty (i : Fin 6) : fingerprint (twenty i) = sig20 i := by
  fin_cases i
  · exact J.key
  · exact S1.key
  · exact S2.key
  · exact S3.key
  · exact S4.key
  · exact S5.key
theorem twenty_pairwise {i j : Fin 6} (h : i ≠ j) (f : Equiv.Perm (Fin 20)) :
    ¬ Iso (twenty i) (twenty j) f := by
  intro e
  have q := e.invariant
  rw [sig_twenty,sig_twenty] at q
  exact (show ∀ i j, i ≠ j → sig20 i ≠ sig20 j by decide +kernel) i j h q
end FiveCDC
