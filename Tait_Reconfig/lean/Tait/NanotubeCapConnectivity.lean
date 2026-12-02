import Tait.NanotubeCap5Checks
import Tait.NanotubeCap6Checks

namespace Tait.Nanotube.Connectivity
open Tait.Nanotube

private theorem consecutive {w b L : Nat} (eq : state w (b+2) = state w b) (hL : b ≤ L) :
    state w L = state w (b+(L-b)%2) ∧ state w (L+1) = state w ((b+(L-b)%2)+1) :=
  ⟨state_after eq hL, congrArg (step w) (state_after eq hL)⟩

theorem all_blocks5 (L : Nat) (hL : 3 ≤ L) :
    blockCheck 5 (state 5 L) (state 5 (L+1)) fiveAdmissible = true := by
  obtain ⟨a,b⟩ := consecutive (b := 3) period5 hL
  have h : (L-3)%2 = 0 ∨ (L-3)%2 = 1 := by omega
  rcases h with h|h
  · rw [a,b,h]; exact block5_3
  · rw [a,b,h]; exact block5_4

theorem all_blocks6 (L : Nat) (hL : 2 ≤ L) :
    blockCheck 6 (state 6 L) (state 6 (L+1)) Sector.balanced.accepts = true := by
  obtain ⟨a,b⟩ := consecutive (b := 2) period6 hL
  have h : (L-2)%2 = 0 ∨ (L-2)%2 = 1 := by omega
  rcases h with h|h
  · rw [a,b,h]; exact block6_2
  · rw [a,b,h]; exact block6_3

/-- All labelled proper fivefold caps at the same fixed boundary and residue
are joined through proper caps by two-colour swaps keeping that boundary. -/
theorem fivefold_cap_connected (L : Nat) (hL : 3 ≤ L) :
    coreProperty 5 L fiveAdmissible := by
  induction L using Nat.strongRecOn with
  | ind L ih =>
    by_cases h3 : L = 3
    · subst L; exact baseCheck_sound base5_3
    by_cases h4 : L = 4
    · subst L; exact baseCheck_sound base5_4
    have hsmall : 3 ≤ L-2 := by omega
    have sector : ∀ f, sectorCheck 5 f fiveAdmissible = true := by
      intro f; cases f; exact sector5_false; exact sector5_true
    have solved := induction_step 5 (L-2) fiveAdmissible
      (ih (L-2+1) (by omega) (by omega)) (sector _) (all_blocks5 _ hsmall)
    rwa [show L-2+2=L by omega] at solved

/-- All labelled balanced sixfold caps at the same fixed boundary and
residue are joined through proper caps by boundary-preserving swaps. -/
theorem sixfold_cap_connected (L : Nat) (hL : 3 ≤ L) :
    coreProperty 6 L Sector.balanced.accepts := by
  induction L using Nat.strongRecOn with
  | ind L ih =>
    by_cases h3 : L = 3
    · subst L; exact baseCheck_sound base6_3
    have hsmall : 2 ≤ L-2 := by omega
    have sector : ∀ f, sectorCheck 6 f Sector.balanced.accepts = true := by
      intro f; cases f; exact sector6_false; exact sector6_true
    have solved := induction_step 6 (L-2) Sector.balanced.accepts
      (ih (L-2+1) (by omega) (by omega)) (sector _) (all_blocks6 _ hsmall)
    rwa [show L-2+2=L by omega] at solved

end Tait.Nanotube.Connectivity
