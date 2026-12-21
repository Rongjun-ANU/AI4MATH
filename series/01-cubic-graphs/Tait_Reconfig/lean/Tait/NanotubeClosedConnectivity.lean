import Tait.NanotubeCapConnectivity
import Tait.NanotubeSouth5RedChecks
import Tait.NanotubeSouth5RawChecks
import Tait.NanotubeSouth6RawChecks
import Tait.NanotubeNormalize

namespace Tait.Nanotube.Connectivity
open Tait.Nanotube

private theorem gapTwo {w b L : Nat} (eq : state w (b+2) = state w b) (hL : b ≤ L) :
    state w L = state w (b+(L-b)%2) ∧ state w (L+2) = state w ((b+(L-b)%2)+2) := by
  have h := state_after eq hL
  exact ⟨h, congrArg (step w) (congrArg (step w) h)⟩

private theorem south5_all (L : Nat) (hL : 3≤L) :
    southCheck 5 majorityRed (state 5 L) (state 5 (L+2)) = true := by
  obtain ⟨a,b⟩ := gapTwo (b:=3) period5 hL
  have h : (L-3)%2=0 ∨ (L-3)%2=1 := by omega
  rcases h with h|h
  · rw [a,b,h]; exact south5Red_3
  · rw [a,b,h]; exact south5Red_4

private theorem south6_all (L : Nat) (hL : 2≤L) :
    southCheck 6 Sector.balanced.accepts (state 6 L) (state 6 (L+2)) = true := by
  obtain ⟨a,b⟩ := gapTwo (b:=2) period6 hL
  have h : (L-2)%2=0 ∨ (L-2)%2=1 := by omega
  rcases h with h|h
  · rw [a,b,h]; exact south6Raw_2
  · rw [a,b,h]; exact south6Raw_3

theorem fivefold_closed_connected (k : Nat) (hk : 5≤k) :
    EndProperty 5 (k-1) fiveAdmissible := by
  by_cases h5 : k=5
  · subst k
    exact closedBase_sound southBase5_4
  have h : 3 ≤ k-3 := by omega
  apply remove_normalization k (by omega)
  rw [show k-1 = (k-3)+2 by omega]
  exact south_lift (fivefold_cap_connected _ (by omega))
    (fun _ _ red => (Bool.and_eq_true_iff.mp red).1) (south5_all _ h)

def allCuts (_ : Word) : Bool := true
private theorem allFiveEnds : ends 5 allCuts = ends 5 fiveAdmissible := by decide +kernel

/-- All fivefold colourings of the same residue are connected, k ≥ 5. -/
theorem fivefold_closed_all (k : Nat) (hk : 5≤k) : EndProperty 5 (k-1) allCuts := by
  have ee : closedCodes 5 (k-1) allCuts = closedCodes 5 (k-1) fiveAdmissible :=
    congrArg (fun es => es.flatMap fun p : Tile => (codes (k-1) p.upper).map fun xs => p::xs) allFiveEnds
  intro r x y hx hy
  have H (a : Code) : EndValid 5 (k-1) allCuts r a ↔ EndValid 5 (k-1) fiveAdmissible r a := by
    unfold EndValid
    rw [ee]
  exact joined_mono (fun a h => (H a).mpr h)
    (fivefold_closed_connected k hk r x y ((H x).mp hx) ((H y).mp hy))

theorem sixfold_closed_connected (k : Nat) (hk : 2≤k) :
    EndProperty 6 (k-1) Sector.balanced.accepts := by
  by_cases h2 : k=2
  · subst k; exact closedBase_sound southBase6_1
  by_cases h3 : k=3
  · subst k; exact closedBase_sound southBase6_2
  by_cases h4 : k=4
  · subst k; exact closedBase_sound southBase6_3
  have h : 2 ≤ k-3 := by omega
  rw [show k-1=(k-3)+2 by omega]
  exact south_lift (sixfold_cap_connected _ (by omega)) (fun _ _ h => h) (south6_all _ h)

/-- Every pair of balanced sixfold colourings is connected at each k ≥ 2. -/
theorem sixfold_balanced_connected (k : Nat) (hk : 2≤k) (x y : Code)
    (hx : x∈closedCodes 6 (k-1) Sector.balanced.accepts)
    (hy : y∈closedCodes 6 (k-1) Sector.balanced.accepts) :
    Joined (fun z => z∈closedCodes 6 (k-1) Sector.balanced.accepts) x y := by
  have vx : EndValid 6 (k-1) Sector.balanced.accepts (residue x) x := ⟨hx,rfl⟩
  have vy : EndValid 6 (k-1) Sector.balanced.accepts (residue y) y := ⟨hy,rfl⟩
  have rx := (sixfold_balanced_parity k hk _).mp
    (EndValid.filling (s:=.balanced) (fun _ _ h => h) vx)
  have ry := (sixfold_balanced_parity k hk _).mp
    (EndValid.filling (s:=.balanced) (fun _ _ h => h) vy)
  exact joined_mono (fun _ h => h.1)
    (sixfold_closed_connected k hk _ _ _ vx ⟨hy,ry.trans rx.symm⟩)

end Tait.Nanotube.Connectivity
