import Tait.PairBounds

namespace Tait.Nanotube.Bounds

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem fiveCertificate : Valid 5 BoundData.five where
  pole := by decide +kernel
  belt := by intro f; cases f <;> native_decide
  initial := by native_decide
  step := by intro f; cases f <;> native_decide
  close := by native_decide

private theorem sixCertificate : Valid 6 BoundData.six where
  pole := by decide +kernel
  belt := by intro f; cases f <;> native_decide
  initial := by native_decide
  step := by intro f; cases f <;> native_decide
  close := by native_decide

theorem five_small_preserves {L s t x} (p : PairedTube 5 L s t x) (h : x.branches < 4) :
    residueOf x.positiveA = residueOf x.positiveB := small_preserves fiveCertificate p h

theorem six_small_preserves {L s t x} (p : PairedTube 6 L s t x) (h : x.branches < 4) :
    residueOf x.positiveA = residueOf x.positiveB := small_preserves sixCertificate p h

/-- The least possible number of branches of any single transition between
two different residues, allowing the indicated sectors at its ends. -/
def LeastParityChange (w k : Nat) (a b : Sector) (n : Nat) : Prop :=
  (∃ x, PairedTube w (k-1) a b x ∧ residueOf x.positiveA ≠ residueOf x.positiveB ∧ x.branches = n) ∧
  ∀ s t y, PairedTube w (k-1) s t y → residueOf y.positiveA ≠ residueOf y.positiveB → n ≤ y.branches

theorem fivefold_least_parity_change (k : Nat) (hk : 4 ≤ k) : LeastParityChange 5 k .all .all 4 := by
  obtain ⟨x,hx,hb,_,hne⟩ := fivefold_eighteen_edge_bridge k hk
  exact ⟨⟨x,hx,hne,hb⟩,fun _ _ _ p ne => Nat.le_of_not_lt (fun h => ne (five_small_preserves p h))⟩

theorem sixfold_even_least_parity_change (k : Nat) (hk : 2 ≤ k) (even : k%2=0) :
    LeastParityChange 6 k .balanced .monochromatic 4 := by
  obtain ⟨x,hx,hb,ha,hz⟩ := sixfold_even_bridge k hk even
  have ne : residueOf x.positiveA ≠ residueOf x.positiveB := by rw [ha,hz]; decide
  exact ⟨⟨x,hx,ne,hb⟩,fun _ _ _ p ne => Nat.le_of_not_lt (fun h => ne (six_small_preserves p h))⟩

end Tait.Nanotube.Bounds
