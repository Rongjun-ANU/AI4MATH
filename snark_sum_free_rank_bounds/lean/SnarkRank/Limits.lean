import SnarkRank.Supplement
/-! Section 6. Compare the liminf and limsup as lower cuts of rationals.
The comparison does not require convergence of the slope.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace Gold.Slope

def ratio (k r : Nat) : Rat := (r : Rat) / ((8*k : Nat) : Rat)

theorem bounds {k r} (large : 5 ≤ k) (lo : k ≤ r) (hi : r ≤ 4*k) :
    1/8 ≤ ratio k r ∧ ratio k r ≤ 1/2 := by
  have pos : 0 < ((8*k : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  have l := Rat.natCast_le_natCast.mpr lo
  have u := Rat.natCast_le_natCast.mpr hi
  rw [Rat.natCast_mul] at u
  unfold ratio
  constructor
  · rw [← Rat.not_lt,Rat.div_lt_iff pos,Rat.not_lt,Rat.natCast_mul,← Rat.mul_assoc]
    simpa only [Rat.natCast_ofNat,show (1:Rat)/8*8 = 1 by decide +kernel,Rat.one_mul] using l
  · rw [← Rat.not_lt,Rat.lt_div_iff pos,Rat.not_lt,Rat.natCast_mul,← Rat.mul_assoc]
    simpa only [Rat.natCast_ofNat,show (1:Rat)/2*8 = 4 by decide +kernel] using u

/-- A rational is strictly below the lower limit when some larger
rational is an eventual lower bound on the odd subsequence. -/
def limInf (a : Rat) := ∃ b : Rat, a < b ∧ ∃ N : Nat, ∀ k, N ≤ k → 5 ≤ k → k%2 = 1 →
    ∀ r, (graph k).HasRank r → b ≤ ratio k r

/-- For the upper limit the larger rational must be attained or
exceeded arbitrarily far out on the odd subsequence. -/
def limSup (a : Rat) := ∃ b : Rat, a < b ∧ ∀ N : Nat, ∃ k, N ≤ k ∧ 5 ≤ k ∧ k%2 = 1 ∧
    ∃ r, (graph k).HasRank r ∧ b ≤ ratio k r

theorem uniqueRank {k r t} (hr : (graph k).HasRank r) (ht : (graph k).HasRank t) :
    r = t := Nat.le_antisymm (hr.2.2 _ ht.2.1) (ht.2.2 _ hr.2.1)

theorem pointwise {k r} (large : 5 ≤ k) (odd : k%2 = 1) (hr : (graph k).HasRank r) :
    1/8 ≤ ratio k r ∧ ratio k r ≤ 1/2 := by
  obtain ⟨s,hs,l,u⟩ := growth (by omega : 3 ≤ k) odd
  rw [uniqueRank hr hs]
  exact bounds large l u

/-- Inclusion of lower cuts is the order on real numbers. -/
theorem limits : (∀ a : Rat, a < 1/8 → limInf a) ∧
    (∀ a, limInf a → limSup a) ∧ (∀ a, limSup a → a < 1/2) := by
  refine ⟨fun a h => ⟨1/8,h,5,fun _ _ hk ho _ hr => (pointwise hk ho hr).1⟩,?_,?_⟩
  · rintro a ⟨b,lt,N,h⟩
    refine ⟨b,lt,?_⟩
    intro M
    let k := 2*(M+N)+5
    have large : 5 ≤ k := by unfold k; omega
    have odd : k%2 = 1 := by unfold k; omega
    obtain ⟨r,hr,_⟩ := growth (by omega : 3 ≤ k) odd
    exact ⟨k,by unfold k; omega,large,odd,r,hr,h k (by unfold k; omega) large odd r hr⟩
  · rintro a ⟨b,lt,h⟩
    obtain ⟨k,_,hk,ho,r,hr,le⟩ := h 5
    exact Rat.not_le.mp fun ge =>
      Rat.not_le.mpr lt (Rat.le_trans (Rat.le_trans le (pointwise hk ho hr).2) ge)

theorem tendsToInfinity (N : Nat) : ∃ K : Nat, ∀ k, K ≤ k → k%2 = 1 →
    ∃ r, (graph k).HasRank r ∧ N < r := by
  refine ⟨N+5,?_⟩
  intro k hk ho
  obtain ⟨r,hr,lo,_⟩ := growth (by omega : 3 ≤ k) ho
  exact ⟨r,hr,by omega⟩

end Gold.Slope
