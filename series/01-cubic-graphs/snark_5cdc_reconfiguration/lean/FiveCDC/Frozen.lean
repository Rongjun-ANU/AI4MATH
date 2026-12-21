-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Core
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace FiveCDC
variable {E : Type} {G : Code E} {A B : Lab E} {i j : Col} {x y : Bits E}

private theorem tally (f : Col → ℕ) (h : i ≠ j) :
    ∑ k, f k = (∑ k, if k = i ∨ k = j then 0 else f k) + f i + f j := by
  calc
    ∑ k, f k = ∑ k, ((if k = i ∨ k = j then 0 else f k) +
        (if k = i then f i else 0) + (if k = j then f j else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases e : k = i
      · simp [e,h]
      by_cases d : k = j
      · simp [d, Ne.symm h]
      simp [e,d]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        Fintype.sum_ite_eq' i (fun _ => f i), Fintype.sum_ite_eq' j (fun _ => f j)]

-- Cancel exactly three unchanged slots. Occupied or empty duplicates are harmless.
theorem cancel_slots (s : Same A B) (h : i ≠ j)
    (fix : ∀ k, k ≠ i → k ≠ j → B k = A k) : B i = A i ∨ B i = A j := by
  classical
  let p (v : Bits E) : ℕ := if v = B i then 1 else 0
  obtain ⟨σ, hs⟩ := s
  have t : ∑ k, p (B k) = ∑ k, p (A k) := by
    simp only [hs]
    exact Equiv.sum_comp σ (fun k => p (A k))
  rw [tally _ h, tally (fun k => p (A k)) h] at t
  have eq : (∑ k, if k = i ∨ k = j then 0 else p (B k)) =
      ∑ k, if k = i ∨ k = j then 0 else p (A k) := by
    apply Finset.sum_congr rfl
    intro k _
    split
    · rfl
    · next hk => rw [fix k (fun e => hk (.inl e)) (fun e => hk (.inr e))]
  rw [eq] at t
  by_contra hn
  have hn₁ : A i ≠ B i := fun e => hn (.inl e.symm)
  have hn₂ : A j ≠ B i := fun e => hn (.inr e.symm)
  have q : p (A i) = 0 := by simp [p,hn₁]
  have r : p (A j) = 0 := by simp [p,hn₂]
  have u : p (B i) = 1 := by simp [p]
  omega

theorem Move.trivial_iff (m : Move G A i j x) :
    Same A (flip A i j x) ↔ x = diff A i j := by
  constructor
  · intro hs
    have eq := cancel_slots hs m.ne (fun _ ha hb => flip_other ha hb)
    rw [flip_first m.2] at eq
    rcases eq with eq | eq
    · obtain ⟨e,he⟩ := witness m.1.2.1
      have t := congrFun eq e
      cases h : A i e <;> simp [addB,he,h] at t
    · funext e
      have t := congrFun eq e
      unfold diff addB
      rw [← t]
      simp [addB]
  · rintro rfl
    refine ⟨Equiv.swap i j, fun k => ?_⟩
    by_cases hi : k = i
    · rw [hi, Equiv.swap_apply_left, flip_first m.2]
      funext e; simp [diff, addB]
    by_cases hj : k = j
    · rw [hj, Equiv.swap_apply_right, flip_second m.2]
      funext e; simp [diff, addB, Bool.xor_left_comm]
    rw [flip_other hi hj, Equiv.swap_apply_of_ne_of_ne hi hj]

def Frozen (G : Code E) (A : Lab E) :=
  ∀ i j x, Move G A i j x → Same A (flip A i j x)

theorem Sub.trans (h : Sub x y) {z : Bits E} (k : Sub y z) : Sub x z :=
  fun e he => k e (h e he)
theorem Sub.antisymm (h : Sub x y) (k : Sub y x) : x = y := by
  funext e; exact Bool.eq_iff_iff.mpr ⟨h e,k e⟩

theorem subcircuit [Fintype E] (he : G.even x) (hn : x ≠ zeroB) :
    ∃ y, Circuit G y ∧ Sub y x := by
  classical
  let family := Finset.univ.filter (fun y => G.even y ∧ y ≠ zeroB ∧ Sub y x)
  let supp (z : Bits E) := Finset.univ.filter (fun e => z e = true)
  have hmem : x ∈ family := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hn,fun _ h => h⟩
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image family (fun z => (supp z).card) ⟨x,hmem⟩
  obtain ⟨_,ey,ny,le⟩ := Finset.mem_filter.mp hy
  refine ⟨y,⟨ey,ny,?_⟩,le⟩
  intro z ez hz nz
  have hs : supp z ⊆ supp y := fun e m => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hz _ (Finset.mem_filter.mp m).2⟩
  have eq := Finset.eq_of_subset_of_card_le hs (hmin z
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ez,nz,hz.trans le⟩))
  exact hz.antisymm fun e m => (Finset.mem_filter.mp
    (show e ∈ supp z by rw [eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩)).2

/-- Theorem 2.1(b). Empty supports represent zero circuits. -/
theorem frozen_iff [Fintype E] (v : Valid G A) :
    Frozen G A ↔ ∀ i j, diff A i j = zeroB ∨ Circuit G (diff A i j) := by
  constructor
  · intro fr i j
    by_cases h : diff A i j = zeroB
    · exact .inl h
    obtain ⟨x,c,hx⟩ := subcircuit (G.plus (v.1 i) (v.1 j)) h
    have m : Move G A i j x := ⟨c,hx⟩
    exact .inr ((m.trivial_iff.mp (fr i j x m)) ▸ c)
  · intro h i j x m
    apply m.trivial_iff.mpr
    rcases h i j with z | c
    · obtain ⟨e,he⟩ := witness m.1.2.1
      have := m.2 e he
      simp [z,zeroB] at this
    exact c.2.2 x m.1.1 m.2 m.1.2.1

end FiveCDC
