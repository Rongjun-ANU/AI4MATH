-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Local
import FiveCDC.Realization

namespace FiveCDC.Graph
variable {V E : Type} {L : Stars V E}
set_option maxHeartbeats 4000000

-- Opposite edges of the complete graph on four colours form a pair.
def pairing (a b c : Bool) : Port := if a = b then 0 else if a = c then 1 else 2

theorem four_tait : HasFour (code L) ↔ Colorable L 3 := by
  constructor
  · rintro ⟨b,ev,count⟩
    let f := fun e => pairing (b 0 e) (b 1 e) (b 2 e)
    refine ⟨f,fun v => ?_⟩
    have law : ∀ a b c d e f g h i j k l : Bool,
        a.toNat+b.toNat+c.toNat+d.toNat = 2 → e.toNat+f.toNat+g.toNat+h.toNat = 2 →
        i.toNat+j.toNat+k.toNat+l.toNat = 2 →
        (a ^^ e ^^ i) = false → (b ^^ f ^^ j) = false →
        (c ^^ g ^^ k) = false → (d ^^ h ^^ l) = false →
        pairing a b c ≠ pairing e f g ∧ pairing a b c ≠ pairing i j k ∧
        pairing e f g ≠ pairing i j k := by decide +kernel
    have t : f (L v 0) ≠ f (L v 1) ∧ f (L v 0) ≠ f (L v 2) ∧ f (L v 1) ≠ f (L v 2) :=
      law _ _ _ _ _ _ _ _ _ _ _ _ (count _) (count _) (count _)
        (ev 0 v) (ev 1 v) (ev 2 v) (ev 3 v)
    intro i j
    simp only [Function.comp_apply]
    fin_cases i <;> fin_cases j <;> intro e
    · rfl
    · exact (t.1 e).elim
    · exact (t.2.1 e).elim
    · exact (t.1 e.symm).elim
    · rfl
    · exact (t.2.2 e).elim
    · exact (t.2.1 e.symm).elim
    · exact (t.2.2 e.symm).elim
    · rfl
  · intro h
    by_contra n
    exact not_tait ((no_four_iff _).mpr n) h

theorem incidence_count [Fintype V] [Fintype E] (c : Cubic L) :
    3 * Fintype.card V = 2 * Fintype.card E := by
  classical
  let b := fun (v : V) (e : E) => if hit L v e then 1 else (0 : ℕ)
  have row (v : V) : ∑ e, b v e = 3 := by
    have a : (Finset.univ.filter fun e => hit L v e) = Finset.univ.image (L v) := by
      apply Finset.ext; intro e; rw [Finset.mem_filter,Finset.mem_image]; simp [hit]
    unfold b
    rw [← Finset.card_filter,a,Finset.card_image_of_injective _ (c.slots v)]
    simp [Port]
  have col (e : E) : ∑ v, b v e = 2 := by
    obtain ⟨u,w,n,h⟩ := c.ends e
    have a : (Finset.univ.filter fun v => hit L v e) = {u,w} := by ext; simp [h]
    unfold b
    rw [← Finset.card_filter,a]; simp [n]
  have s : ∑ v, ∑ e, b v e = ∑ e, ∑ v, b v e := Finset.sum_comm
  simpa [row,col,Nat.mul_comm] using s

theorem euler_formula [Fintype V] [Fintype E] (c : Cubic L) (F : ℤ) :
    (Fintype.card V : ℤ) - Fintype.card E + F = F - (Fintype.card V : ℤ) / 2 := by
  have h := incidence_count c
  omega
end FiveCDC.Graph
