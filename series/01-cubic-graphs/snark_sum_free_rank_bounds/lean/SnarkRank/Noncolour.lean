import SnarkRank.Families

/-! Local colour transitions in the Flower and Goldberg families.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/

namespace SnarkRank.Families
open Bl Colour Ring
set_option synthInstance.maxSize 1024

private def pairOK (a b : Hue) := a ≠ 3 ∧ b ≠ 3 ∧ a ≠ b
private def third (a b : Hue) : Hue := 3 ^^^ a ^^^ b

private def good (a b c : Hue) :=
  pairOK a b ∧ c = third a b ∧ pairOK b c ∧ a = third b c

private theorem complete (a b c : Hue) (h : proper a b c)
    (ha : a ≠ 3) (hb : b ≠ 3) (hc : c ≠ 3) : good a b c := by
  unfold proper OK good pairOK at *
  decide +revert

private def legal {n} (ss : List (Star n)) (f : Fin n → Hue) :=
  ∀ s ∈ ss, good (f s.1) (f s.2.1) (f s.2.2)

private theorem restrict {k g sw} (del : Delete (cells g sw k) 0) :
    ∃ f, ∀ i : Fin k, legal (cell g (sw && i.val == 0)) (f ∘ loc g i) := by
  obtain ⟨f,bad,paint,missing,hb⟩ := del
  have assigned (e) : f e ≠ 3 := by
    intro he
    have h := missing e he
    rw [List.eq_nil_of_length_eq_zero (by omega : bad.length = 0)] at h
    contradiction
  refine ⟨f,?_⟩
  intro i s hs
  exact complete _ _ _ (paint (renameStar (loc g i) s) (List.mem_flatMap.mpr
    ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨s,hs,rfl⟩⟩)) (assigned _) (assigned _) (assigned _)

/-! In the Goldberg block the two colours on s,x agree precisely
when the two on t,y differ. The other internal colours are forced by
the six colours on vz, vw, xz, ws, xy and st. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem goldTest : ∀ a b c d e f : Hue,
    pairOK a b → pairOK c a → pairOK b d →
    pairOK e c → pairOK e (third b d) → pairOK d f → pairOK (third c a) f →
    decide (third (third c a) f = third e (third b d)) =
      !decide (third d f = third e c) := by
  unfold pairOK
  decide +kernel

private theorem goldStep {f : Fin (width true + 3) → Hue} (h : legal (cell true false) f) :
    decide (f 9 = f 10) = !decide (f 12 = f 13) := by
  have v := h (0,4,6) (by decide)
  have x := h (1,2,13) (by decide)
  have y := h (1,3,10) (by decide)
  have z := h (2,4,5) (by decide)
  have w := h (3,6,7) (by decide)
  have s := h (7,8,12) (by decide)
  have t := h (5,8,9) (by decide)
  simp only [good] at v x y z w s t
  rw [t.2.1,y.2.1,s.2.1,x.2.1,z.2.1,w.2.2.2]
  exact goldTest _ _ _ _ _ _ v.2.2.1 z.1 w.2.2.1 x.1
    (by rw [← w.2.2.2]; exact y.1) s.1 (by rw [← z.2.1]; exact t.1)

/-! For Flower, a triple with a repeated colour alternates between
the two choices for that colour. For a rainbow triple the cyclic order
is preserved at the ordinary seams and reversed at the twisted seam. -/

private def rainbow (a b c : Hue) : Bool := decide (a ≠ b ∧ b ≠ c ∧ a ≠ c)

private def follows (a b : Hue) : Bool :=
  decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0))

private def sign (a b c : Hue) : Bool :=
  if a = b then follows a c else if b = c then follows b a else follows a b

private def step (sw mixed previous : Bool) := if sw || !mixed then !previous else previous

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem flowerTest : ∀ (sw : Bool) (a b c d e f : Hue),
    good a b c → pairOK a d → pairOK b e → pairOK c f →
    let x := third a d
    let y := if sw then third c f else third b e
    let z := if sw then third b e else third c f
    rainbow d e f = rainbow x y z ∧
      sign d e f = step sw (rainbow x y z) (sign x y z) := by
  unfold good pairOK
  decide +kernel

private theorem flowerStep (sw : Bool) {f : Fin (width false + 3) → Hue}
    (h : legal (cell false sw) f) :
    rainbow (f 3) (f 4) (f 5) = rainbow (f 6) (f 7) (f 8) ∧
    sign (f 3) (f 4) (f 5) = step sw (rainbow (f 6) (f 7) (f 8)) (sign (f 6) (f 7) (f 8)) := by
  cases sw <;>
    have a := h (0,1,2) (by decide) <;>
    have b := h (0,3,6) (by decide)
  · have c := h (1,4,7) (by decide)
    have d := h (2,5,8) (by decide)
    rw [b.2.1,c.2.1,d.2.1]
    exact flowerTest false _ _ _ _ _ _ a b.1 c.1 d.1
  · have c := h (1,4,8) (by decide)
    have d := h (2,5,7) (by decide)
    rw [b.2.1,c.2.1,d.2.1]
    exact flowerTest true _ _ _ _ _ _ a b.1 c.1 d.1

/-- The sign flips at every cell or only once, at the closing seam.
Either pattern contradicts closure on an odd ring. -/
private theorem noOdd {k : Nat} (odd : k % 2 = 1) (mode colour : Fin k → Bool)
    (edge : ∀ i, mode i = mode (prev i) ∧
      colour i = step (i.val == 0) (mode (prev i)) (colour (prev i))) : False := by
  let z : Fin k := ⟨0,by omega⟩
  have run (j : Nat) (hj : j < k) :
      mode ⟨j,hj⟩ = mode z ∧
      colour ⟨j,hj⟩ = (if j % 2 = 0 ∨ mode z then colour z else !colour z) := by
    induction j with
    | zero => simp [z]
    | succ j ih =>
      have lt : j < k := by omega
      have p : prev (⟨j+1,hj⟩ : Fin k) = ⟨j,lt⟩ := by simp [prev]
      have e := edge ⟨j+1,hj⟩
      rw [p, (ih lt).1, (ih lt).2] at e
      refine ⟨e.1, e.2.trans ?_⟩
      have parity : (j+1)%2 = 0 ↔ j%2 ≠ 0 := by omega
      cases h : mode z <;> by_cases r : j%2 = 0 <;> simp [step,parity,r]
  have final := edge z
  have back : prev z = ⟨k-1,by omega⟩ := by simp [z,prev]
  have even : (k-1)%2 = 0 := by omega
  rw [back,(run (k-1) (by omega)).2] at final
  have h : colour z = !colour z := by simpa [step,even,show z.val = 0 from rfl] using final.2
  cases eq : colour z <;> simp [eq] at h

theorem goldNoncolour (k : Nat) (odd : k % 2 = 1) : ¬Delete (gold k) 0 := by
  intro h
  obtain ⟨f,hf⟩ := restrict h
  apply noOdd odd (fun _ => false) (fun i => decide (f (loc true i 9) = f (loc true i 10)))
  intro i
  refine ⟨rfl, ?_⟩
  have h := goldStep (f := f ∘ loc true i) (hf i)
  simp only [step,Bool.not_false,Bool.or_true,ite_true]
  exact h

theorem flowerNoncolour (k : Nat) (odd : k % 2 = 1) : ¬Delete (flower k) 0 := by
  intro h
  obtain ⟨f,hf⟩ := restrict h
  apply noOdd odd
    (fun i => rainbow (f (loc false i 3)) (f (loc false i 4)) (f (loc false i 5)))
    (fun i => sign (f (loc false i 3)) (f (loc false i 4)) (f (loc false i 5)))
  intro i
  have hl := hf i
  rw [Bool.true_and] at hl
  exact flowerStep _ hl

end SnarkRank.Families
