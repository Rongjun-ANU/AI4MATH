-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.EdgeTests
namespace FiveCDC.Parallel
variable {n m w : Nat} {C : Matrix (Fin m)} {G : Code (Fin m)}

theorem separated.inj (a : separated w C) (r : Fin w) : Function.Injective (read C r.val) := by
  have p : StrictMono (fun i => word (read C r.val i)) := by
    intro i j h
    have z := (compare_spec r.isLt _ _ (by simp [slot]) _).mp ((a i j h).bit r.isLt)
    rw [slot,slot,serial_map,serial_map,Nat.zero_testBit] at z
    exact z.resolve_right (by simp)
  exact fun _ _ e => p.injective (congrArg word e)

theorem disjoint_pair (A B : Cover G) (h : ∀ b, A.val (front b) = B.val (front b))
    (ne : state A ≠ state B) (i j : Col) (u : i = 3 ∨ i = 4) (v : j = 3 ∨ j = 4) :
    A.val i ≠ B.val j := by
  obtain ⟨_,_,f,g⟩ := turn A B h
  have sum (e) : (A.val 3 e).toNat + (A.val 4 e).toNat =
      (B.val 3 e).toNat + (B.val 4 e).toNat := by
    have a : A.val 0 = B.val 0 := h 0
    have b : A.val 1 = B.val 1 := h 1
    have c : A.val 2 = B.val 2 := h 2
    have p := two_eq.mp (A.property.2 e)
    have q := two_eq.mp (B.property.2 e)
    simp only [weight5,a,b,c] at p q
    omega
  have no3 (p : A.val 3 = B.val 3) : False := by
    have t : addB (A.val 3) (B.val 3) = zeroB := funext fun e => by simp [addB,p,zeroB]
    rw [t] at f; exact ne (state_eq.mpr (show Same A.val B.val from ⟨Equiv.refl _,fun l => congrFun f.symm l⟩))
  have no4 (p : A.val 3 = B.val 4) : False := by
    have t : addB (A.val 3) (B.val 4) = zeroB := funext fun e => by simp [addB,p,zeroB]
    rw [t] at g
    exact ne (state_eq.mpr (Same.symm ⟨Equiv.swap 3 4,fun l => congrFun g l⟩))
  intro e
  rcases u with rfl|rfl <;> rcases v with rfl|rfl
  · exact no3 e
  · exact no4 e
  · apply no4; funext i; have s := sum i; rw [e] at s
    cases a : A.val 3 i <;> cases b : B.val 4 i <;> rw [a,b] at s <;> simp_all only [Bool.toNat_true,Bool.toNat_false] <;> omega
  · apply no3; funext i; have s := sum i; rw [e] at s
    cases a : A.val 3 i <;> cases b : B.val 3 i <;> rw [a,b] at s <;> simp_all only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem extra : ∀ i j : Ten, i ≠ j → ∃ b, (∀ k, firstThree j b ≠ firstThree i k) ∧
    ∃ u : Col, (u = 3 ∨ u = 4) ∧ perm i u = firstThree j b := by decide +kernel

theorem overlap (A B : Cover G) (a : Function.Injective A.val) (ne : state A ≠ state B)
    {i j k l : Ten} (e : tri A.val i = tri B.val j) (f : tri A.val k = tri B.val l) : i = k := by
  by_contra h
  obtain ⟨b,t,x,hx,g⟩ := extra _ _ h
  let y := (shuffle j).symm (firstThree l b)
  have z : perm j y = firstThree l b := (shuffle j).apply_symm_apply _
  have p : y = 3 ∨ y = 4 := by
    by_contra h
    obtain ⟨d,w⟩ := (show ∀ i : Col, ¬(i = 3 ∨ i = 4) → ∃ d, i = front d by decide) y h
    apply t d; apply a
    exact (congrFun f b).trans ((congrArg B.val (z.symm.trans (congrArg (perm j) w))).trans
      (congrFun e d).symm)
  have sa : Same A.val (A.val ∘ shuffle i) := ⟨shuffle i,fun _ => rfl⟩
  have sb : Same B.val (B.val ∘ shuffle j) := ⟨shuffle j,fun _ => rfl⟩
  refine disjoint_pair (G := G) ⟨_,sa.valid A.property⟩ ⟨_,sb.valid B.property⟩
    (fun v => congrFun e v) (fun v => ne (state_eq.mpr (sa.trans ((state_eq.mp v).trans sb.symm))))
    x y hx p ?_
  exact (congrArg A.val g).trans ((congrFun f b).trans (congrArg B.val z.symm))
end FiveCDC.Parallel
