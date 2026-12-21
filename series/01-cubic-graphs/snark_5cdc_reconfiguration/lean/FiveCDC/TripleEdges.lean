-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Fibres
namespace FiveCDC.Parallel
variable {m : Nat} {G : Code (Fin m)}
def Thin (G : Code (Fin m)) (T : Port → Bits (Fin m)) :=
  ¬ ∃ z : Col → State G, Function.Injective z ∧ ∀ i, Under (z i) T

theorem turn (A B : Cover G) (t : ∀ b, A.val (front b) = B.val (front b)) :
    let X := addB (A.val 3) (B.val 3)
    let Y := addB (A.val 3) (B.val 4)
    (∀ e, (X e && Y e) = false) ∧ (∀ e, (X e || Y e) = diff A.val 3 4 e) ∧
    flip A.val 3 4 X = B.val ∧ flip A.val 3 4 Y = B.val ∘ Equiv.swap 3 4 := by
  have u : A.val 0 = B.val 0 := t 0
  have v : A.val 1 = B.val 1 := t 1
  have w : A.val 2 = B.val 2 := t 2
  have q (e) := (show ∀ a b c d : Bool,
      a.toNat+b.toNat = c.toNat+d.toNat →
      ((a ^^ c) && (a ^^ d)) = false ∧ ((a ^^ c) || (a ^^ d)) = (a ^^ b) ∧
      (if a ^^ c then b else a) = c ∧ (if a ^^ c then a else b) = d ∧
      (if a ^^ d then b else a) = d ∧ (if a ^^ d then a else b) = c by decide)
      (A.val 3 e) (A.val 4 e) (B.val 3 e) (B.val 4 e) (by
        have a := two_eq.mp (A.property.2 e)
        have b := two_eq.mp (B.property.2 e)
        simp only [weight5,u,v,w] at a b; omega)
  refine ⟨fun e => (q e).1,fun e => (q e).2.1,?_,?_⟩
  · funext i e
    have a := q e
    fin_cases i <;> simp [flip,addB,Equiv.swap_apply_def,u,v,w]
    all_goals grind
  · funext i e
    have a := q e
    fin_cases i <;> simp [flip,addB,Equiv.swap_apply_def,u,v,w]
    all_goals grind

theorem link {x y : State G} {T : Port → Bits (Fin m)}
    (thin : Thin G T) (a : Under x T) (b : Under y T) (ne : x ≠ y) : Adj x y := by
  obtain ⟨A,rfl,t⟩ := a
  obtain ⟨B,rfl,q⟩ := b
  let X := addB (A.val 3) (B.val 3)
  let Y := addB (A.val 3) (B.val 4)
  obtain ⟨d,c,f,g⟩ := turn A B (fun j => (t j).trans (q j).symm)
  have h : ¬ Same A.val B.val := fun z => ne (state_eq.mpr z)
  have s : Same (flip A.val 3 4 X) B.val := by rw [show flip _ _ _ X = _ from f]; exact Same.refl _
  have l : Same (flip A.val 3 4 Y) B.val := by
    rw [show flip _ _ _ Y = _ from g]; exact Same.symm ⟨Equiv.swap 3 4,fun _ => rfl⟩
  have nr (u) (z : Same (flip A.val 3 4 u) B.val) : u ≠ zeroB := by
    intro p
    have a : flip A.val 3 4 u = A.val := by rw [p]; rfl
    rw [a] at z; exact h z
  apply (adj_state _ _).mpr
  refine ⟨h,.inr ?_⟩
  by_cases e : Circuit G X
  · exact ⟨3,4,X,⟨e,fun i a => by rw [← c]; exact (Bool.or_eq_true _ _).mpr (.inl a)⟩,s⟩
  by_cases j : Circuit G Y
  · exact ⟨3,4,Y,⟨j,fun i a => by rw [← c]; exact (Bool.or_eq_true _ _).mpr (.inr a)⟩,l⟩
  have p : (fun b => A.val (front b)) = T := funext t
  apply False.elim
  apply thin
  rw [← p]
  exact five (A := A) (G.plus (A.property.1 3) (B.property.1 3))
    (G.plus (A.property.1 3) (B.property.1 4)) d c (nr X s) (nr Y l) e j
end FiveCDC.Parallel
