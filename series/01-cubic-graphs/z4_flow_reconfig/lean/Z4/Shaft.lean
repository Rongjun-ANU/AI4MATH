-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Z4.Layout
import Z4.Valve
set_option autoImplicit false
namespace Tube
theorem lock {n : Nat} {f g : Rows} (hf : Legal n f) (hg : Legal n g)
    (fixed : Fixed n f) (close : Close n f g) : Fixed n g := by
  have init := top hf.top hg.top fixed.1 (close 0 (Nat.zero_le _)).1
  have aux (j : Nat) (bound : j ≤ n+1) :
      M0 (f.x j) ∧ (if j = 0 then Start (f.x j) (g.x j) else Inv (f.x j) (g.x j)) ∧
      (M0 (g.x j) → Lid (g.x 0) ∧ ∀ i, i < j → shape n i (g.y i) (g.x (i+1))) := by
    induction j with
    | zero => exact ⟨mark hf.top.1 (.inl fixed.1),init.1,
        fun h => ⟨init.2 h,fun i p => False.elim (Nat.not_lt_zero i p)⟩⟩
    | succ j ih =>
      obtain ⟨m,t,r⟩ := ih (by omega)
      have b : j ≤ n := by omega
      have p := (close j (by omega)).1
      have q := (close j (by omega)).2
      have u := (close _ bound).1
      have w := hf.v j (by omega)
      have z := hg.v j (by omega)
      have l := hf.step j b
      have k := hg.step j b
      have a := fixed.2.2 j b
      suffices M0 (f.x (j+1)) ∧ Inv (f.x (j+1)) (g.x (j+1)) ∧
          (M0 (g.x (j+1)) → M0 (g.x j) ∧ shape n j (g.y j) (g.x (j+1))) by
        obtain ⟨mo,iv,s⟩ := this
        refine ⟨mo,by simp [iv],fun e => ⟨(r (s e).1).1,?_⟩⟩
        intro i hi
        by_cases h : i = j
        · subst i; exact (s e).2
        exact (r (s e).1).2 i (by omega)
      unfold joinRow at l k
      unfold shape at a ⊢
      by_cases h : offset n j
      · rw [ite_eq_left h] at l k a ⊢
        rw [ite_eq_left h.1] at t
        exact ⟨mark (rightOK l.2.1) (.inr (.inr a.2)),
          special t m w z l k a.1 a.2 q p u⟩
      · rw [ite_eq_right h] at l k a ⊢
        have i : Start (f.x j) (g.x j) ∨ Inv (f.x j) (g.x j) := by
          split at t
          · exact .inl t
          · exact .inr t
        exact ⟨mark l.2.1 (.inr (.inl a.2)),straight i m w z l k a.1 a.2 q p u⟩
  obtain ⟨m,i,r⟩ := aux (n+1) (Nat.le_refl _)
  rw [ite_eq_right (Nat.succ_ne_zero n)] at i
  have c := close (n+1) (Nat.le_refl _)
  obtain ⟨e,l⟩ := bottom i m (hf.v _ (Nat.le_refl _)) (hg.v _ (Nat.le_refl _))
    hf.bot hg.bot fixed.2.1 c.2 c.1
  exact ⟨(r e).1,l,fun j hj => (r e).2 j (by omega)⟩

end Tube
