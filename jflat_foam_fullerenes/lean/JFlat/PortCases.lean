/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PortPattern
import JFlat.Weights

/-! Classify the local extensions of any exterior assignment, including
assignments with no extension. Each active class has one directed edge. -/
namespace JFlat.Disk.Transfer

theorem central_unique {i j x y : Fin 3} (u : triple x i j) (v : triple y i j) : x = y := by
  unfold triple at *
  omega

theorem two_pairs (a b c d : Fin 3) :
    (∃ k : Fin 3, triple k a b ∧ triple k c d) ↔
    a ≠ b ∧ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
  revert a b c d
  unfold triple
  decide

def Active (p : Ports) (j : Fin 4) : Prop :=
  match j.val with
  | 0 => p.a = p.c ∧ p.b = p.d ∧ p.a ≠ p.b
  | 1 => p.a = p.b ∧ p.c = p.d ∧ p.a ≠ p.c
  | 2 => p.a = p.b ∧ p.b = p.c ∧ p.c = p.d
  | _ => p.a = p.d ∧ p.b = p.c ∧ p.a ≠ p.b

theorem four (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide

theorem split_at (p : Ports) (j : Fin 4) :
    Fits p j ↔ Active p (j-1) ∨ Active p j := by
  rcases four j with rfl|rfl|rfl|rfl <;>
    simp [Fits,Active,two_pairs,show (0:Fin 4)-1 = 3 by decide,
      show (2:Fin 4)-1 = 1 by decide,show (3:Fin 4)-1 = 2 by decide] <;> grind

theorem unique_edge {p : Ports} {i j : Fin 4} (h : Active p i) (k : Active p j) : i = j := by
  rcases four i with rfl|rfl|rfl|rfl <;> rcases four j with rfl|rfl|rfl|rfl <;>
    simp [Active] at * <;> grind

theorem local_edge {p : Ports} {j : Fin 4} (a : Active p j) (i : Fin 4) :
    Fits p i ↔ i = j ∨ i = j+1 := by
  rw [split_at]
  constructor
  · rintro (u|u)
    · exact .inr (sub_eq_iff_eq_add.mp (unique_edge u a))
    exact .inl (unique_edge u a)
  rintro (rfl|rfl)
  · exact .inr a
  exact .inl (by simpa using a)

theorem plus (i : Fin 4) : i+1 ≠ i ∧ i+1+1 ≠ i := by revert i; decide

theorem shared (p : Ports) (j : Fin 4) : Fits p j ∧ Fits p (j+1) ↔ Active p j := by
  constructor
  · rintro ⟨v,w⟩
    rcases (split_at p (j+1)).mp w with a|a
    · simpa using a
    exact False.elim (((local_edge a j).mp v).elim (plus j).1.symm (plus j).2.symm)
  exact fun a => ⟨(local_edge a _).mpr (.inl rfl),(local_edge a _).mpr (.inr rfl)⟩

theorem occurs (p : Ports) (i : Fin 4) (h : Fits p i) : ∃! j, Active p j := by
  rcases (split_at p i).mp h with k|k <;> exact ⟨_,k,fun _ l => unique_edge l k⟩

end JFlat.Disk.Transfer
