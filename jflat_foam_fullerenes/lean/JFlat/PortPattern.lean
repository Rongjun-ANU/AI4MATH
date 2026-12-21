/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Four

/-! Four ordered exterior colors. The central edge must have the same
third color at both vertices. The other two corners are smoothings. -/
namespace JFlat.Disk.Transfer

structure Ports where
  a : Fin 3
  b : Fin 3
  c : Fin 3
  d : Fin 3
deriving DecidableEq

def triple (a b c : Fin 3) : Prop := a ≠ b ∧ b ≠ c ∧ a ≠ c

def Fits (p : Ports) (j : Fin 4) : Prop :=
  match j.val with
  | 0 => ∃ k : Fin 3, triple k p.a p.b ∧ triple k p.c p.d
  | 1 => ∃ k : Fin 3, triple k p.d p.a ∧ triple k p.b p.c
  | 2 => p.a = p.b ∧ p.c = p.d
  | _ => p.a = p.d ∧ p.b = p.c

def Ports.colors (p : Ports) : List Nat := [p.a.val,p.b.val,p.c.val,p.d.val]

end JFlat.Disk.Transfer
