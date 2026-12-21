-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Fullerene.Graph

namespace Fullerene.Sign
set_option maxHeartbeats 0
set_option maxRecDepth 32768

variable {p q n a : Nat} {u v : Word} {e : Tile}

def CoversBoth (p n q : Nat) := ∀ a ∈ states p q, ∀ s : Bool,
  ∃ u, Fibre p n a u ∧ seam u = s

def Inside (p n q : Nat) := ∀ a ∈ states p q, ∀ {u v}, Fibre p n a u →
  Fibre p n a v → seam u = seam v → Chain (Fibre p n a) 8 u v

def Whole (p n q : Nat) (s : Bool) := ∀ {u v}, Sec p n q u → Sec p n q v →
  seam u = s → seam v = s → Chain (Sec p n q) 8 u v

def reachB (p d q : Nat) :=
  (states p q).all fun a => [false,true].all fun s =>
    (fibreList p d q a).any fun u => seam u == s

theorem bit (s : Bool) : s ∈ [false,true] := by cases s <;> simp

theorem reach (hp : Width p) (h : reachB p n q = true) : CoversBoth p n q := by
  intro a ha s
  have t := List.all_eq_true.mp (List.all_eq_true.mp h a ha) s (bit s)
  obtain ⟨u,hu,e⟩ := List.any_eq_true.mp t
  obtain ⟨g,j⟩ := List.mem_filter.mp hu
  exact ⟨u,⟨((mem_prefixes hp).mp g).1,eq_of_beq j⟩,eq_of_beq e⟩

def splitList (p n q a : Nat) (s : Bool) :=
  (fibreList p n q a).filter fun w => seam w == s

def check (p n q : Nat) (f : Nat → Bool → Cert) :=
  (states p q).all fun a => [false,true].all fun s =>
    tree 8 (splitList p n q a s) (f a s)

theorem base {f} (hp : Width p) (h : check p n q f = true) : Inside p n q := by
  intro a ha u v hu hv eq
  let S := fun w => Fibre p n a w ∧ seam w = seam u
  have ok := List.all_eq_true.mp (List.all_eq_true.mp h a ha) _ (bit (seam u))
  have spec (w : Word) : w ∈ splitList p n q a (seam u) ↔ S w := by
    simp only [splitList,fibreList,List.mem_filter,mem_prefixes hp,beq_iff_eq,S,Fibre]
    exact ⟨fun k => ⟨⟨k.1.1.1,k.1.2⟩,k.2⟩,
      fun k => ⟨⟨⟨k.1.1,by rw [k.1.2,(mem_states.mp ha).2]⟩,k.1.2⟩,k.2⟩⟩
  exact (tree_ok spec ok (u:=u) (v:=v) ⟨hu,rfl⟩ ⟨hv,eq.symm⟩).mono
    (fun _ x => x.1) (Nat.le_refl _)

def byBit (p q n : Nat) (s : Bool) := (words p q n).filter fun w => seam w == s

theorem whole_of {c s} (hp : Width p) (pass : tree 8 (byBit p q n s) c = true) :
    Whole p n q s := by
  intro x y hx hy a b
  have spec (w : Word) : w ∈ byBit p q n s ↔ Sec p n q w ∧ seam w = s := by
    simp only [byBit,List.mem_filter,mem_words hp,beq_iff_eq]
  exact (tree_ok spec pass (u:=x) (v:=y) ⟨hx,a⟩ ⟨hy,b⟩).mono
    (fun _ t => t.1) (Nat.le_refl _)

end Fullerene.Sign
