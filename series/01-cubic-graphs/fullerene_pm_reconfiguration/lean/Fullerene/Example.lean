-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Fullerene.Incidence
namespace Fullerene.Example

/-- One C6 belt, width three. A port has a private leaf. The cap's
    leaf-edge mask must be 111 and its vertical-hole mask must agree. -/
def leafCap (t : Tile) := t.h = 7 ∧ t.d = t.h

def P (u : Word) := ∃ x z y : Tile, u = [x,z,y] ∧ leafCap x ∧ leafCap y ∧
  z.d = y.d ∧ RingDegree 3 x.d z

def cap : Tile := ⟨7,7⟩
def A : Word := [cap,⟨7,7⟩,cap]
def B : Word := [cap,⟨7,448⟩,cap]

theorem masks_unique {z : Tile} (hz : z.d = 7) (h : RingDegree 3 7 z) :
    z = ⟨7,7⟩ ∨ z = ⟨7,448⟩ := by
  obtain ⟨l,r,s,t⟩ := h
  obtain ⟨_,e⟩ := split_bits.mp s
  obtain ⟨f,g⟩ := degree_bits.mp t
  rw [hz,e] at f
  rw [e] at g
  have test : (List.range 8).all (fun i =>
    let b := (7 : Nat) ^^^ i
    !((7 == (b ||| shift 3 i)) && ((b &&& shift 3 i) == 0)) || i == 0 || i == 7) = true := by
    decide +kernel
  have u := List.all_eq_true.mp test _ (List.mem_range.mpr l)
  simp only [← f,g,beq_self_eq_true,Bool.and_self,Bool.not_true,Bool.false_or,
    Bool.or_eq_true,beq_iff_eq] at u
  cases z with
  | mk d h =>
    dsimp at *
    subst d
    rcases u with a|a
    · rw [a,Nat.xor_zero] at e
      right
      have : h = 448 := by omega
      rw [this]
    · rw [a,Nat.xor_self] at e
      left
      have : h = 7 := by omega
      rw [this]

theorem two {w} : P w ↔ w = A ∨ w = B := by
  constructor
  · rintro ⟨⟨a,b⟩,z,⟨c,d⟩,rfl,⟨h,i⟩,⟨j,k⟩,e,r⟩
    dsimp at *
    subst a c b d
    rcases masks_unique e r with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl|rfl)
    · exact ⟨cap,⟨7,7⟩,cap,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,by
        rw [RingDegree,degree_bits,degree_bits]; decide⟩
    · exact ⟨cap,⟨7,448⟩,cap,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,by
        rw [RingDegree,degree_bits,degree_bits]; decide⟩

theorem counterexample : (∀ w, P w → holes w = 3) ∧ Exact P P 6 ∧ (6 < 4*2) := by
  have a : P A := two.mpr (.inl rfl)
  have b : P B := two.mpr (.inr rfl)
  have d : dist A B = 6 := by decide
  have ne : A ≠ B := by decide
  have edge : Single P A B := ⟨ne,fun _ h _ => two.mp h⟩
  refine ⟨?_,⟨⟨A,a⟩,?_,.inr (by decide),?_⟩,by decide⟩
  · intro w hw
    rcases two.mp hw with rfl|rfl <;> decide
  · intro x y hx hy
    rcases two.mp hx with rfl|rfl <;> rcases two.mp hy with rfl|rfl
    · exact .stay a
    · exact .flip a b edge (by omega)
    · exact .flip b a ⟨Ne.symm ne,fun _ h _ => (two.mp h).symm⟩ (by rw [dist_symm,d]; decide)
    · exact .stay b
  · intro L h
    apply Classical.byContradiction
    intro lt
    apply ne
    refine (h a b).invariant id ?_
    intro x y hx hy e
    rcases two.mp hx with rfl|rfl <;> rcases two.mp hy with rfl|rfl
    · rfl
    · omega
    · rw [dist_symm] at e; omega
    · rfl

end Fullerene.Example
