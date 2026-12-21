-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Iteration

/-! Petersen graph as KG(5,2). Vertices are two-subsets of {0,...,4}, in
lexicographic order, and edges are disjoint pairs, in lexicographic order. -/
namespace FiveCDC.P
abbrev V := Fin 10
abbrev E := Fin 15
abbrev M := BitVec 15
abbrev Index := Bool × Fin 25

def ends (e : E) : V × V :=
  match e.val with
  | 0 => (0,7)
  | 1 => (0,8)
  | 2 => (0,9)
  | 3 => (1,5)
  | 4 => (1,6)
  | 5 => (1,9)
  | 6 => (2,4)
  | 7 => (2,6)
  | 8 => (2,8)
  | 9 => (3,4)
  | 10 => (3,5)
  | 11 => (3,7)
  | 12 => (4,9)
  | 13 => (5,8)
  | _ => (6,7)

def tri (a b c : E) (i : Port) : E :=
  match i.val with
  | 0 => a | 1 => b | _ => c
def star (u : V) : Port → E :=
  match u.val with
  | 0 => tri 0 1 2
  | 1 => tri 3 4 5
  | 2 => tri 6 7 8
  | 3 => tri 9 10 11
  | 4 => tri 6 9 12
  | 5 => tri 3 10 13
  | 6 => tri 4 7 14
  | 7 => tri 0 11 14
  | 8 => tri 1 8 13
  | _ => tri 2 5 12

theorem incidence : ∀ u : V, ∀ e : E,
    (∃ i, star u i = e) ↔ (ends e).1 = u ∨ (ends e).2 = u := by decide +kernel

def petersen : Code E where
  even x := ∀ v, (x (star v 0) ^^ x (star v 1) ^^ x (star v 2)) = false
  nil := fun _ => rfl
  plus := by
    intro x y hx hy a
    exact (show ∀ a b c d e f : Bool, (a ^^ b ^^ c) = false → (d ^^ e ^^ f) = false →
      ((a ^^ d) ^^ (b ^^ e) ^^ (c ^^ f)) = false by decide) _ _ _ _ _ _ (hx a) (hy a)

theorem isStar (u : V) : Star petersen (star u) := fun _ h => h u
theorem covered : Covered petersen := by
  intro e
  obtain ⟨i,h⟩ := (incidence (ends e).1 e).mpr (.inl rfl)
  exact ⟨star _,isStar _,i,h⟩

def bits (m : M) : Bits E := fun i => m[i.val]
theorem bits_inj : Function.Injective bits :=
  fun _ _ h => BitVec.eq_of_getElem_eq fun i hi => congrFun h ⟨i,hi⟩
theorem bits_xor (m n : M) : bits (m ^^^ n) = addB (bits m) (bits n) := by
  funext i; simp [bits,addB]
theorem bits_zero : bits 0 = zeroB := by funext i; simp [bits,zeroB]

def pick (z : ℕ) (i : ℕ) : M := BitVec.ofNat 15 (z >>> (i*15))
-- Four blocks, indexed by coordinates 0 and 1. The four remaining free
-- coordinates are 3,4,6,7. Every entry is checked at all ten stars.
def row (a b : Bool) (r : Fin 16) : M :=
  pick (if a then (if b then 591580826029884975594138442764641233889245579075272182917609794959682563 else 398418708399253818667907527568424360237367455409027622413084541884733957)
        else (if b then 674554279249247743862759773974061324558341381991846017917451326901925382 else 94474789223842414222302135572471448029053256438351390429460394535026688)) r.val

def code4 (x : Bits E) : Fin 16 :=
  ⟨(x 3).toNat + 2*(x 4).toNat + 4*(x 6).toNat + 8*(x 7).toNat,
    by have h : ∀ b : Bool, b.toNat ≤ 1 := by decide
       have := h (x 3); have := h (x 4); have := h (x 6); have := h (x 7); omega⟩

def evenTest (m : M) := ∀ v : V,
  (bits m (star v 0) ^^ bits m (star v 1) ^^ bits m (star v 2)) = false
instance (m : M) : Decidable (evenTest m) := by unfold evenTest; infer_instance

set_option maxHeartbeats 8000000 in
theorem row_check : ∀ a b : Bool, ∀ r : Fin 16,
    evenTest (row a b r) ∧ bits (row a b r) 0 = a ∧ bits (row a b r) 1 = b ∧
    code4 (bits (row a b r)) = r := by decide +kernel

private theorem fixLast {a b c d e f : Bool} (x : (a ^^ b ^^ c) = false)
    (y : (d ^^ e ^^ f) = false) (h : a = d) (k : b = e) : c = f := by
  subst d e
  exact (show ∀ a b c f : Bool, (a ^^ b ^^ c) = false →
    (a ^^ b ^^ f) = false → c = f by decide) _ _ _ _ x y

theorem unique_row (x y : Bits E) (hx : petersen.even x) (hy : petersen.even y)
    (k₀ : x 0 = y 0) (k₁ : x 1 = y 1) (hc : code4 x = code4 y) : x = y := by
  have f : ∀ a b c d e f g h : Bool,
      a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat =
      e.toNat + 2*f.toNat + 4*g.toNat + 8*h.toNat →
      a = e ∧ b = f ∧ c = g ∧ d = h := by decide +kernel
  obtain ⟨k₃,k₄,k₆,k₇⟩ := f (x 3) (x 4) (x 6) (x 7) (y 3) (y 4) (y 6) (y 7) (congrArg Fin.val hc)
  have perm (z : Bits E) (he : petersen.even z) (a : V) :
      (z (star a 0) ^^ z (star a 2) ^^ z (star a 1)) = false := by
    simpa only [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm] using he a
  have k2 : x 2 = y 2 := fixLast (hx 0) (hy 0) k₀ k₁
  have k5 : x 5 = y 5 := fixLast (hx 1) (hy 1) k₃ k₄
  have k12 : x 12 = y 12 := fixLast (hx 9) (hy 9) k2 k5
  have k9 : x 9 = y 9 := fixLast (perm x hx 4) (perm y hy 4) k₆ k12
  have k8 : x 8 = y 8 := fixLast (hx 2) (hy 2) k₆ k₇
  have k14 : x 14 = y 14 := fixLast (hx 6) (hy 6) k₄ k₇
  have k11 : x 11 = y 11 := fixLast (perm x hx 7) (perm y hy 7) k₀ k14
  have k10 : x 10 = y 10 := fixLast (perm x hx 3) (perm y hy 3) k9 k11
  have k13 : x 13 = y 13 := fixLast (hx 5) (hy 5) k₃ k10
  funext e; fin_cases e <;> assumption

theorem encode (x : Bits E) (h : petersen.even x) :
    ∃ r, x = bits (row (x 0) (x 1) r) := by
  obtain ⟨a,b,c,d⟩ := row_check (x 0) (x 1) (code4 x)
  exact ⟨_,unique_row _ _ h a b.symm c.symm d.symm⟩

end FiveCDC.P
