-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Z4.Circuit
import Z4.Rows
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace Tube
open Classical
noncomputable section
structure Digit where
  low : Prop
  high : Prop
def digit (x : Point) : Digit := ⟨¬Vt x, Vt x ∨ x.s = false⟩
def parity (p q : Prop) := ¬(p ↔ q)
def plus (x y : Digit) : Digit :=
  ⟨parity x.low y.low, parity (parity x.high y.high) (x.low ∧ y.low)⟩
def value (d : Digit) : Int := (if d.low then 1 else 0) + (if d.high then 2 else 0)
theorem adder (x y : Digit) : value (plus x y) = (value x + value y)%4 := by
  by_cases p : x.low <;> by_cases q : y.low <;> by_cases r : x.high <;> by_cases s : y.high <;>
    simp [value,plus,parity,p,q,r,s]

def total (x : Row) := plus (plus (digit x.a) (digit x.b))
    (plus (digit x.c) (plus (digit x.d) (digit x.e)))
def zero (x : Row) := ¬(total x).low ∧ ¬(total x).high
def flux (x : Row) := value (digit x.a) + value (digit x.b) + value (digit x.c) +
  value (digit x.d) + value (digit x.e)
theorem bits (x : Row) : zero x ↔ flux x % 4 = 0 := by
  have z (d : Digit) : (¬d.low ∧ ¬d.high) ↔ value d = 0 := by
    unfold value
    by_cases p : d.low <;> by_cases q : d.high <;> simp [p,q]
  unfold zero
  rw [z]
  unfold total flux
  rw [adder,adder,adder,adder]
  omega

-- Matched ends have equal signs throughout a pure segment.
def dry (x y : Row) := Band x y ∧
  (x.a.l = true → (x.a.s = true ↔ y.a.s = true)) ∧
  (x.a.r = true → (x.a.s = true ↔ y.b.s = true)) ∧
  (x.b.l = true → (x.b.s = true ↔ y.b.s = true)) ∧
  (x.b.r = true → (x.b.s = true ↔ y.c.s = true)) ∧
  (x.c.l = true → (x.c.s = true ↔ y.c.s = true)) ∧
  (x.c.r = true → (x.c.s = true ↔ y.d.s = true)) ∧
  (x.d.l = true → (x.d.s = true ↔ y.d.s = true)) ∧
  (x.d.r = true → (x.d.s = true ↔ y.e.s = true)) ∧
  (x.e.l = true → (x.e.s = true ↔ y.e.s = true)) ∧
  (x.e.r = true → (x.e.s = true ↔ y.a.s = true))
def seam (x y : Row) := Vert x y ∧
  (Vt x.a → (x.a.s = true ↔ y.a.s = true)) ∧
  (Vt x.b → (x.b.s = true ↔ y.b.s = true)) ∧
  (Vt x.c → (x.c.s = true ↔ y.c.s = true)) ∧
  (Vt x.d → (x.d.s = true ↔ y.d.s = true)) ∧
  (Vt x.e → (x.e.s = true ↔ y.e.s = true))

theorem fourBelts (a b c d e f g h : Row) (ab : dry a b) (bc : seam b c)
    (cd : dry c d) (de : seam d e) (ef : dry e f) (fg : seam f g) (gh : dry g h) :
    flux a % 4 ≠ 0 := by
  intro z
  have u := (bits a).mpr z
  clear z
  unfold dry seam Band Vert OK zero total plus digit parity Vt at *
  try dsimp only at *
  cut_sat
end
end Tube
