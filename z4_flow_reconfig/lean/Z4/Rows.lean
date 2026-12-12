-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Init
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
namespace Tube
structure Point where
  s : Bool
  l : Bool
  r : Bool
structure Row where
  a : Point
  b : Point
  c : Point
  d : Point
  e : Point

def Vt (x : Point) := x.l = false ∧ x.r = false
def OK (x : Row) :=
  (x.a.l = false ∨ x.a.r = false) ∧
  (x.b.l = false ∨ x.b.r = false) ∧
  (x.c.l = false ∨ x.c.r = false) ∧
  (x.d.l = false ∨ x.d.r = false) ∧
  (x.e.l = false ∨ x.e.r = false)
def Near (x y : Row) :=
  ((x.a.l = y.a.l ∧ x.a.r = y.a.r) ∨ (x.a.s = true ↔ y.a.s = true)) ∧
  ((x.b.l = y.b.l ∧ x.b.r = y.b.r) ∨ (x.b.s = true ↔ y.b.s = true)) ∧
  ((x.c.l = y.c.l ∧ x.c.r = y.c.r) ∨ (x.c.s = true ↔ y.c.s = true)) ∧
  ((x.d.l = y.d.l ∧ x.d.r = y.d.r) ∨ (x.d.s = true ↔ y.d.s = true)) ∧
  ((x.e.l = y.e.l ∧ x.e.r = y.e.r) ∨ (x.e.s = true ↔ y.e.s = true))
def Vert (x y : Row) :=
  ((Vt x.a ↔ Vt y.a) ∧ (Vt x.a ∨ ¬(x.a.s = true ↔ y.a.s = true))) ∧
  ((Vt x.b ↔ Vt y.b) ∧ (Vt x.b ∨ ¬(x.b.s = true ↔ y.b.s = true))) ∧
  ((Vt x.c ↔ Vt y.c) ∧ (Vt x.c ∨ ¬(x.c.s = true ↔ y.c.s = true))) ∧
  ((Vt x.d ↔ Vt y.d) ∧ (Vt x.d ∨ ¬(x.d.s = true ↔ y.d.s = true))) ∧
  ((Vt x.e ↔ Vt y.e) ∧ (Vt x.e ∨ ¬(x.e.s = true ↔ y.e.s = true)))
def Cap (x : Row) := OK x ∧
  (x.a.l = x.b.r ∧ (x.a.l = true ∨ ¬(x.a.s = true ↔ x.b.s = true))) ∧
  (x.b.l = x.c.r ∧ (x.b.l = true ∨ ¬(x.b.s = true ↔ x.c.s = true))) ∧
  (x.c.l = x.d.r ∧ (x.c.l = true ∨ ¬(x.c.s = true ↔ x.d.s = true))) ∧
  (x.d.l = x.e.r ∧ (x.d.l = true ∨ ¬(x.d.s = true ↔ x.e.s = true))) ∧
  (x.e.l = x.a.r ∧ (x.e.l = true ∨ ¬(x.e.s = true ↔ x.a.s = true)))
def Band (x y : Row) := OK x ∧ OK y ∧
  (x.a.l = y.a.l ∧ (x.a.l = true ∨ ¬(x.a.s = true ↔ y.a.s = true))) ∧
  (x.a.r = y.b.r ∧ (x.a.r = true ∨ ¬(x.a.s = true ↔ y.b.s = true))) ∧
  (x.b.l = y.b.l ∧ (x.b.l = true ∨ ¬(x.b.s = true ↔ y.b.s = true))) ∧
  (x.b.r = y.c.r ∧ (x.b.r = true ∨ ¬(x.b.s = true ↔ y.c.s = true))) ∧
  (x.c.l = y.c.l ∧ (x.c.l = true ∨ ¬(x.c.s = true ↔ y.c.s = true))) ∧
  (x.c.r = y.d.r ∧ (x.c.r = true ∨ ¬(x.c.s = true ↔ y.d.s = true))) ∧
  (x.d.l = y.d.l ∧ (x.d.l = true ∨ ¬(x.d.s = true ↔ y.d.s = true))) ∧
  (x.d.r = y.e.r ∧ (x.d.r = true ∨ ¬(x.d.s = true ↔ y.e.s = true))) ∧
  (x.e.l = y.e.l ∧ (x.e.l = true ∨ ¬(x.e.s = true ↔ y.e.s = true))) ∧
  (x.e.r = y.a.r ∧ (x.e.r = true ∨ ¬(x.e.s = true ↔ y.a.s = true)))
def Roll (y : Row) : Row := ⟨y.d,y.e,y.a,y.b,y.c⟩
def Lid (x : Row) := Vt x.a ∧ x.b.l = true ∧ x.c.r = true ∧ x.d.l = true ∧ x.e.r = true
def Plain (x : Row) := Vt x.a ∧ x.b.l = true ∧ x.c.l = true ∧ x.d.l = true ∧ x.e.l = true
def Left (x : Row) := Vt x.a ∧ x.b.l = true ∧ x.c.r = true ∧ x.d.r = true ∧ x.e.r = true
def Right (x : Row) := Vt x.a ∧ x.b.r = true ∧ x.c.r = true ∧ x.d.r = true ∧ x.e.l = true

def M0 (y : Row) := Vt y.a ∧ ¬Vt y.b ∧ ¬Vt y.c ∧ ¬Vt y.d ∧ ¬Vt y.e
def M5 (y : Row) := ¬Vt y.a ∧ ¬Vt y.b ∧ Vt y.c ∧ ¬Vt y.d ∧ ¬Vt y.e
def M6 (y : Row) := Vt y.a ∧ Vt y.b ∧ Vt y.c ∧ ¬Vt y.d ∧ ¬Vt y.e
def M9 (y : Row) := ¬Vt y.a ∧ ¬Vt y.b ∧ ¬Vt y.c ∧ Vt y.d ∧ ¬Vt y.e
def M24 (y : Row) := Vt y.a ∧ ¬Vt y.b ∧ ¬Vt y.c ∧ Vt y.d ∧ Vt y.e
def M17 (y : Row) := ¬Vt y.a ∧ ¬Vt y.b ∧ ¬Vt y.c ∧ ¬Vt y.d ∧ Vt y.e
def S0 (x : Row) := ¬(x.a.s = true ↔ x.b.s = true) ∧ ¬(x.c.s = true ↔ x.b.s = true) ∧ (x.d.s = true ↔ x.b.s = true) ∧ (x.e.s = true ↔ x.b.s = true)
def S1 (x : Row) := ¬(x.a.s = true ↔ x.b.s = true) ∧ (x.c.s = true ↔ x.b.s = true) ∧ ¬(x.d.s = true ↔ x.b.s = true) ∧ (x.e.s = true ↔ x.b.s = true)
def S2 (x : Row) := (x.a.s = true ↔ x.b.s = true) ∧ (x.c.s = true ↔ x.b.s = true) ∧ ¬(x.d.s = true ↔ x.b.s = true) ∧ (x.e.s = true ↔ x.b.s = true)
def S3 (x : Row) := (x.a.s = true ↔ x.b.s = true) ∧ (x.c.s = true ↔ x.b.s = true) ∧ (x.d.s = true ↔ x.b.s = true) ∧ ¬(x.e.s = true ↔ x.b.s = true)
def S4 (x : Row) := (x.a.s = true ↔ x.b.s = true) ∧ ¬(x.c.s = true ↔ x.b.s = true) ∧ ¬(x.d.s = true ↔ x.b.s = true) ∧ ¬(x.e.s = true ↔ x.b.s = true)
def S5 (x : Row) := (x.a.s = true ↔ x.b.s = true) ∧ ¬(x.c.s = true ↔ x.b.s = true) ∧ (x.d.s = true ↔ x.b.s = true) ∧ (x.e.s = true ↔ x.b.s = true)
def S6 (x : Row) := ¬(x.a.s = true ↔ x.b.s = true) ∧ ¬(x.c.s = true ↔ x.b.s = true) ∧ ¬(x.d.s = true ↔ x.b.s = true) ∧ ¬(x.e.s = true ↔ x.b.s = true)

def Start (x y : Row) :=
  (S0 x ∧ (M0 y ∨ M5 y ∨ M6 y)) ∨ (S1 x ∧ (M0 y ∨ M9 y ∨ M24 y))
def Inv (x y : Row) :=
  (S2 x ∧ (M0 y ∨ M17 y)) ∨ (S3 x ∧ M0 y) ∨ (S4 x ∧ M0 y) ∨
  (S5 x ∧ (M0 y ∨ M9 y ∨ M17 y)) ∨ (S0 x ∧ M0 y) ∨ (S6 x ∧ (M0 y ∨ M17 y))

end Tube
