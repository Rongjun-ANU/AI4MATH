/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import Mathlib.Tactic.Linarith

/-! Explicit local models in rectangular 3-balls over any linearly
ordered field. The two parameters run along a page and along the seam.
A theta patch is a triod times an interval. A square patch is a tree
with two trivalent vertices times an interval. -/
namespace JFlat.PL
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

abbrev Point (K : Type) := K × K × K

def unit (x : K) : Prop := 0 ≤ x ∧ x ≤ 1
def endpt (x : K) : Prop := x = 0 ∨ x = 1
def box (b : K) (p : Point K) : Prop :=
  -b ≤ p.1 ∧ p.1 ≤ b ∧ -1 ≤ p.2.1 ∧ p.2.1 ≤ 1 ∧ unit p.2.2
def wall (b : K) (p : Point K) : Prop :=
  p.1 = -b ∨ p.1 = b ∨ p.2.1 = -1 ∨ p.2.1 = 1 ∨ endpt p.2.2

def disk (s h : K) : Point K := (s+s-1,0,h)

inductive Arm | east | north | south deriving DecidableEq
def theta : Arm → K → K → Point K
  | .east, s, h => (s,0,h)
  | .north, s, h => (-s,s,h)
  | .south, s, h => (-s,-s,h)

inductive Sheet | leftTop | leftBase | bridge | rightTop | rightBase deriving DecidableEq
def square : Sheet → K → K → Point K
  | .leftTop, s, h => (-1-s,s,h)
  | .leftBase, s, h => (-1-s,-s,h)
  | .bridge, s, h => (s+s-1,0,h)
  | .rightTop, s, h => (1+s,s,h)
  | .rightBase, s, h => (1+s,-s,h)

def left : Sheet → K → Prop
  | .leftTop, s | .leftBase, s | .bridge, s => s = 0
  | _, _ => False

def right : Sheet → K → Prop
  | .rightTop, s | .rightBase, s => s = 0
  | .bridge, s => s = 1
  | _, _ => False

variable {s t h k : K}

theorem disk_inj : disk s h = disk t k ↔ s = t ∧ h = k := by
  simp [disk]
  grind

theorem disk_boundary (hs : unit s) (hh : unit h) :
    box 1 (disk s h) ∧ (wall 1 (disk s h) ↔ endpt s ∨ endpt h) := by
  simp [box,disk,wall,unit,endpt] at *
  grind

theorem theta_boundary (i : Arm) (hs : unit s) (hh : unit h) :
    box 1 (theta i s h) ∧ (wall 1 (theta i s h) ↔ s = 1 ∨ endpt h) := by
  cases i <;> simp [theta,box,wall,unit,endpt] at * <;> grind

theorem square_boundary (i : Sheet) (hs : unit s) (hh : unit h) :
    box 2 (square i s h) ∧
      (wall 2 (square i s h) ↔ (i ≠ .bridge ∧ s = 1) ∨ endpt h) := by
  cases i <;> simp [square,box,wall,unit,endpt] at * <;> grind

theorem theta_contact (i j : Arm) :
    theta i s h = theta j t k ↔ h = k ∧ ((i = j ∧ s = t) ∨ (s = 0 ∧ t = 0)) := by
  cases i <;> cases j <;> simp [theta] <;> grind

theorem square_contact (i j : Sheet) (hs : unit s) (ht : unit t) :
    square i s h = square j t k ↔ h = k ∧
    ((i = j ∧ s = t) ∨ (left i s ∧ left j t) ∨ (right i s ∧ right j t)) := by
  cases i <;> cases j <;> simp [square,left,right,unit] at * <;> grind

end JFlat.PL
