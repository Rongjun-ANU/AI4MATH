/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnScreen
import JFlat.Notebook

/-! Recover the cyclically ordered labelled drawing in the actual
projection. The plane has a choice of orientation, common to all four
corners. The directed exterior sides have every other vertex strictly
to the right in this orientation. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary
open Rays
variable {w : Web} {s : ℤ} {r : Ring}

def pt (w : Web) (i : ℕ) := node w false 0 i

def far (w : Web) (i e : ℕ) := neighbor ((mesh w).getD default) i e

def link (w : Web) (e i j : ℕ) :=
  let t := ends ((mesh w).getD default) e
  (t == (i,j) || t == (j,i)) && i != j && i < w.length && j < w.length &&
    (labels w[i]!).contains e && (labels w[j]!).contains e

def turnAt (w : Web) (i j k : ℕ) :=
  side (direction (pt w j) (pt w i)) (direction (pt w k) (pt w i))

def order3 (a b c : ℤ) :=
  a != 0 && b != 0 && c != 0 && ((0 < a && 0 < b) || (0 < b && 0 < c) || (0 < c && 0 < a))

def checkAt (w : Web) (s : ℤ) (i : ℕ) :=
  let v := w[i]!
  let a := far w i v.1
  let b := far w i v.2.1
  let c := far w i v.2.2
  0 < (pt w i).d &&
    ((labels v).all fun e => (edges w).contains e && link w e i (far w i e)) &&
    order3 (s * turnAt w i a b) (s * turnAt w i b c) (s * turnAt w i c a)

def walk (w : Web) := (window w).map (·/3)

def rimLabel (w : Web) (ij : ℕ × ℕ) :=
  ((labels w[ij.1]!).find? fun e => far w ij.1 e == ij.2).getD 0

def edgeTest (w : Web) (s : ℤ) (ij : ℕ × ℕ) :=
  let (i,j) := ij
  link w (rimLabel w ij) i j &&
    (List.range w.length).all fun k => k == i || k == j || s * turnAt w i j k < 0

def test (w : Web) (s : ℤ) (r : Ring) :=
  ((List.range w.length).all (checkAt w s)) &&
    ((edges w).all fun e =>
      let t := ends ((mesh w).getD default) e
      link w e t.1 t.2) &&
    (walk w).Nodup && ((cyclicPairs (walk w)).map (rimLabel w) == r) &&
    (cyclicPairs (walk w)).all (edgeTest w s)

def all (a : Input) (s : ℤ) (r : Ring) :=
  (List.range 4).all fun j => test a.web[j]! s r

def pentagon : Ring := [3,5,7,9,1]
def hexagon : Ring := Notebook.exterior

theorem all_drawings :
    (all (baseInput JFlat.c30 15) 1 pentagon && all (baseInput JFlat.w4 4) 1 hexagon) = true := by
  native_decide

end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary
