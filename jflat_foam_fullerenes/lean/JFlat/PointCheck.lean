/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Scalar64
import JFlat.FramePaths
import JFlat.Push
import JFlat.Cells

/-! Two-point witnesses. The packed pivot search only proposes indices.
Recompute the entries from the uncompressed two-colour cell records.
Check products over the field itself, including a left inverse to the
restricted Gram and a factorization of all thirty columns at y. -/
namespace JFlat.Disk.Points
open Scalar64 Matrix Roots

abbrev K := Scalar64
abbrev V := Fin 180 → K
abbrev M (m n : ℕ) := Matrix (Fin m) (Fin n) K
local instance : Inhabited K := ⟨0⟩

structure Point where
  a : K
  b : K
  c : K

def x : Point := ⟨word 2, word 48, word 17⟩
def y : Point := ⟨word 1, word 59, word 58⟩

def Point.symm (p : Point) :=
  (p.a+p.b+p.c, p.a*p.b+p.b*p.c+p.c*p.a, p.a*p.b*p.c)

def Point.color (p : Point) (k : ℕ) := if k % 3 = 0 then p.a else if k % 3 = 1 then p.b else p.c

def Point.marks (p : Point) (ds : List (ℕ × ℕ)) :=
  (ds.map fun a => (p.color a.1)^a.2).prod

def factor (v : K) := (v^32)⁻¹

def Point.term (p : Point) (u : Term) :=
  (factor (p.b+p.c))^u.c0 * (factor (p.a+p.c))^u.c1 *
    (factor (p.a+p.b))^u.c2 * p.marks u.dots

def Point.total (p : Point) (l : List Term) : K := (l.map p.term).sum

def entry (p : Point) (w : Word) (c : Paint) : K :=
  p.total (record w.dots (Cells.readCells w.path c))

variable {m n k : ℕ}

/-- Keep data, not a function which recomputes the table upon each access. -/
abbrev Table (m n : ℕ) := Vector (Vector K n) m

@[noinline] def tabulate (A : M m n) : Table m n :=
  Vector.ofFn fun i => Vector.ofFn (A i)

def matrix (v : Table m n) : M m n := Matrix.of fun i j => v[i][j]

theorem tabulate_eq (A : M m n) : matrix (tabulate A) = A := by
  ext i j
  simp [tabulate,matrix]

def equal (A B : M m n) :=
  (List.finRange m).all fun i => (List.finRange n).all fun j => decide (A i j = B i j)

theorem equal_iff {A B : M m n} : equal A B = true ↔ A = B := by
  simp only [equal,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq]
  exact ⟨fun h => Matrix.ext h,fun e i j => by rw [e]⟩

def times (A : M m k) (B : M k n) : M m n :=
  Matrix.of fun i j => ((List.finRange k).map fun r => A i r * B r j).sum

theorem times_eq (A : M m k) (B : M k n) : times A B = A * B := by
  rw [times]
  ext i j
  rw [Matrix.of_apply,← List.sum_toFinset _ (List.nodup_finRange k),List.toFinset_finRange]
  rfl

/-- Candidate left inverse via row reduction. If a pivot is missing
the subsequent identity test rejects the candidate. -/
@[noinline] def proposal (A : M m n) : Table n m := Id.run do
  let mut rows := Array.ofFn fun i : Fin m =>
    (Array.ofFn (A i)) ++ (Array.ofFn fun j : Fin m => if i = j then (1:K) else 0)
  for j in [:n] do
    let mut r := j
    for i in [j:m] do
      if (rows[i]!)[j]! ≠ 0 then
        r := i
        break
    if r ≥ m || (rows[r]!)[j]! = 0 then return tabulate 0
    let s := ((rows[r]!)[j]!)⁻¹
    let pivot := rows[r]!.map (s * ·)
    rows := (rows.set! r rows[j]!).set! j pivot
    for i in [:m] do
      if i != j then
        let a := (rows[i]!)[j]!
        if a ≠ 0 then
          rows := rows.set! i (rows[i]!.zipWith (fun b c => b - a*c) pivot)
  return Vector.ofFn fun i => Vector.ofFn fun j => (rows[i.val]!)[n+j.val]!

def full (A : M m n) :=
  let T := tabulate A
  let L := proposal (matrix T)
  equal (times (matrix L) (matrix T)) 1

def basisAt (a : Input) (pred : Col → Bool) : Array (Word × Col) :=
  let ws := (decorated a.web[0]! true |>.zip a.samples[0]!).filter fun z => pred z.2
  (indep 180 (ws.map fun z => z.2.x)).map fun i => ws[i]!

structure Sample where
  even : Fin 120 → Word
  neg : Fin 30 → Word
  takeY : Fin 29 → Fin 30

def sample (a : Input) : Sample :=
  let even := basisAt a (fun z => z.deg % 2 == 0)
  let neg := basisAt a (fun z => z.deg < 0 && z.deg % 2 == 1)
  let sub := indep 180 (neg.map fun z => z.2.y)
  ⟨fun i => even[i.val]!.1,fun i => neg[i.val]!.1,fun i => Fin.ofNat 30 sub[i.val]!⟩

def firstTen (i : Fin 10) : Fin 30 := i.castLE (by decide)

def vectors (cs : Array Paint) (p : Point) (w : Fin n → Word) : M 180 n :=
  Matrix.of fun i j => entry p (w j) cs[i.val]!

def evidence (E : M 180 120) (X Y : M 180 30) (pick : Fin 29 → Fin 30) :=
  let e := tabulate E
  let v := tabulate Y
  let B := (matrix v).submatrix id pick
  let L := proposal B
  let R := tabulate (times (matrix L) (matrix v))
  full (times (matrix e)ᵀ (matrix e)) && full X && equal (times (matrix L) B) 1 &&
    equal (times B (matrix R)) (matrix v) && full ((matrix v).submatrix id firstTen)

def valid (w : Web) (ps : List Path) (u : Word) :=
  u.valid w true && Spherical.Fixed.appears ps u.path

def check (a : Input) (s : Sample) : Bool :=
  let w := a.web[0]!
  let ps := paths w true
  let cs := a.colors[0]!
  cs.size == 180 && cs == enumerate w && marked.contains (w,true) &&
    ((List.finRange 120).all fun i => valid w ps (s.even i) && (s.even i).deg % 2 == 0) &&
    ((List.finRange 30).all fun i => valid w ps (s.neg i) &&
      decide ((s.neg i).deg < 0 ∧ (s.neg i).deg % 2 = 1)) &&
    ((List.finRange 10).all fun i => (s.neg (firstTen i)).deg == -3) &&
    evidence (vectors cs x s.even) (vectors cs x s.neg) (vectors cs y s.neg) s.takeY

def run : Option (Frame × Frame × Frame) → Bool
  | some (t,_,_) => check t.input (sample t.input)
  | _ => false

theorem checked : run wFrames = true := by native_decide

end JFlat.Disk.Points
