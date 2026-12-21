-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import SnarkCovers.Transfer
namespace SnarkCovers.Six
open Transfer

-- Six labelled tokens, initially on 001122. List order is token order.
abbrev C := Fin 3
def balanced (t : List C) : Bool :=
  t.count 0 == 2 && t.count 1 == 2 && t.count 2 == 2

-- A row with two different entries is encoded by the missing colour.
def code (x y : C) : C := if x = y then x else 0 - x - y

def classify : List C → Nat
  | [a,b,c,d,e,f] =>
    let odd := code c d == code a b + 2
    if a == b && c == d && e == f then (if odd then 0 else 4)
    else if a != b && c != d && e != f then (if odd then 1 else 2)
    else 3
  | _ => 5

-- A bit per colour chooses the first token's direction, reversed for the second.
def send (dir : C → Bool) : List C → List C
  | [] => []
  | x::xs => (x + (if dir x then 1 else 2)) ::
      send (fun y => if y == x then !(dir y) else dir y) xs

def children (t : List C) : List (List C) :=
  [false,true].flatMap fun x =>
    [false,true].flatMap fun y =>
      [false,true].map fun z =>
        send (fun i => if i == 0 then x else if i == 1 then y else z) t

def histogram (r : List Nat) : V :=
  ⟨r.count 0, r.count 1, r.count 2, r.count 3, r.count 4⟩

def row : Nat → V
  | 0 => ⟨0,8,0,0,0⟩
  | 1 => ⟨1,1,3,3,0⟩
  | 2 => ⟨0,3,1,3,1⟩
  | 3 => ⟨0,2,2,4,0⟩
  | _ => ⟨0,0,8,0,0⟩

def dot (p v : V) := p.a*v.a + p.b*v.b + p.c*v.c + p.d*v.d + p.e*v.e
def atClass (v : V) : Nat → Nat
  | 0 => v.a
  | 1 => v.b
  | 2 => v.c
  | 3 => v.d
  | _ => v.e

theorem collapse (i : Nat) (v : V) :
    dot (row i) v = atClass (step6 0 v) i := by
  match i with
  | 0 | 1 | 2 | 3 | _+4 => simp [dot, row, atClass, step6]

def test (t : List C) : Bool :=
  !balanced t || (histogram ((children t).map classify) == row (classify t) &&
    (children t).all balanced &&
    ((classify t == 0) == (t == [0,0,2,2,1,1] || t == [1,1,0,0,2,2] || t == [2,2,1,1,0,0])))

set_option maxHeartbeats 8000000 in
theorem check_rows : ∀ a b c d e f : Fin 3, test [a,b,c,d,e,f] = true := by
  decide +kernel
end SnarkCovers.Six
