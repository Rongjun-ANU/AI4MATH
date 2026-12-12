-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import SnarkCovers.Local

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical
variable {k n : Nat}

open Four
def dup (x : Row 4) : C := if freq x 0 = 2 then 0 else if freq x 1 = 2 then 1 else 2
def pick (x : Row 4) (a : C) : Fin 4 :=
  if x 0 = a then 0 else if x 1 = a then 1 else if x 2 = a then 2 else 3
def class4 (x : Row 4) := cls (pick x (dup x + 1)) (pick x (dup x + 2))
def dir (x y : Row 4) := plus (dup x) (dup y)
def start4 : Row 4 := ![1,2,0,0]

def choices : List (Word 4) := [false,true].flatMap fun a =>
  [false,true].flatMap fun b => [false,true].flatMap fun c =>
  [false,true].map fun d => ![a,b,c,d]
def send (x : Row 4) (m : Word 4) : Row 4 := fun j => turn (x j) (m j)
def kids (x : Row 4) := (choices.map (send x)).filter fun y => decide (step x y)
def frame (x y : Row 4) := (dir x y, sign4 x y, class4 y)
def targets (q : Q) : List (Bool × Bool × Q) :=
  [(true,true,q), (false,false,q), (true,false,(branch q true).1),
    (true,false,(branch q true).2), (false,true,(branch q false).1),
    (false,true,(branch q false).2)]
def verified4 (x : Row 4) : Prop := ((kids x).map (frame x)).Perm (targets (class4 x)) ∧
    (kids x).all (fun y => decide (dup x ≠ dup y ∧ dup (spoke x y) = third (dup x) (dup y))) = true
instance dv (x : Row 4) : Decidable (verified4 x) := by unfold verified4; infer_instance

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem verified : ∀ a b c d : C, good ![a,b,c,d] → verified4 ![a,b,c,d] := by
  decide +kernel
