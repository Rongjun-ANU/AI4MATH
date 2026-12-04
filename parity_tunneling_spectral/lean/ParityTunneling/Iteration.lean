import ParityTunneling.Truncation

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Addresses of vertices and their local Tait frames after iterated replacement. -/

namespace ParityTunneling.Iteration
open Tait Tait.Truncation
open ParityTunneling.Truncation (localFrame)

def addresses : Nat → List (List Port)
  | 0 => [[]]
  | m+1 => (addresses m).map (0::·) ++ (addresses m).map (1::·) ++ (addresses m).map (2::·)

def descendants (expand : Bool) (m : Nat) : List (List Port) :=
  if expand then addresses m else [[]]

/-- A path records the successive corners of the inserted triangles. -/
def atAddress (f : Frame) : List Port → Frame
  | [] => f
  | i::is => atAddress (localFrame (insert true f) i) is

private theorem child_branch : ∀ (i : Port) (a b : Frame),
    branch (localFrame (insert true a) i) (localFrame (insert true b) i) = branch a b := by decide

theorem branch_at_address (p : List Port) (a b : Frame) :
    branch (atAddress a p) (atAddress b p) = branch a b := by
  induction p generalizing a b with
  | nil => rfl
  | cons i is ih => exact (ih _ _).trans (child_branch i a b)

theorem addresses_length (m : Nat) : (addresses m).length = 3^m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [addresses,ih,Nat.pow_succ]; omega

def vertices (vs : List V) (s : V → Bool) (m : Nat) : List (V × List Port) :=
  vs.flatMap fun v => (descendants (s v) m).map (v,·)

theorem vertex_count (vs : List V) (s : V → Bool) (m : Nat) :
    (vertices vs s m).length = (vs.filter (fun v => !s v)).length + 3^m * (vs.filter s).length := by
  induction vs with
  | nil => simp [vertices]
  | cons v vs ih =>
    change ((descendants (s v) m).map (v,·) ++ vertices vs s m).length = _
    cases h : s v <;> simp [h,descendants,ih,addresses_length,Nat.mul_succ] <;> omega

private theorem sum_constant (xs : List α) (n : Nat) :
    (xs.map fun _ => n).sum = xs.length*n := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]

def branching (vs : List V) (s : V → Bool) (m : Nat) (x y : V → Frame) : Nat :=
  ((vertices vs s m).map fun (v,p) => branch (atAddress (x v) p) (atAddress (y v) p)).sum

/-- Corollary 3.2. This counts the actual two lifted frames at every
descendant address for every depth and every choice of the protected set. -/
theorem branching_count (vs : List V) (s : V → Bool) (m : Nat) (x y : V → Frame) :
    branching vs s m x y =
      ((vs.filter fun v => !s v).map fun v => branch (x v) (y v)).sum +
      3^m * ((vs.filter s).map fun v => branch (x v) (y v)).sum := by
  induction vs with
  | nil => simp [branching, vertices]
  | cons v vs ih =>
    have part : branching (v::vs) s m x y =
        (descendants (s v) m).length * branch (x v) (y v) + branching vs s m x y := by
      unfold branching
      simp only [vertices, List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, branch_at_address, sum_constant]
    rw [part,ih]
    cases h : s v <;> simp [h,descendants,addresses_length,Nat.mul_add] <;> omega

end ParityTunneling.Iteration
