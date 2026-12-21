-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Distances
namespace FiveCDC.Parallel
variable {m : Nat}
def separated (w : Nat) (C : Matrix (Fin m)) :=
  ∀ i j : Col, i < j → allOn w (compareCols (ones w) (slot C i) (slot C j) 0)
instance (w : Nat) (C : Matrix (Fin m)) : Decidable (separated w C) :=
  by unfold separated; infer_instance
def hitsAt (w : Nat) (k : List Nat) (d delta : Nat) :=
  count d (w-delta) (sameAt w k delta)
def collisions (w : Nat) (D : Record) (keys : List Nat) (d : Nat) :=
  let k := keys.map (route D.switches)
  hitsAt (10*w) k d 1 + hitsAt (10*w) k d 2 + hitsAt (10*w) k d 3

-- Direct pair test for the small baselines, including repeated empty slots.
def trio (C : Matrix (Fin m)) (r : Nat) (i : Ten) :=
  (List.finRange 3).map (fun b => value r (slot C (firstThree i b)))
def near (C : Matrix (Fin m)) (r s : Nat) :=
  (List.finRange 10).any (fun i => (List.finRange 10).any (fun j => trio C r i == trio C s j))
def pairs (w : Nat) (C : Matrix (Fin m)) :=
  Graph.addAll (fun r : Fin w => Graph.addAll (fun s : Fin w =>
    if r < s ∧ near C r.val s.val then 1 else 0))
end FiveCDC.Parallel
