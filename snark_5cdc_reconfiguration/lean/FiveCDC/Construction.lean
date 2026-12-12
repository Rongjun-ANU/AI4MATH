-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.SmallBounds
import FiveCDC.Distinct
import FiveCDC.Petersen
namespace FiveCDC.Construction
abbrev Arc := Nat × Nat
def edges {n m : Nat} (e : Fin m → Fin n × Fin n) : List Arc :=
  (List.finRange m).map (fun i => ((e i).1.val,(e i).2.val))
def norm (a : Arc) := (min a.1 a.2,max a.1 a.2)
def rename (f : Nat → Nat) (l : List Arc) : List Arc := l.map fun (i,j) => (f i,f j)
def standard : List Arc := (List.range 5).flatMap fun i =>
  [(i,(i+1)%5),(i,i+5),(i+5,5+(i+2)%5)]
def flower (k : Nat) : List Arc := (List.range k).flatMap fun i =>
  let x := 4*i
  let y := 4*((i+1)%k)
  [(x+1,x),(x+1,x+2),(x+1,x+3),(x,y),
   (x+2,y+(if i+1=k then 3 else 2)),(x+3,y+(if i+1=k then 2 else 3))]
def reindexed (n : Nat) (f : Nat → Nat) (l r : List Arc) :=
  (∀ i : Fin n, f i.val < n) ∧ (∀ i j : Fin n, f i.val = f j.val → i = j) ∧
  ∀ x y : Fin n, norm (x.val,y.val) ∈ (rename f l).map norm ↔ norm (x.val,y.val) ∈ r.map norm
instance (n) (f) (l r) : Decidable (reindexed n f l r) := by unfold reindexed; infer_instance

-- Replace the occurrences of v in edge order, then attach the triangle.
def port (v n : Nat) (k : Nat) := if k = 0 then v else n+k-1
def expandList (v n : Nat) (l : List Arc) :=
  let a := l.zipIdx.map fun (e,j) =>
    let x := port v n (((l.take j).filter fun t => t.1 == v || t.2 == v).length)
    (if e.1 = v then x else e.1, if e.2 = v then x else e.2)
  a ++ [(v,n),(n,n+1),(n+1,v)]

def dot (x y : Nat) :=
  (standard.filter fun e => norm e != (0,1) && norm e != (x,y)) ++
  rename (· + 8) (standard.filter fun e => 1 < e.1 && 1 < e.2) ++
  [(0,12),(1,13),(x,10),(y,14)]
def join (l : List Arc) (a b : Arc) :=
  (l.flatMap fun e =>
    if norm e = a then [(e.1,18),(18,e.2)]
    else if norm e = b then [(e.1,19),(19,e.2)]
    else [e]) ++ [(18,19)]

set_option maxHeartbeats 5000000
theorem petersen : edges Outer.ends = standard ∧
    reindexed 10 (fun i => [0,8,2,4,9,7,5,6,3,1][i]?.getD 0) standard (edges P.ends) :=
  by decide +kernel
theorem expansions :
    edges FirstCut.ends = expandList 0 10 standard ∧
    edges NextCut.ends = expandList 5 12 (edges FirstCut.ends) ∧
    reindexed 12 (fun i => [0,1,2,6,10,5,7,8,11,4,9,3][i]?.getD 0) (flower 3) (edges FirstCut.ends) :=
  by decide +kernel
theorem blanusa : edges B1.ends = dot 7 9 ∧ edges B2.ends = dot 2 3 := by decide +kernel
theorem twenty :
    edges J.ends = flower 5 ∧
    edges S1.ends = join (edges B1.ends) (1,2) (0,12) ∧
    edges S2.ends = join (edges B1.ends) (0,12) (1,13) ∧
    edges S3.ends = join (edges B2.ends) (1,2) (0,12) ∧
    edges S4.ends = join (edges B2.ends) (0,5) (1,13) ∧
    edges S5.ends = join (edges B2.ends) (1,6) (0,12) := by decide +kernel
end FiveCDC.Construction
