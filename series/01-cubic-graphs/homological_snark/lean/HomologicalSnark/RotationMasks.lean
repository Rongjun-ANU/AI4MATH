import HomologicalSnark.CutElimination
import HomologicalSnark.BlanusaCoordinates
import HomologicalSnark.RotationOrbits
import HomologicalSnark.LabelledIncidence

/-! A second rotation census evaluated by the kernel. The two sides of
edge e differ by x_e. The corner from a to b differs by x_a in the
reference order and by x_b in the reverse order.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.RotationMasks
open Rotations BlanusaCensus BinarySubspaces TruthMasks CutElimination

abbrev Vertex := Fin 18
abbrev Point := Fin 27 × Fin 2
def address (s : Point) := 2 * s.1.val + s.2.val
def pointAt (d : Nat) : Point := (Fin.ofNat 27 (d/2), Fin.ofNat 2 d)

theorem point_address (s : Point) : pointAt (address s) = s := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := s
  apply Prod.ext <;> apply Fin.ext <;> simp [address,pointAt,Fin.ofNat] <;> omega

abbrev Order := Point → Point
abbrev Origin := Point → Vertex

def firstNext (s : Point) := pointAt ([
  18,2,20,4,22,6,24,16,15,21,25,12,19,14,23,17,46,8,48,11,1,50,3,13,5,52,
  40,28,42,44,39,32,41,34,45,36,53,38,43,49,51,31,27,37,47,33,7,29,0,30,9,26,10,35][address s]?.getD 0)

def secondNext (s : Point) := pointAt ([
  18,20,22,4,24,16,15,8,21,10,25,12,19,14,23,17,46,6,48,11,50,7,52,13,3,9,
  40,28,42,44,39,32,41,34,45,36,53,38,43,49,51,31,27,37,47,33,5,29,0,30,1,26,2,35][address s]?.getD 0)

def originOne (s : Point) : Vertex := firstIncidence.ends s.1 s.2
def originTwo (s : Point) : Vertex := secondIncidence.ends s.1 s.2

def corner (v : Origin) (t : Order) (s : Point) : Row :=
  ⟨address s,address (t s),[⟨(v s).val,s.1.val,(t s).1.val⟩]⟩

def across (e : Fin 27) : Row := ⟨address (e,0),address (e,1),[⟨0,e.val,e.val⟩]⟩

def system (v : Origin) (t : Order) : List Row :=
  ((List.finRange 27).flatMap fun e => [corner v t (e,0),corner v t (e,1)]) ++
    (List.finRange 27).map across

def forms (v : Origin) (t : Order) := compileRows (system v t).length (system v t)

def combine (p : Forms) (u : V) (j : Nat) : List X → List Nat
  | [] => rows p 0
  | x::xs =>
    let r := combine p u (j+1) xs
    if u.getLsbD j then join (rows p x) r else r

theorem combine_eq (p u j) (bs : List X) :
    combine p u j bs = rows p (expand u j bs) := by
  induction bs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    rw [combine,expand]
    simp only [ih,join_rows]
    split <;> rfl

def inner (p : Forms) (c : Chart) (u : V) := combine p u 0 c.basis
def hits (p : Forms) (c : Chart) (z : X) :=
  ((vectors 9).map fun u => allowed (inner p c u)) ++
    (vectors 9).map fun u => allowed (join (rows p z) (inner p c u))

def misses (p : Forms) (c : Chart) :=
  anyMask (((vectors 9).filter fun u => !has c.pool u).map fun u => allowed (inner p c u))

def supported (p : Forms) (c : Chart) (z : X) (g : Nat) :=
  select (2^(10-2*g)) (digits (hits p c z))

def successful (p : Forms) (c : Chart) (z : X) (g : Nat) :=
  supported p c z g &&& (full ^^^ misses p c)

def table (p : Forms) (c : Chart) (z : X) :=
  [1,2,3,4,5].map fun g => (population (supported p c z g),population (successful p c z g))

def left := forms originOne firstNext
def right := forms originTwo secondNext

def orbitMask := mark (RotationOrbits.classes.flatten.map BitVec.toNat)

end HomologicalSnark.RotationMasks
