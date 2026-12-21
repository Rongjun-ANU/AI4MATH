/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Spherical
import JFlat.Dart

/-! Transcribed from Boozer, foam-counterexample-v2.nb, webpaper4.
The static extraction and the source digest are recorded in the guide.
Lists use the notebook's one-based vertex and edge labels. -/
namespace JFlat.Disk.Notebook
open Spherical

def incidence : List (Nat × Nat) :=
  [(1,2),(1,5),(1,8),(2,3),(3,4),(4,5),(5,6),
   (6,7),(7,8),(8,9),(9,10),(10,2),(3,12),(4,14),
   (6,16),(7,18),(9,20),(10,22),(11,12),(12,13),(13,14),
   (14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(20,21),
   (21,22),(22,11),(23,24),(24,25),(25,26),(26,27),(27,28),
   (28,23),(11,23),(13,24),(15,25),(17,26),(19,27),(21,28)]

def bounded : List Ring :=
  [[1,4,5,6,2],[2,7,8,9,3],[1,3,10,11,12],
   [5,13,20,21,14],[6,14,22,23,15,7],[8,15,24,25,16],
   [9,16,26,27,17,10],[11,17,28,29,18],[4,12,18,30,19,13],
   [19,37,31,38,20],[21,38,32,39,22],[23,39,33,40,24],
   [25,40,34,41,26],[27,41,35,42,28],[29,42,36,37,30]]

def exterior : Ring := [36,35,34,33,32,31]

def ends (w : Web) (e : Nat) := w.zipIdx.filterMap fun (v,k) =>
  if (labels v).contains e then some (k+1) else none

def read (w : Web) := (List.range 42).map fun i => ends w (i+1)
def boundary (ij : Nat × Nat) := [min ij.1 ij.2,max ij.1 ij.2]

def orders (w : Web) : List Ring :=
  let m := (mesh w).getD default
  m.rims.map fun r => r.map m.id

/-- Face numbers in the order in which the least unused dart visits
the bounded faces. -/
def visits := [1,2,3,9,4,5,6,7,8,15,10,11,12,13,14]

def rotated (r s : Ring) : Ring :=
  let i := r.idxOf (s.headD 0)
  r.drop i ++ r.take i

def reroot (l : List Ring) : List Ring :=
  visits.zipIdx.map (fun (i,j) => rotated bounded[i-1]! l[j]!) ++ [exterior]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem marked_edge :
    (w4.flatMap labels).eraseDups.Perm ((List.range 42).map (·+1)) ∧
    read w4 = incidence.map boundary ∧ ends w4 4 = [2,3] ∧
    Dart.ends 4 = [25,20] ∧ (cut w4 4).map Prod.snd = some (1,12,13,5) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem faces :
    visits.Perm ((List.range 15).map (·+1)) ∧
    orders w4 = reroot (orders w4) ∧ (orders w4).getLast? = some exterior := by
  decide +kernel

def Matches (a : Input) :=
  let w := a.web[0]!
  a.mark = 4 ∧ a.ports = #[1,12,13,5] ∧ w = JFlat.w4 ∧
    read w = incidence.map boundary ∧ ends w a.mark = [2,3] ∧
    Dart.ends a.mark = [25,20] ∧ orders w = reroot (orders w) ∧
    (orders w).getLast? = some exterior

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem ports :
    let p := (corners w4 4).getD default
    p.1[0]! = w4 ∧ p.2 = #[1,12,13,5] := by
  decide +kernel

theorem from_source {t : Frame} {d : Quad} {b : Bool}
    (h : t.source w4 4 d b = true) : Matches t.input := by
  simp only [Frame.source,Bool.and_eq_true,beq_iff_eq] at h
  have p := ports
  rw [h.1.1.1.1.2] at p
  have a : t.input.web[0]! = w4 := p.1
  unfold Matches
  rw [a,h.1.1.1.1.1]
  exact ⟨rfl,p.2,rfl,marked_edge.2.1,marked_edge.2.2.1,marked_edge.2.2.2.1,
    faces.2.1,faces.2.2⟩

end JFlat.Disk.Notebook
