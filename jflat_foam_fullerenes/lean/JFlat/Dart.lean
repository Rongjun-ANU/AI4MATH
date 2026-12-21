/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Compare

/-! The separate dart witness printed in Remark 5.3. Indices in the
rotation are zero-based. The disk paths use the positive labels of w4.
Every relabeled patch is checked against the current cyclic rotation. -/
namespace JFlat.Disk.Dart

def adjacency : Web := [
  (5,6,1),(7,2,0),(3,1,8),(2,9,4),(3,10,5),
  (4,11,0),(17,12,0),(13,1,12),(14,2,13),(3,14,15),
  (4,15,16),(16,17,5),(18,7,6),(8,7,19),(9,8,20),
  (9,21,10),(10,22,11),(11,23,6),(23,24,12),(20,13,24),
  (14,19,25),(15,25,22),(16,21,26),(26,18,17),(27,19,18),
  (21,20,27),(22,27,23),(25,24,26)]

def vertices : List Nat := [27,25,20,19,24,18,23,26,22,21,9,14,8,13,7,12,6,17,11,16,10,15,3,2,1,0,5,4]

def ends (i : Nat) := w4.zipIdx.filterMap fun (v,k) =>
  if (labels v).contains i then some vertices[k]! else none

def adjacent (x e : Nat) : Nat :=
  ((ends e).erase x).headD 99

def relabel : Bool :=
  vertices.mergeSort (· ≤ ·) == List.range 28 &&
  (edges w4).all (fun i => (ends i).length == 2 && (ends i).Nodup) &&
  w4.zipIdx.all (fun (v,k) =>
    let x := vertices[k]!
    let f := adjacent x
    cyclic (f v.1,f v.2.1,f v.2.2) adjacency[x]!) &&
  ends 4 == [25,20] && ends 34 == [0,5] && ends 40 == [6,0]

def markedZip : Path := [
  ⟨[4],[13,12,5,1],0⟩,
  ⟨[6,2,1],[14,7,3],0⟩,
  ⟨[12,18,30,19],[20,11,29,37],0⟩,
  ⟨[29,42,36],[31,28,35],0⟩,
  ⟨[35,28,27,41],[34,31,17,26],0⟩,
  ⟨[33,32,31],[40,39,38],0⟩,
  ⟨[24,23,39,40],[25,15,22,38],0⟩,
  ⟨[22,21],[11,14],0⟩,
  ⟨[16,8,15],[17,9,7],0⟩,
  ⟨[17,10,9],[7,11,3],0⟩,
  ⟨[7,11],[3,3],3⟩]
def firstProbe : Path := [
  ⟨[34],[40,41,33,35],0⟩,
  ⟨[40,26,25],[24,27,16],0⟩,
  ⟨[31,36,33,32],[38,37,42,39],0⟩,
  ⟨[20,19,37],[21,13,30],0⟩,
  ⟨[14,5,13,21],[22,6,4,30],0⟩,
  ⟨[4,12,18],[29,1,11],0⟩,
  ⟨[15,7,6,23],[24,8,2,39],0⟩,
  ⟨[16,8],[27,9],0⟩,
  ⟨[2,1,29],[28,3,11],0⟩,
  ⟨[28,9,3],[11,17,10],0⟩,
  ⟨[17,10],[11,11],11⟩]
def secondProbe : Path := [
  ⟨[40],[33,24,34,25],0⟩,
  ⟨[24,23,39],[32,15,22],0⟩,
  ⟨[41,26,25],[35,27,16],0⟩,
  ⟨[32,22,21,38],[31,15,14,20],0⟩,
  ⟨[14,5,13],[19,6,4],0⟩,
  ⟨[28,27,35,42],[29,17,16,36],0⟩,
  ⟨[16,8,15],[37,9,7],0⟩,
  ⟨[18,11,17],[30,12,10],0⟩,
  ⟨[37,30,10,9],[7,19,12,3],0⟩,
  ⟨[7,6],[4,2],0⟩,
  ⟨[3,2],[1,1],1⟩]

def src (i : Fin 4) : Word :=
  ⟨markedZip.tail, [[0,0,2],[0,1,1],[1,0,1],[1,1,0]][i.val]!⟩
def test (i : Fin 4) : Word :=
  ⟨if i.val < 2 then firstProbe else secondProbe,
    if i.val % 2 == 0 then [0,0,1] else [0,1,0]⟩

def printed : Bits := #[5,14,1,2]
def read (t : Frame) (j : Nat) (u : Word) := t.observe j ⟨[u],false⟩

def prepared (t : Frame) (i : Fin 4) : Bool :=
  let a := src i
  let b := test i
  a.valid t.input.web[3]! false && b.valid t.input.web[0]! true &&
  (Word.mk markedZip a.dots).valid t.input.web[0]! true &&
  (read t 3 a).degree == 0 && (read t 0 b).degree == -1 &&
  decide (t.saddle 3 (read t 3 a) = read t 0 ⟨markedZip,a.dots⟩)

def checkedFrame (t : Frame) : Bool :=
  (List.finRange 4).all (prepared t) &&
  (List.finRange 4).all fun j => (List.finRange 4).all fun i =>
    agreesBit (t.saddle 3 (read t 3 (src j))) (read t 0 (test i))
      ((bitsAt printed j.val).testBit i.val)

def confirm : Bool :=
  relabel && rankOK 4 4 4 printed &&
  match wFrames with
  | some (_,t,u) => checkedFrame t && checkedFrame u
  | none => false

theorem printed_replay : confirm = true := by native_decide

theorem orientation :
    vertices.Perm (List.range 28) ∧
    (∀ v ∈ w4.zipIdx, let x := vertices[v.2]!
      let f := adjacent x
      cyclic (f v.1.1,f v.1.2.1,f v.1.2.2) adjacency[x]! = true) ∧
    ends 4 = [25,20] ∧ ends 34 = [0,5] ∧ ends 40 = [6,0] := by
  have a := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp printed_replay).1).1
  simp only [relabel,Bool.and_eq_true,beq_iff_eq] at a
  obtain ⟨⟨⟨⟨⟨s,_⟩,rot⟩,m⟩,f⟩,g⟩ := a
  refine ⟨?_,fun v h => List.all_eq_true.mp rot v h,m,f,g⟩
  rw [← s]
  exact (List.mergeSort_perm _ _).symm

end JFlat.Disk.Dart
