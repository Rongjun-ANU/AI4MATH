import HomologicalSnark.Rotations

/-! Exhaustive orientable rotations of the two labelled Blanusa graphs.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.RotationCensus
open Rotations BinarySubspaces

abbrev Edges := List (Nat × Nat)
abbrev Bits := BitVec 17

def target (e : Nat × Nat) (d : Nat) := if d%2 = 0 then e.2 else e.1
def reversed (bits : Bits) (v : Nat) := if v = 0 then false else bits.getLsbD (v-1)

structure Move where
  vertex : Nat
  positive : Option Nat
  negative : Option Nat
  deriving Inhabited

def moves (es : Edges) : Array Move := (Array.range (2*es.length)).map fun d =>
  ⟨target es[d/2]! d,nextDart es 0 d,nextDart es (BitVec.allOnes 17) d⟩

def advance (ms : Array Move) (bits : Bits) (d : Nat) : Option Nat := do
  let m ← ms[d]?
  if reversed bits m.vertex then m.negative else m.positive

private theorem depends_on_vertex {es : Edges} {d : Nat} {e} (hd : es[d/2]? = some e)
    {a b : Bits} (h : reversed a (target e d) = reversed b (target e d)) :
    nextDart es a d = nextDart es b d := by
  simp only [nextDart,hd,bind,Option.bind]
  unfold reversed target at h
  rw [h]

theorem advance_correct (es : Edges) (bits : Bits) {d : Nat} (hd : d < 2*es.length) :
    advance (moves es) bits d = nextDart es bits d := by
  have bound : d/2 < es.length := by omega
  let e := es[d/2]
  have he : es[d/2]? = some e := List.getElem?_eq_getElem bound
  have me : (moves es)[d]? =
      some ⟨target e d,nextDart es 0 d,nextDart es (BitVec.allOnes 17) d⟩ := by
    simp [moves,hd,e,bound]
  simp only [advance,me,bind,Option.bind]
  cases h : reversed bits (target e d) with
  | false =>
    apply depends_on_vertex he
    rw [h]; simp [reversed]
  | true =>
    apply depends_on_vertex he
    have hv : target e d ≠ 0 := fun eq => by simp [reversed,eq] at h
    have bit : bits.getLsbD (target e d-1) = true := by simpa [reversed,hv] using h
    have lt : target e d-1 < 17 := by
      apply Nat.lt_of_not_ge
      intro outside
      simp [BitVec.getLsbD_of_ge bits _ outside] at bit
    rw [h]
    simp only [reversed,ite_eq_right hv,BitVec.getLsbD_allOnes,decide_eq_true lt]

private def walk (next : Array Nat) : Nat → Nat → Nat → List Nat → Nat × List Nat
  | 0, _, seen, rev => (seen,rev.reverse)
  | fuel+1, d, seen, rev =>
    if seen.testBit d then (seen,rev.reverse)
    else walk next fuel next[d]! (seen ||| (1 <<< d)) (d::rev)

/-- Enumerate cycles of the dart successor in order of their least dart. The check
below verifies each partition, including every closing step, independently of this walk. -/
def trace (ms : Array Move) (bits : Bits) : Rotation := Id.run do
  let next := (Array.range ms.size).map fun d => (advance ms bits d).getD ms.size
  let mut seen := 0
  let mut faces := []
  for start in [:ms.size] do
    if !seen.testBit start then
      let (s,f) := walk next ms.size start seen []
      seen := s
      faces := f :: faces
  return ⟨bits,faces.reverse⟩

private def closed (ms : Array Move) (bits : Bits) : List Nat → Bool
  | [] => false
  | d::ds => ((d::ds).zip (ds++[d])).all fun (a,b) => advance ms bits a == some b

def checkTrace (ms : Array Move) (w : Rotation) :=
  w.faces.flatten.mergeSort == List.range ms.size && w.faces.all (closed ms w.bits)

theorem checked_trace {es : Edges} {w : Rotation} (h : checkTrace (moves es) w = true) :
    w.Traces es := by
  simp only [checkTrace,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  have eq : w.faces.flatten.mergeSort = List.range (2*es.length) := by simpa [moves] using h.1
  have perm : w.faces.flatten.Perm (List.range (2*es.length)) :=
    eq ▸ (List.mergeSort_perm _ _).symm
  have bound (d) (hd : d ∈ w.faces.flatten) := List.mem_range.mp (perm.mem_iff.mp hd)
  refine ⟨perm.nodup_iff.mpr List.nodup_range,bound,fun _ hd => perm.mem_iff.mpr hd,?_⟩
  intro f hf
  have hclosed := h.2 f hf
  cases f with
  | nil => exact hclosed
  | cons d ds =>
    apply List.all_eq_true.mpr
    rintro ⟨a,b⟩ hab
    have ha : a ∈ d::ds := List.of_mem_zip hab |>.1
    have step := List.all_eq_true.mp hclosed (a,b) hab
    simpa [advance_correct es w.bits (bound a (List.mem_flatten.mpr ⟨_,hf,ha⟩))] using step

def forbidden (fs : List (BitVec 27)) : Std.HashSet (BitVec 27) :=
  .ofList (fs.flatMap (fun a => fs.flatMap (fun b => fs.map (fun c => a ^^^ b ^^^ c))))

def good (bad : Std.HashSet (BitVec 27)) (w : Rotation) :=
  (sums w.boundaries).all fun x => !bad.contains x

theorem good_exact {fs : List (BitVec 27)} {G : Presentation 27} (fsExact : ∀ z, z ∈ fs ↔ G.Factor z)
    (w : Rotation) : good (forbidden fs) w = true ↔ w.Avoids G := by
  have hit (x : BitVec 27) : (forbidden fs).contains x = true ↔ G.Forbidden x := by
    simp only [forbidden,Std.HashSet.contains_iff_mem,Std.HashSet.mem_ofList,List.contains_iff_mem,
      List.mem_flatMap,List.mem_map,fsExact,Presentation.Forbidden]
    constructor
    · rintro ⟨a,ha,b,hb,c,hc,eq⟩; exact ⟨a,b,c,ha,hb,hc,eq⟩
    · rintro ⟨a,b,c,ha,hb,hc,eq⟩; exact ⟨a,ha,b,hb,c,hc,eq⟩
  simp only [good,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Rotation.Avoids]
  exact ⟨fun yes z hz h => yes z hz ((hit z).mpr h),fun yes z hz h => yes z hz ((hit z).mp h)⟩

structure Census where
  valid : Bool
  /-- Indexed by face count. Each pair counts all rotations and the sum-free ones. -/
  rows : Array (Nat × Nat)
  five : List Nat
  deriving BEq, DecidableEq, Repr

def record (ms : Array Move) (bad : Std.HashSet (BitVec 27)) (acc : Census) (i : Nat) : Census :=
  let w := trace ms (BitVec.ofNat 17 i)
  let f := w.faces.length
  let sf := good bad w
  ⟨acc.valid && f < acc.rows.size && checkTrace ms w,
   acc.rows.modify f (fun (total,favourable) => (total+1,favourable+sf.toNat)),
   if f = 5 && sf then i::acc.five else acc.five⟩

def censusOn (es : Edges) (fs : List (BitVec 27)) (indices : List Nat) : Census :=
  let result := indices.foldl (record (moves es) (forbidden fs)) ⟨true,Array.replicate 10 (0,0),[]⟩
  ⟨result.valid,result.rows,result.five.reverse⟩

@[irreducible] def assignments (n : Nat) : List Nat := List.range (2^n)
def census (es : Edges) (fs : List (BitVec 27)) := censusOn es fs (assignments 17)

private theorem contains_index (b : BitVec n) : b.toNat ∈ assignments n := by
  unfold assignments
  exact List.mem_range.mpr b.isLt

private theorem fold_valid (ms : Array Move) (bad : Std.HashSet (BitVec 27))
    (xs : List Nat) (acc : Census) (h : (xs.foldl (record ms bad) acc).valid = true) :
    acc.valid = true ∧ ∀ i ∈ xs, checkTrace ms (trace ms (BitVec.ofNat 17 i)) = true := by
  induction xs generalizing acc with
  | nil => exact ⟨h,by simp⟩
  | cons i xs ih =>
    obtain ⟨ok,tail⟩ := ih (record ms bad acc i) h
    simp only [record,Bool.and_eq_true] at ok
    exact ⟨ok.1.1,List.forall_mem_cons.mpr ⟨ok.2,tail⟩⟩

private theorem index_traced {es : Edges} {fs} (indices : List Nat)
    (ok : (censusOn es fs indices).valid = true) (b : Bits) (mem : b.toNat ∈ indices) :
    (trace (moves es) b).Traces es := by
  apply checked_trace
  let initial : Census := ⟨true,Array.replicate 10 (0,0),[]⟩
  change (indices.foldl (record (moves es) (forbidden fs)) initial).valid = true at ok
  have all := fold_valid (moves es) (forbidden fs) indices initial ok
  have h := all.2 b.toNat mem
  simpa using h

theorem all_rotations_traced {es : Edges} {fs} (ok : (census es fs).valid = true) (b : Bits) :
    (trace (moves es) b).Traces es := index_traced (assignments 17) ok b (contains_index b)

private theorem mem_five (ms : Array Move) (bad : Std.HashSet (BitVec 27)) (xs : List Nat)
    (acc : Census) (i : Nat) : i ∈ (xs.foldl (record ms bad) acc).five ↔
    i ∈ acc.five ∨ (i ∈ xs ∧ (trace ms (BitVec.ofNat 17 i)).faces.length = 5 ∧
      good bad (trace ms (BitVec.ofNat 17 i)) = true) := by
  induction xs generalizing acc with
  | nil => simp
  | cons j xs ih =>
    rw [List.foldl_cons,ih]
    simp only [record,List.mem_cons]
    split <;> simp_all only [Bool.and_eq_true,decide_eq_true_eq,List.mem_cons] <;> grind

theorem favourable_five_iff {es : Edges} {fs : List (BitVec 27)} {G}
    (fsExact : ∀ z, z ∈ fs ↔ G.Factor z) (b : Bits) :
    b.toNat ∈ (census es fs).five ↔ (trace (moves es) b).faces.length = 5 ∧ (trace (moves es) b).Avoids G := by
  simp only [census,censusOn,List.mem_reverse,mem_five,List.not_mem_nil,false_or,contains_index,
    true_and,BitVec.ofNat_toNat,good_exact fsExact]
  simp

end HomologicalSnark.RotationCensus
