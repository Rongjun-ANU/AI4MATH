import HomologicalSnark.NamedCoordinates
import HomologicalSnark.Rotations
import HomologicalSnark.BoundarySpan

/-! Petersen rotations of genus two, up to reversing every vertex order.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.PetersenCensus
open Rotations BinarySubspaces NamedExamples

/-- The order at vertex zero is fixed. The nine remaining binary choices
select the two cyclic orders of the three darts at each vertex. -/
abbrev Bits := BitVec 9

def normalize (b : Bool × Bits) := if b.1 then ~~~b.2 else b.2

def reverseOrders (b : Bool × Bits) : Bool × Bits := (!b.1,~~~b.2)

theorem normalize_iff (x y : Bool × Bits) :
    normalize x = normalize y ↔ x = y ∨ reverseOrders x = y := by
  obtain ⟨a,x⟩ := x
  obtain ⟨b,y⟩ := y
  cases a <;> cases b <;> simp [normalize,reverseOrders] <;> grind

def widen (b : Bits) : BitVec 17 := b.setWidth 17

private def nextTable : Array (Nat × Nat × Nat) :=
  #[(1,2,22),(0,9,9),(2,4,24),(1,22,1),(3,6,26),(2,24,3),
    (4,8,28),(3,26,5),(0,20,20),(4,28,7),(7,12,25),(5,19,21),
    (9,14,29),(7,25,11),(6,16,23),(9,29,13),(8,18,27),(6,23,15),
    (5,21,10),(8,27,17),(5,10,19),(0,0,0),(6,15,16),(1,1,2),
    (7,11,12),(2,3,4),(8,17,18),(3,5,6),(9,13,14),(4,7,8)]

private def quick (b : BitVec 17) (d : Nat) : Nat :=
  let m := nextTable[d]!
  if b.getLsbD (m.1-1) then m.2.2 else m.2.1

private def endpoint (d : Nat) :=
  let e := petersenEdges[d/2]!
  if d%2 = 0 then e.2 else e.1

private theorem quick_sound (b : BitVec 17) (d : Nat) (hd : d < 30) :
    nextDart petersenEdges b d = some (quick b d) := by
  have data : ∀ i : Fin 30, nextTable[i.val]!.1 = endpoint i.val ∧
      nextTable[i.val]!.1 < 10 ∧
      nextDart petersenEdges 0 i.val = some nextTable[i.val]!.2.1 ∧
      nextDart petersenEdges (BitVec.allOnes 17) i.val = some nextTable[i.val]!.2.2 :=
    by decide +kernel
  obtain ⟨atV,small,pos,neg⟩ := data ⟨d,hd⟩
  have h : d/2 < petersenEdges.length := by change d/2 < 15; omega
  let v := nextTable[d]!.1
  have step (a : BitVec 17) (eq : b.getLsbD (v-1) = a.getLsbD (v-1)) :
      nextDart petersenEdges b d = nextDart petersenEdges a d := by
    simp only [nextDart,List.getElem?_eq_getElem h,bind,Option.bind]
    change b.getLsbD (nextTable[d]!.1-1) = a.getLsbD (nextTable[d]!.1-1) at eq
    change nextTable[d]!.1 = endpoint d at atV
    rw [atV] at eq
    simp only [endpoint,getElem!_pos petersenEdges (d/2) h] at eq
    rw [eq]
  simp only [quick]
  split
  next bit =>
    rw [step (BitVec.allOnes 17)]
    · exact neg
    rw [bit,BitVec.getLsbD_allOnes]
    have bound : nextTable[d]!.1 < 10 := small
    unfold v
    simp [show nextTable[d]!.1-1 < 17 by omega]
  next bit =>
    rw [step 0]
    · exact pos
    simp [v,Bool.eq_false_iff.mpr bit]

private def fastClosed (b : BitVec 17) : List Nat → Bool
  | [] => false
  | d::ds => ((d::ds).zip (ds++[d])).all fun pair => quick b pair.1 == pair.2

private def walk (b : Bits) : Nat → Nat → Nat → List Nat → Nat × List Nat
  | 0,_,seen,out => (seen,out.reverse)
  | n+1,d,seen,out =>
    if seen.testBit d then (seen,out.reverse)
    else walk b n (quick (widen b) d)
      (seen ||| (1 <<< d)) (d::out)

private def cycles (b : Bits) : List Nat → Nat → List (List Nat)
  | [],_ => []
  | d :: ds,seen =>
    if seen.testBit d then cycles b ds seen
    else let step := walk b 30 d seen []; step.2 :: cycles b ds step.1

def trace (b : Bits) : Rotation := ⟨widen b,cycles b (List.range 30) 0⟩

/-- Masks use the edge order of the Petersen presentation. -/
def boundaries (w : Rotation) : List (BitVec 15) :=
  w.faces.map fun face => face.foldl (fun x d => x ^^^ BitVec.twoPow 15 (d/2)) 0

private def forbidden : List (BitVec 15) :=
  [0x3ff,0x3eda,0x5f4d,0x6d76,0x75ab,0x7ab5,0x6268,0x5053,
    0x488e,0x4790,0x31c4,0x2919,0x2607,0x1b22,0x143c,0xce1]

private theorem mem_forbidden (z : BitVec 15) : z ∈ forbidden ↔ petersen.Forbidden z := by
  have verified : forbidden.Perm (tripleSums petersenFactors) := by decide +kernel
  rw [verified.mem_iff]
  simp only [tripleSums,List.mem_eraseDups,List.mem_flatMap,List.mem_map,petersen_exact.1]
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,e⟩; exact ⟨a,b,c,ha,hb,hc,e⟩
  · rintro ⟨a,b,c,ha,hb,hc,e⟩; exact ⟨a,ha,b,hb,c,hc,e⟩

def good (w : Rotation) := (sums (boundaries w)).all fun z => !forbidden.contains z

theorem good_iff (w : Rotation) :
    good w = true ↔ SumFreeClasses petersen (boundaries w) := by
  simp only [good,sum_free_classes_iff,List.all_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,List.contains_iff_mem,mem_forbidden]

def genus (w : Rotation) := (2 + petersenEdges.length - petersen.stars.length - w.faces.length)/2

private def occupied : List Nat → Nat
  | [] => 0
  | d::ds => (1 <<< d) ||| occupied ds

private theorem occupied_iff (ds : List Nat) (d : Nat) :
    (occupied ds).testBit d = true ↔ d ∈ ds := by
  induction ds with
  | nil => simp [occupied]
  | cons i ds ih =>
    simp only [occupied,Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,Nat.one_mul,
      Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    rw [eq_comm (a := i)]

private theorem perm_of_cover {xs ys : List Nat} (nd : xs.Nodup)
    (sub : xs ⊆ ys) (len : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have e : ys = [] := List.eq_nil_of_length_eq_zero len.symm
    rw [e]
  | cons x xs ih =>
    have hx := sub List.mem_cons_self
    have h : xs.Perm (ys.erase x) := by
      apply ih (List.nodup_cons.mp nd).2
      · intro z hz
        have ne : z ≠ x := fun e => (List.nodup_cons.mp nd).1 (e ▸ hz)
        exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem x hz))
      rw [List.length_erase_of_mem hx,← len,List.length_cons]
      omega
    exact (h.cons x).trans (List.perm_cons_erase hx).symm

def valid (w : Rotation) :=
  (w.faces.flatten.length == 30 && occupied w.faces.flatten == 2^30-1) &&
  w.faces.all (fastClosed w.bits) &&
  decide (2 * genus w + w.faces.length = 7) &&
  ((boundaries w).all fun z => petersen.stars.all fun s => (0::s.pairs).contains (z &&& s.mask))

theorem valid_sound {w : Rotation} (ok : valid w = true) :
    w.Traces petersenEdges ∧ 2 * genus w + w.faces.length = 7 ∧
      ∀ z ∈ boundaries w, petersen.IsCycle z := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq,
    List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨size,mask⟩,closed⟩,euler⟩,cycles⟩ := ok
  have sub : List.range 30 ⊆ w.faces.flatten := by
    intro d hd
    rw [← occupied_iff,mask,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (List.mem_range.mp hd)
  have perm := perm_of_cover List.nodup_range sub (by rw [List.length_range,size])
  have bound (d) (hd : d ∈ w.faces.flatten) := List.mem_range.mp (perm.mem_iff.mpr hd)
  refine ⟨⟨perm.nodup_iff.mp List.nodup_range,bound,fun _ h => sub h,?_⟩,euler,cycles⟩
  intro f hf
  have h := closed f hf
  cases f with
  | nil => exact h
  | cons d ds =>
    apply List.all_eq_true.mpr
    rintro ⟨a,b⟩ hab
    have ha : a ∈ d::ds := (List.of_mem_zip hab).1
    have step := List.all_eq_true.mp h (a,b) hab
    change (nextDart petersenEdges w.bits a == some b) = true
    rw [quick_sound _ _ (bound a (List.mem_flatten.mpr ⟨_,hf,ha⟩))]
    simpa using step

def row (bs : List Bits) :=
  let ws := bs.map trace
  let twos := ws.filter (fun w => genus w == 2)
  (ws.all valid,twos.length,(twos.filter good).length)

private def part (n : Nat) : List Bits :=
  (List.range 32).map (fun j => BitVec.ofNat 9 (32*n+j))

private def add (x y : Bool × Nat × Nat) :=
  (x.1 && y.1,x.2.1 + y.2.1,x.2.2 + y.2.2)

private theorem row_append (xs ys : List Bits) : row (xs ++ ys) = add (row xs) (row ys) := by
  simp only [row,List.map_append,List.filter_append,List.length_append,List.all_append,add]

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option Elab.async false

private theorem a0 : row (part 0) = (true,23,11) := by decide +kernel

private theorem a1 : row (part 1) = (true,23,13) := by decide +kernel
private theorem a2 : row (part 2) = (true,18,3) := by decide +kernel
private theorem a3 : row (part 3) = (true,22,9) := by decide +kernel
private theorem a4 : row (part 4) = (true,18,3) := by decide +kernel
private theorem a5 : row (part 5) = (true,19,3) := by decide +kernel
private theorem a6 : row (part 6) = (true,18,1) := by decide +kernel
private theorem a7 : row (part 7) = (true,19,5) := by decide +kernel
private theorem a8 : row (part 8) = (true,23,13) := by decide +kernel
private theorem a9 : row (part 9) = (true,23,11) := by decide +kernel
private theorem a10 : row (part 10) = (true,19,3) := by decide +kernel
private theorem a11 : row (part 11) = (true,21,9) := by decide +kernel
private theorem a12 : row (part 12) = (true,22,9) := by decide +kernel
private theorem a13 : row (part 13) = (true,21,9) := by decide +kernel
private theorem a14 : row (part 14) = (true,19,5) := by decide +kernel
private theorem a15 : row (part 15) = (true,24,13) := by decide +kernel

theorem census : row (vectors 9) = (true,332,120) := by
  have join : vectors 9 =
      part 0 ++ (part 1 ++ (part 2 ++ (part 3 ++ (part 4 ++ (part 5 ++ (
       part 6 ++ (part 7 ++ (part 8 ++ (part 9 ++ (part 10 ++ (part 11 ++ (
       part 12 ++ (part 13 ++ (part 14 ++ (part 15))))))))))))))) := by decide +kernel
  rw [join]
  simp only [row_append,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15]
  rfl

theorem traces (b : Bits) : (trace b).Traces petersenEdges ∧
    2 * genus (trace b) + (trace b).faces.length = 7 ∧
    ∀ z ∈ boundaries (trace b), petersen.IsCycle z := by
  have h : ((vectors 9).map trace).all valid = true := congrArg Prod.fst census
  exact valid_sound (List.all_eq_true.mp h _ (List.mem_map.mpr ⟨_,mem_vectors b,rfl⟩))

theorem genus_two_iff (b : Bits) : genus (trace b) = 2 ↔ (trace b).faces.length = 3 := by
  have h := (traces b).2.1
  omega

theorem genus_two_count : Count (fun b => genus (trace b) = 2) 332 := by
  let test (b : Bits) := genus (trace b) == 2
  refine ⟨(vectors 9).filter test,(PackedXor.vectors_nodup _).filter _,?_,
    fun b => by simp [test,mem_vectors]⟩
  have n := congrArg (fun x => x.2.1) census
  simp only [row,List.filter_map,List.length_map,Function.comp_def] at n
  exact n

theorem sum_free_count : Count (fun b => genus (trace b) = 2 ∧
    SumFreeClasses petersen (boundaries (trace b))) 120 := by
  let test (b : Bits) := genus (trace b) == 2
  let hits (b : Bits) := good (trace b)
  refine ⟨((vectors 9).filter test).filter hits,((PackedXor.vectors_nodup _).filter _).filter _,
    ?_,fun b => by simp [test,hits,mem_vectors,good_iff,and_comm]⟩
  have n := congrArg (fun x => x.2.2) census
  simp only [row,List.filter_map,List.length_map,Function.comp_def] at n
  exact n

end HomologicalSnark.PetersenCensus
