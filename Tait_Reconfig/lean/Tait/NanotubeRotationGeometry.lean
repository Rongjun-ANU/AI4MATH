import Tait.NanotubeGraphColorings
import Tait.Finite

namespace Tait.Nanotube.GraphRows
open Tait.Nanotube Tait.Nanotube.Connectivity

/-- Local vertices of one belt. 'lower' distinguishes its two rows. -/
structure Slot where
  lower : Bool
  column : Nat
  deriving DecidableEq, BEq, Repr

def turn (w : Nat) (forward : Bool) (j : Nat) : Nat :=
  if forward then j%w else (w-j%w)%w
def advance (w : Nat) (forward : Bool) (i : Nat) : Nat :=
  if forward then (i+1)%w else (i+w-1)%w

def slots (w : Nat) (f : Bool) : List Slot :=
  (List.range w).flatMap fun j => [⟨false,turn w f j⟩,⟨true,turn w f (j+1)⟩]

def ringBefore (w : Nat) (f : Bool) (x : Slot) : Slot :=
  if x.lower then ⟨false,advance w (!f) x.column⟩ else ⟨true,x.column⟩
def ringAfter (w : Nat) (f : Bool) (x : Slot) : Slot :=
  if x.lower then ⟨false,x.column⟩ else ⟨true,advance w f x.column⟩

def slotsCheck (w : Nat) (f : Bool) : Bool :=
  let vs := slots w f
  vs.length==2*w && vs.eraseDups.length==2*w &&
  (List.range w).all (fun i => vs.contains ⟨false,i⟩ && vs.contains ⟨true,i⟩) &&
  (List.range (2*w)).all fun j => match vs[j]? with
    | none => false
    | some x => decide (vs[(j+2*w-1)%(2*w)]? = some (ringBefore w f x)) &&
        decide (vs[(j+1)%(2*w)]? = some (ringAfter w f x))

/-- Every belt position is visited once, and cyclic predecessor/successor
are exactly the physical diagonal/vertical ring neighbours. -/
theorem slots_checked (w : Nat) (hw : w=5 ∨ w=6) (f : Bool) : slotsCheck w f=true := by
  rcases hw with rfl|rfl <;> cases f <;> decide +kernel

theorem slot_neighbors {w j : Nat} (hw : w=5 ∨ w=6) (f : Bool) (hj : j<2*w) :
    ∃ x, (slots w f)[j]? = some x ∧
      (slots w f)[(j+2*w-1)%(2*w)]? = some (ringBefore w f x) ∧
      (slots w f)[(j+1)%(2*w)]? = some (ringAfter w f x) := by
  have h := slots_checked w hw f
  simp only [slotsCheck,Bool.and_eq_true] at h
  have out := List.all_eq_true.mp h.2 j (List.mem_range.mpr hj)
  cases E : (slots w f)[j]? with
  | none => simp [E] at out
  | some x => exact ⟨x,rfl,by simpa [E] using out⟩

def edgeAt (v : Word) (i : Nat) : Color := v[i]?.getD .red
def columnReads (w : Nat) (f : Bool) (offset : Nat) (v : Word) : Word :=
  (List.range w).map fun j => edgeAt v (turn w f (j+offset))

private def readCheck (w : Nat) (f : Bool) : Bool :=
  (words w).all fun v => decide (orient f v=columnReads w f 0 v) &&
    decide (rotate (orient f v)=columnReads w f 1 v)

private theorem reads_correct (w : Nat) (hw : w=5 ∨ w=6) (f : Bool) (v : Word) (h : v.length=w) :
    orient f v=columnReads w f 0 v ∧ rotate (orient f v)=columnReads w f 1 v := by
  have base : readCheck w f=true := by rcases hw with rfl|rfl <;> cases f <;> decide +kernel
  simpa using List.all_eq_true.mp base v ((mem_words _ _).mpr h)

private theorem weave_of_columns (js : List Nat) (a b : Nat→Color) :
    Connectivity.weave (js.map a) (js.map b) = js.flatMap fun j => [a j,b j] := by
  induction js <;> simp_all [Connectivity.weave]

/-- At every cyclic vertex the spoke used by the transfer is the physical
cut edge at that vertex's own column. -/
theorem spoke_indexing (w : Nat) (hw : w=5 ∨ w=6) (f : Bool) (u v : Word)
    (hu : u.length=w) (hv : v.length=w) :
    stripSpokes f u v = (slots w f).map
      (fun x => if x.lower then edgeAt v x.column else edgeAt u x.column) := by
  rw [stripSpokes,(reads_correct w hw f u hu).1,(reads_correct w hw f v hv).2]
  simp only [columnReads,weave_of_columns,slots,List.map_flatMap]
  rfl

def vertexID (w row col : Nat) := row*w+col%w

/-- Lifting a belt-local slot to the global row-indexed vertices. -/
def liftSlot (w upperRow : Nat) (s : Slot) : Nat :=
  vertexID w (if s.lower then upperRow+1 else upperRow) s.column

/-- The cyclic order around each vertex, assembled from its cut edge and
the incoming/outgoing edges of the circuit traversal. -/
def geoRotation (w k row i : Nat) : Tait.Triple Nat :=
  let atR := vertexID w
  if row==0 then ⟨atR 1 i,atR 0 (advance w true i),atR 0 (advance w false i)⟩
  else if row+1==2*k then ⟨atR (row-1) i,atR row (advance w false i),atR row (advance w true i)⟩
  else if row%2==1 then
    let f := (row-1)/2%2==0
    let x := Slot.mk false i
    let before := liftSlot w row (ringBefore w f x)
    let after := liftSlot w row (ringAfter w f x)
    let spoke := atR (row-1) i
    if f then ⟨spoke,before,after⟩ else ⟨spoke,after,before⟩
  else
    let f := (row-2)/2%2==0
    let x := Slot.mk true i
    let before := liftSlot w (row-1) (ringBefore w f x)
    let after := liftSlot w (row-1) (ringAfter w f x)
    let spoke := atR (row+1) i
    if f then ⟨before,spoke,after⟩ else ⟨after,spoke,before⟩

/-- Every neighbour triple in the independent Finite.tube rotation array is
the triple assembled from these circuits. This calculation is uniform in k. -/
theorem rotation_at (w k row i : Nat) (hw : 0<w) (hr : row<2*k) (hi : i<w) :
    (Tait.Finite.tube w k)[row*w+i]?=some (geoRotation w k row i) := by
  have dv : (row*w+i)/w=row := by
    rw [Nat.mul_comm row w,Nat.mul_add_div hw,Nat.div_eq_of_lt hi,Nat.add_zero]
  have md : (row*w+i)%w=i := Nat.mul_add_mod_of_lt hi
  have bound : row*w+i<2*k*w := calc
    row*w+i < row*w+w := Nat.add_lt_add_left hi _
    _ = (row+1)*w := (Nat.succ_mul row w).symm
    _ ≤ 2*k*w := Nat.mul_le_mul_right _ hr
  simp only [Tait.Finite.tube,List.getElem?_toArray,List.getElem?_map,List.getElem?_range bound,
    Option.map_some,dv,md,geoRotation,vertexID,liftSlot,ringBefore,ringAfter,advance]
  split
  · rfl
  split
  · rfl
  split
  · split <;> rfl
  · cases h : ((row-2)/2%2==0) <;> simp

end Tait.Nanotube.GraphRows
