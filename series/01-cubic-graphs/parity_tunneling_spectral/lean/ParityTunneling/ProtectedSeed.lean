import ParityTunneling.ProtectedIterates
import ParityTunneling.Protected

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The concrete C40#11 rotation table as the starting stage of the
protected triangle construction. Arrays represent all named colorings. -/
namespace ParityTunneling.ProtectedSeed
open Tait Tait.Truncation
open Seeds ProtectedIterates
abbrev V := Fin 40
abbrev Row := Tait.Finite.Coloring
def verts := List.finRange 40
def next (v : V) (i : Port) : V := Fin.ofNat 40 (c40[v.val]!.get i)
theorem next_val : ∀ (v : V) (i : Port), (next v i).val=c40[v.val]!.get i := by native_decide
def back (v w : V) : Port := (Tait.Finite.ports.find? (fun j => decide (next w j=v))).getD 0
def G : Graph V where
  vertices := verts
  nodup := List.nodup_finRange _
  allVertices := List.mem_finRange
  join v i w j := next v i=w ∧ next w j=v
abbrev stage : Stage := ⟨V,G,fun v => !protected40.contains v.val⟩
private theorem reversal : ∀ (v : V) (i : Port), next (next v i) (back v (next v i))=v ∧
    ∀ j : Port, next (next v i) j=v → j=back v (next v i) := by native_decide
theorem order (m : Nat) : (iterate stage m).graph.vertices.length=5+35*3^m := by
  rw [vertex_count]
  have counts : weight stage false (fun _ => 1)=5 ∧ weight stage true (fun _ => 1)=35 := by decide +kernel
  rw [counts.1,counts.2,Nat.mul_comm]
abbrev Rec := List (V × Frame)
private def fitsOld (v : V) (a : Frame) (rec : Rec) := Tait.Finite.ports.all fun i =>
  let w := next v i
  match rec.lookup w with
  | none => true
  | some b => (colors a).get i == (colors b).get (back v w)
private def gather : List V → List Rec
  | [] => [[]]
  | v::vs => (gather vs).flatMap fun old =>
    ((List.finRange 6).filter (fun a => fitsOld v a old)).map fun a => (v,a)::old
private def sweep := ((Tait.Finite.bfs c40).map (Fin.ofNat 40)).reverse
private def toRow (r : Rec) : Row := Array.ofFn (fun v : V => (r.lookup v).getD 0)
def rows := (gather sweep).map toRow
def get (r : Row) (v : V) : Frame := r[v.val]?.getD 0
private def recordOf (f : V → Frame) (vs : List V) : Rec := vs.map fun v => (v,f v)
private theorem get_record (f : V → Frame) (vs : List V) (w : V) :
    (recordOf f vs).lookup w=if w∈vs then some (f w) else none := by
  induction vs with
  | nil => simp [recordOf]
  | cons v vs ih =>
    by_cases e : w=v
    · subst v; simp [recordOf]
    · have ne : (w==v)=false := by simpa using e
      simp [recordOf,List.lookup,e,ne] at ih ⊢; exact ih
private theorem complete_search (x : Coloring G) (vs : List V) : recordOf x.val vs∈gather vs := by
  induction vs with
  | nil => simp [recordOf,gather]
  | cons v vs ih =>
    refine List.mem_flatMap.mpr ⟨_,ih,List.mem_map.mpr ⟨x.val v,List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩,rfl⟩⟩
    apply List.all_eq_true.mpr
    intro i _
    have h := x.property v i (next v i) (back v (next v i)) ⟨rfl,(reversal v i).1⟩
    simp only [get_record]
    split <;> simp_all
theorem covered (x : Coloring G) : ∃ r∈rows, get r=x.val := by
  refine ⟨_,List.mem_map.mpr ⟨_,complete_search x sweep,rfl⟩,?_⟩
  funext v
  have h : ∀ v : V, v∈sweep := by native_decide
  simp [get,toRow,v.isLt,get_record,h]
private def proper (r : Row) := verts.all fun v => Tait.Finite.ports.all fun i =>
  (colors (get r v)).get i == (colors (get r (next v i))).get (back v (next v i))
private theorem legal {r : Row} (p : proper r=true) :
    Agrees G (fun v => colors (get r v)) := by
  rintro v i w j ⟨rfl,backedge⟩
  rw [(reversal v i).2 j backedge]
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp p v (List.mem_finRange _)) i
    ((by decide : ∀ i : Port, i∈Tait.Finite.ports) i))
private theorem all_rows : rows.length=906 ∧ rows.all proper=true ∧ proper rows.head! = true := by native_decide
def coloringOf (r : Row) : Coloring G := if h : proper r=true then ⟨get r,legal h⟩ else ⟨_,legal all_rows.2.2⟩
theorem as_row {r} (h : r∈rows) : (coloringOf r).val=get r := by
  simp [coloringOf,List.all_eq_true.mp all_rows.2.1 r h]
theorem represented (x : Coloring G) : ∃ r∈rows, coloringOf r=x := by
  obtain ⟨r,h,eq⟩ := covered x
  exact ⟨r,h,Subtype.ext ((as_row h).trans eq)⟩
def encode (x : Coloring G) : Row := Array.ofFn x.val
private theorem encode_rec (r : Rec) : Array.ofFn (get (toRow r))=toRow r := by
  apply congrArg (fun f : V → Frame => Array.ofFn f)
  funext v; simp [get,toRow,v.isLt]
theorem encode_row {r} (hr : r∈rows) : encode (coloringOf r)=r := by
  have copy : Array.ofFn (get r)=r := by
    change r∈(gather sweep).map toRow at hr
    obtain ⟨rec,_,eq⟩ := List.mem_map.mp hr
    rw [← eq]
    exact encode_rec rec
  exact (congrArg (fun f : V → Frame => Array.ofFn f) (as_row hr)).trans copy
theorem encode_mem (x : Coloring G) : encode x∈rows := by
  obtain ⟨r,hr,rfl⟩ := represented x
  rwa [encode_row hr]
def residue (r : Row) := (verts.map (fun v => (positive (get r v)).toNat)).sum % 4
def profile (a b : Row) : Nat × Nat :=
  let bs (v : V) := branch (get a v) (get b v)
  (weight stage false bs,weight stage true bs)
theorem lifted_cost (m : Nat) {a b} (ha : a∈rows) (hb : b∈rows) :
    cost (iterate stage m).graph (coloring stage m (coloringOf a)) (coloring stage m (coloringOf b))=
      iteratedCost m (profile a b) := by
  rw [branching_count,as_row ha,as_row hb]; rfl
theorem lifted_residue (m : Nat) {a b} (ha : a∈rows) (hb : b∈rows) :
    (positiveCount (iterate stage m) (coloring stage m (coloringOf a)))%4 =
      (positiveCount (iterate stage m) (coloring stage m (coloringOf b)))%4 ↔ residue a=residue b := by
  rw [parity_partitions]; unfold positiveCount; rw [as_row ha,as_row hb]; rfl
end ParityTunneling.ProtectedSeed
