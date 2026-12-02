import Tait.Growth
import Tait.NanotubeConnectivity

namespace Tait.Cyclic.Seed
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
open Truncation
open Nanotube.Connectivity (Path connects connects_sound)

abbrev Record := List (Vertex × Frame)
abbrev Row := Array Frame

private theorem adjacency : ∀ (v : Vertex) (i : Port), let w := neighbor v i; let j := back v w
    ((v,i),(w,j)) ∈ c28Net.es ∨ ((w,j),(v,i)) ∈ c28Net.es := by
  let test (v : Vertex) (i : Port) := let w := neighbor v i; let j := back v w
    decide (((v,i),(w,j)) ∈ c28Net.es ∨ ((w,j),(v,i)) ∈ c28Net.es)
  have h : vertices.all (fun v => ports.all (test v)) = true := by native_decide
  intro v i
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h v (c28Net.complete v)) i ((by decide : ∀ j : Port,j ∈ ports) i))

def fitsOld (v : Vertex) (p : Frame) (rec : Record) : Bool := ports.all fun i =>
  let w := neighbor v i
  match rec.lookup w with
  | none => true
  | some q => (colors p).get i == (colors q).get (back v w)

def search : List Vertex → List Record
  | [] => [[]]
  | v::vs => (search vs).flatMap fun old =>
    ((List.finRange 6).filter (fitsOld v · old)).map fun p => (v,p)::old

def order28 := ((Finite.bfs Finite.c28).map (Fin.ofNat 28)).reverse

def recordOf (f : Vertex → Frame) (vs : List Vertex) : Record := vs.map fun v => (v,f v)

private theorem read_record (f : Vertex → Frame) (vs : List Vertex) (v : Vertex) :
    (recordOf f vs).lookup v = if v ∈ vs then some (f v) else none := by
  induction vs with
  | nil => simp [recordOf]
  | cons w vs ih =>
    by_cases h : v=w
    · subst w; simp [recordOf]
    · have neq : (v == w) = false := by simpa using h
      simp [recordOf,List.lookup,h,neq] at ih ⊢; exact ih

theorem every_record (f : Coloring (asGraph c28Net)) (vs : List Vertex) :
    recordOf f.val vs ∈ search vs := by
  induction vs with
  | nil => simp [recordOf,search]
  | cons v vs ih =>
    apply List.mem_flatMap.mpr
    refine ⟨_,ih,List.mem_map.mpr ⟨f.val v,List.mem_filter.mpr ⟨by simp,?_⟩,rfl⟩⟩
    apply List.all_eq_true.mpr
    intro i _
    have h : (colors (f.val v)).get i = (colors (f.val (neighbor v i))).get (back v (neighbor v i)) := by
      rcases adjacency v i with ha|ha
      · exact f.property _ _ _ _ ha
      · exact (f.property _ _ _ _ ha).symm
    simp only [read_record]
    split <;> simp_all

def ofRecord (r : Record) : Row := Array.ofFn fun v : Vertex => (r.lookup v).getD 0
def rows : List Row := (search order28).map ofRecord
def get (r : Row) (v : Vertex) : Frame := r[v.val]?.getD 0

theorem covered (f : Coloring (asGraph c28Net)) : ∃ r ∈ rows, get r = f.val := by
  refine ⟨_,List.mem_map.mpr ⟨_,every_record f order28,rfl⟩,?_⟩
  funext v
  have h : ∀ v : Vertex, v ∈ order28 := by decide +kernel
  simp [get,ofRecord,v.isLt,read_record,h]

def proper (r : Row) := c28Net.es.all fun e =>
  (colors (get r e.1.1)).get e.1.2 == (colors (get r e.2.1)).get e.2.2

private theorem isProper {r : Row} (p : proper r = true) :
    Agrees (asGraph c28Net) (fun v => colors (get r v)) := by
  intro v i w j h
  exact eq_of_beq (List.all_eq_true.mp p ((v,i),(w,j)) h)

private theorem all_proper : rows.all proper = true := by native_decide
private theorem first_proper : proper rows.head! = true := by native_decide

def realize (r : Row) : Coloring (asGraph c28Net) :=
  if h : proper r = true then ⟨get r,isProper h⟩ else ⟨_,isProper first_proper⟩

theorem realize_row {r : Row} (h : r ∈ rows) : (realize r).val = get r := by
  simp [realize,List.all_eq_true.mp all_proper r h]

private theorem represented (f : Coloring (asGraph c28Net)) : ∃ r ∈ rows, realize r = f := by
  obtain ⟨r,h,e⟩ := covered f
  exact ⟨_,h,Subtype.ext ((realize_row h).trans e)⟩

def dist (a b : Row) := (vertices.map fun v => branch (get a v) (get b v)).sum
def side (r : Row) := (vertices.map fun v => (positive (get r v)).toNat).sum % 4

private theorem real_dist {a b} (ha : a ∈ rows) (hb : b ∈ rows) :
    cost (asGraph c28Net) (realize a) (realize b) = dist a b := by
  unfold cost; rw [realize_row ha,realize_row hb]; rfl

def sideOf (x : Coloring (asGraph c28Net)) := (vertices.map fun v => (positive (x.val v)).toNat).sum % 4

private theorem real_side {a} (ha : a ∈ rows) : sideOf (realize a) = side a := by
  unfold sideOf; rw [realize_row ha]; rfl

private theorem zero_or_two :
    rows.all (fun a => decide (side a = 0 ∨ side a = 2)) = true := by native_decide
private theorem two_sides : (rows.any (side · == 0) && rows.any (side · == 2)) = true := by native_decide

private theorem inexpensive : rows.all (fun a => rows.all (fun b =>
    decide (dist a b < 6 → side a = side b))) = true := by native_decide

private theorem one_side {x y : Coloring (asGraph c28Net)} (h : cost (asGraph c28Net) x y < 6) :
    sideOf x = sideOf y := by
  obtain ⟨a,ha,rfl⟩ := represented x
  obtain ⟨b,hb,rfl⟩ := represented y
  rw [real_side ha,real_side hb]
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp inexpensive _ ha) _ hb) ((real_dist ha hb) ▸ h)

private theorem walk_trans {X : Type} {d : X → X → Nat} {k x y z}
    (a : Walk d k x y) (b : Walk d k y z) : Walk d k x z := by
  induction b with | refl => exact a | step _ h ih => exact .step ih h

private theorem fromPath {k a b} (p : Path (fun x y : Coloring (asGraph c28Net) =>
    cost (asGraph c28Net) x y ≤ k ∧ cost (asGraph c28Net) y x ≤ k) a b) :
    Walk (cost (asGraph c28Net)) k a b ∧ Walk (cost (asGraph c28Net)) k b a := by
  induction p with
  | refl x => exact ⟨.refl x,.refl x⟩
  | edge h => exact ⟨.step (.refl _) h.1,.step (.refl _) h.2⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ⟨walk_trans ih.1 jh.1,walk_trans jh.2 ih.2⟩

def rowEdge (k : Nat) (a b : Row) := decide (dist a b ≤ k ∧ dist b a ≤ k)

private theorem connRows {k sub} (incl : sub ⊆ rows) (ck : connects (rowEdge k) sub = true)
    {a b} (ha : a ∈ sub) (hb : b ∈ sub) : Walk (cost (asGraph c28Net)) k (realize a) (realize b) := by
  apply (fromPath _).1
  apply connects_sound _ _ ck _ realize _ a ha b hb
  intro u hu v hv he
  apply Path.edge
  rw [real_dist (incl hu) (incl hv),real_dist (incl hv) (incl hu)]
  exact of_decide_eq_true he

def sector (k : Nat) := rows.filter (side · == k)
private theorem sector_zero : connects (rowEdge 0) (sector 0) = true := by native_decide
private theorem sector_two : connects (rowEdge 0) (sector 2) = true := by native_decide
private theorem all_six : connects (rowEdge 6) rows = true := by native_decide

theorem same_connected {x y : Coloring (asGraph c28Net)} (h : sideOf x = sideOf y) : Walk (cost (asGraph c28Net)) 0 x y := by
  obtain ⟨a,ha,rfl⟩ := represented x
  obtain ⟨b,hb,rfl⟩ := represented y
  rw [real_side ha,real_side hb] at h
  rcases of_decide_eq_true (List.all_eq_true.mp zero_or_two _ ha) with hp|hp
  · exact connRows (by intro v hv; exact (List.mem_filter.mp hv).1) sector_zero
      (by simp [sector,ha,hp]) (by simp [sector,hb,← h,hp])
  · exact connRows (by intro v hv; exact (List.mem_filter.mp hv).1) sector_two
      (by simp [sector,ha,hp]) (by simp [sector,hb,← h,hp])

private theorem connected_six : ConnectedAt (cost (asGraph c28Net)) 6 := by
  intro x y
  obtain ⟨_,ha,rfl⟩ := represented x
  obtain ⟨_,hb,rfl⟩ := represented y
  exact connRows (fun _ h => h) all_six ha hb

private theorem disconnected_below {k} (h : k < 6) : ¬ ConnectedAt (cost (asGraph c28Net)) k := by
  have hp := two_sides
  simp only [Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at hp
  obtain ⟨⟨a,ha,sa⟩,b,hb,sb⟩ := hp
  intro conn
  have e := walk_invariant sideOf (fun _ _ hle => one_side (Nat.lt_of_le_of_lt hle h)) (conn (realize a) (realize b))
  rw [real_side ha,real_side hb,sa,sb] at e
  exact (by decide : (0:Nat) ≠ 2) e

private theorem conn_cross {X : Type} {d : X → X → Nat} {k} (h : ConnectedAt d k) : CrossAt d k := by
  apply Classical.byContradiction
  intro no
  have all0 : ∀ a b, d a b ≤ k → Walk d 0 a b := by
    intro a b hab
    exact Classical.byContradiction (fun nn => no (.inr ⟨a,b,nn,hab⟩))
  apply no; apply Or.inl
  intro x y
  induction h x y with | refl => exact .refl _ | step _ e ih => exact walk_trans ih (all0 _ _ e)

theorem base_thresholds : Both c28Net 6 := by
  refine ⟨⟨conn_cross connected_six,?_⟩,connected_six,fun _ => disconnected_below⟩
  rintro k hk (conn|⟨x,y,disjoint,cheap⟩)
  · exact disconnected_below (by decide : 0 < 6) conn
  · exact disjoint (same_connected (one_side (Nat.lt_of_le_of_lt cheap hk)))

/-- Thresholds of the actual iterated port graphs, starting from the displayed C28. -/
theorem linear_thresholds (r : Nat) : Both (iterate c28Net r) (6*3^r) := iter_threshold _ base_thresholds r

end Tait.Cyclic.Seed
