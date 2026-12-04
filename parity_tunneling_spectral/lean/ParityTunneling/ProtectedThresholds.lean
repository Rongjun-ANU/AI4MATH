import ParityTunneling.ProtectedSeed

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Compute both branching thresholds on the actual proper colorings of
every stage, with the parity restriction imposed at every intermediate step. -/
namespace ParityTunneling.ProtectedThresholds
open Tait Tait.Truncation
open Tait.Nanotube.Connectivity (Path connects connects_sound)
open Seeds ProtectedIterates ProtectedSeed
set_option maxHeartbeats 1200000
attribute [local irreducible] rows profile residue
def Global (A : Stage) (k : Nat) := ∀ x y : Coloring A.graph, Path (fun a b => cost A.graph a b≤k) x y
def Within (A : Stage) (k : Nat) := ∀ x y : Coloring A.graph, positiveCount A x%4=positiveCount A y%4 →
  Path (fun a b => cost A.graph a b≤k ∧ positiveCount A a%4=positiveCount A x%4 ∧
    positiveCount A b%4=positiveCount A x%4) x y
private def alone (r : Row) := (partitions40[2]!).contains (Tait.Finite.normalize r)
private def globalEdge (a b : Row) := let p := profile a b; decide (p.1≤4 ∧ p.2=0)
private def localEdge (a b : Row) := let p := profile a b; decide (p.1+p.2≤6 ∧ p.2≤4)
private def group (s : Nat) := rows.filter (fun r => decide (residue r=s))
private structure Info where
  row : Row
  side : Nat
  isolated : Bool
private def info (r : Row) : Info := ⟨r,residue r,alone r⟩
private def barrier (a b : Info) := if a.side≠b.side then
    let p := profile a.row b.row; decide (4≤p.1+p.2)
  else if a.isolated≠b.isolated then
    let p := profile a.row b.row; decide (6≤p.1+p.2 ∧ 4≤p.2)
  else true
private theorem reach : connects globalEdge rows=true ∧ connects localEdge (group 0)=true ∧
    connects localEdge (group 2)=true ∧ rows.all (fun r => decide (residue r=0 ∨ residue r=2))=true := by native_decide
private theorem barriers : (rows.map info).all (fun a => (rows.map info).all (barrier a))=true := by native_decide
private theorem distinct_sides : ∃ a∈rows, ∃ b∈rows, residue a≠residue b := by
  have h : rows.any (fun a => rows.any (fun b => decide (residue a≠residue b)))=true := by native_decide
  simpa using h
private theorem same_side : ∃ a∈rows, ∃ b∈rows, residue a=residue b ∧ alone a≠alone b := by
  have h : rows.any (fun a => rows.any (fun b => decide (residue a=residue b ∧ alone a≠alone b)))=true := by native_decide
  simpa using h
private def lift (m : Nat) (r : Row) := coloring stage m (coloringOf r)
private def row (m : Nat) (x : Coloring (iterate stage m).graph) := encode ((coloring stage m).symm x)
private theorem belongs (m : Nat) (x : Coloring (iterate stage m).graph) : row m x∈rows := encode_mem _
private theorem row_lift (m : Nat) {r} (h : r∈rows) : row m (lift m r)=r := by
  simp [row,lift,encode_row h]
private theorem lift_row (m : Nat) (x : Coloring (iterate stage m).graph) : lift m (row m x)=x := by
  obtain ⟨r,hr,eq⟩ := represented ((coloring stage m).symm x)
  change coloring stage m (coloringOf (encode ((coloring stage m).symm x)))=x
  calc
    _ = coloring stage m (coloringOf r) := by rw [← eq,encode_row hr]
    _ = x := eq ▸ (coloring stage m).apply_symm_apply x
private theorem cost_row (m : Nat) (x y : Coloring (iterate stage m).graph) :
    cost (iterate stage m).graph x y=iteratedCost m (profile (row m x) (row m y)) := by
  have h := lifted_cost m (belongs m x) (belongs m y)
  change cost _ (lift m _) (lift m _)=_ at h
  rwa [lift_row,lift_row] at h
private theorem side_row (m : Nat) (x y : Coloring (iterate stage m).graph) :
    positiveCount (iterate stage m) x%4=positiveCount (iterate stage m) y%4 ↔ residue (row m x)=residue (row m y) := by
  have h := lifted_residue m (belongs m x) (belongs m y)
  change positiveCount _ (lift m _)%4=positiveCount _ (lift m _)%4 ↔ _ at h
  rwa [lift_row,lift_row] at h
private theorem ordinary (m : Nat) (p : Nat × Nat) : p.1+p.2≤iteratedCost m p := by
  have h := Nat.mul_le_mul_right p.2 (show 1≤3^m from Nat.pow_pos (by decide))
  simpa [iteratedCost] using Nat.add_le_add_left h p.1
private theorem within_cost (m : Nat) {p : Nat × Nat} (h : p.1+p.2≤6 ∧ p.2≤4) :
    iteratedCost m p≤4*3^m+2 := by
  have pos : 0<3^m := Nat.pow_pos (by decide)
  obtain ⟨n,eq⟩ : ∃ n, 3^m=n+1 := ⟨3^m-1,by omega⟩
  have le := Nat.mul_le_mul_left n h.2
  simp [iteratedCost,eq,Nat.succ_mul,Nat.mul_succ,Nat.mul_comm n 4] at *
  omega
private theorem rule {a b : Row} (ha : a∈rows) (hb : b∈rows) : barrier (info a) (info b)=true :=
  List.all_eq_true.mp (List.all_eq_true.mp barriers (info a) (List.mem_map.mpr ⟨a,ha,rfl⟩))
    (info b) (List.mem_map.mpr ⟨b,hb,rfl⟩)
private theorem path_value {A B : Type} {R : A → A → Prop} (f : A → B)
    (same : ∀ {x y}, R x y → f x=f y) {x y} (p : Path R x y) : f x=f y := by
  induction p with
  | refl => rfl
  | edge e => exact same e
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
theorem cheap_side (m : Nat) {x y : Coloring (iterate stage m).graph}
    (cheap : cost (iterate stage m).graph x y<4) :
    positiveCount (iterate stage m) x%4=positiveCount (iterate stage m) y%4 := by
  apply (side_row m x y).mpr
  by_contra ne
  have test := rule (belongs m x) (belongs m y)
  simp [barrier,info,ne] at test
  have lo : 4≤(profile (row m x) (row m y)).1+(profile (row m x) (row m y)).2 := by
    exact of_decide_eq_true test
  rw [cost_row] at cheap
  exact (Nat.not_le_of_gt cheap) (lo.trans (ordinary m _))
private theorem global_upper (m : Nat) : Global (iterate stage m) 4 := by
  intro x y
  rw [← lift_row m x,← lift_row m y]
  apply connects_sound _ _ reach.1 _ (lift m) _ _ (belongs m x) _ (belongs m y)
  intro a ha b hb e
  have h : (profile a b).1≤4 ∧ (profile a b).2=0 := of_decide_eq_true e
  apply Path.edge
  change cost (iterate stage m).graph (coloring stage m _) (coloring stage m _)≤4
  rw [lifted_cost m ha hb]
  simpa [iteratedCost,h.2] using h.1
private theorem within_upper (m : Nat) : Within (iterate stage m) (4*3^m+2) := by
  intro x y same
  let s := residue (row m x)
  have sideY : residue (row m y)=s := ((side_row m x y).mp same).symm
  have side : s=0 ∨ s=2 := of_decide_eq_true (List.all_eq_true.mp reach.2.2.2 _ (belongs m x))
  have connected : connects localEdge (group s)=true := side.elim (fun h => h ▸ reach.2.1) (fun h => h ▸ reach.2.2.1)
  have mx : row m x∈group s := List.mem_filter.mpr ⟨belongs m x,by simp [s]⟩
  have my : row m y∈group s := List.mem_filter.mpr ⟨belongs m y,decide_eq_true sideY⟩
  have steps {a b} (ha : a∈group s) (hb : b∈group s) (e : localEdge a b=true) :
      cost (iterate stage m).graph (lift m a) (lift m b)≤4*3^m+2 ∧
        positiveCount (iterate stage m) (lift m a)%4=positiveCount (iterate stage m) x%4 ∧
        positiveCount (iterate stage m) (lift m b)%4=positiveCount (iterate stage m) x%4 := by
    obtain ⟨aa,as⟩ := List.mem_filter.mp ha
    obtain ⟨bb,bs⟩ := List.mem_filter.mp hb
    refine ⟨(lifted_cost m aa bb).trans_le (within_cost m (of_decide_eq_true e)),?_,?_⟩
    · apply (side_row m _ _).mpr; rw [row_lift m aa]; exact of_decide_eq_true as
    · apply (side_row m _ _).mpr; rw [row_lift m bb]; exact of_decide_eq_true bs
  have path := connects_sound _ _ connected
    (fun a b => cost (iterate stage m).graph a b≤4*3^m+2 ∧
      positiveCount (iterate stage m) a%4=positiveCount (iterate stage m) x%4 ∧
      positiveCount (iterate stage m) b%4=positiveCount (iterate stage m) x%4)
    (lift m) (fun _ ha _ hb e => .edge (steps ha hb e)) _ mx _ my
  simpa only [lift_row] using path

/-- The two least branching budgets for all actual proper stage colorings. -/
theorem thresholds (m : Nat) : LeastAt (Global (iterate stage m)) 4 ∧
    LeastAt (Within (iterate stage m)) (4*3^m+2) := by
  refine ⟨⟨global_upper m,?_⟩,⟨within_upper m,?_⟩⟩
  · intro k low connected
    obtain ⟨a,ha,b,hb,diff⟩ := distinct_sides
    have same {x y : Coloring (iterate stage m).graph} (h : cost (iterate stage m).graph x y≤k) :
        residue (row m x)=residue (row m y) := (side_row m x y).mp (cheap_side m (lt_of_le_of_lt h low))
    have e := path_value (fun x => residue (row m x)) same (connected (lift m a) (lift m b))
    exact diff (by simpa only [row_lift m ha,row_lift m hb] using e)
  · intro k low connected
    obtain ⟨a,ha,b,hb,ab,diff⟩ := same_side
    let x := lift m a
    let y := lift m b
    let A := iterate stage m
    have sameSide : positiveCount A x%4=positiveCount A y%4 := (lifted_residue m ha hb).mpr ab
    have same {z w : Coloring A.graph} (e : cost A.graph z w≤k ∧ positiveCount A z%4=positiveCount A x%4 ∧
        positiveCount A w%4=positiveCount A x%4) : alone (row m z)=alone (row m w) := by
      by_contra ne
      have eq := (side_row m z w).mp (e.2.1.trans e.2.2.symm)
      have check := rule (belongs m z) (belongs m w)
      simp [barrier,info,eq,ne] at check
      have h : 6≤(profile (row m z) (row m w)).1+(profile (row m z) (row m w)).2 ∧
          4≤(profile (row m z) (row m w)).2 := by
        exact check
      have costEq := cost_row m z w
      have impossible := (iterated_lower m _ h.1 h.2).trans (costEq ▸ e.1)
      omega
    have bad := path_value (fun z => alone (row m z)) same (connected x y sameSide)
    exact diff (by simpa only [x,y,row_lift m ha,row_lift m hb] using bad)
end ParityTunneling.ProtectedThresholds
