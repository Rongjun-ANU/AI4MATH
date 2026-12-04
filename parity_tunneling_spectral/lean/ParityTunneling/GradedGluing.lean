import ParityTunneling.GradedWindows
import ParityTunneling.Gluing

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Closed five-fold counts conditioned simultaneously on a cap event and an
exact Vigneron residue. A flag selects the middle pair of a ten-belt block. -/
namespace ParityTunneling.GradedGluing
open Tait.Nanotube Tait.Nanotube.Connectivity GradedWindows
open Gluing (bind_sum select_sum gate)
open Matrix Finset
set_option maxRecDepth 8192
abbrev Endpoint := Word × Residue
private def endpoint (i : State) : Endpoint := (word i,phase i)
private def table (A : Windows.Matrix) : Matrix State State Nat := fun i j => (A[i.val]!)[j.val]!
private def mat (b : Bool) := table (if b then marked else paths)

def accepts (event : Tile → Bool) : List Bool → Residue → Code → Bool
  | [],r,[p] => event p && decide (p.offset=r)
  | b::bs,r,l::h::xs => (!b || Windows.markedTiles 5 l h) && accepts event bs (r-l.offset-h.offset) xs
  | _,_,_ => false

private def row (event : Tile → Bool) (bs : List Bool) (e : Endpoint) : Nat :=
  (codes (2*bs.length) e.1).countP (accepts event bs e.2)

private theorem row_glue (event : Tile → Bool) (b : Bool) (bs : List Bool) (j : State) :
    row event (b::bs) (endpoint j) = ((incoming b j).map (row event bs)).sum := by
  unfold row
  rw [show 2*(b::bs).length = 2*bs.length+1+1 by simp; omega]
  simp only [endpoint,codes,show (2*bs.length+1)%2=1 by omega,show (2*bs.length)%2=0 by omega,
    beq_self_eq_true,show (1==0)=false by decide,List.countP_flatMap,List.countP_map,
    Function.comp_def,accepts,gate]
  rw [incoming,bind_sum]
  simp only [List.map_map,Function.comp_def,select_sum]

private theorem row_matrix (event : Tile → Bool) (b : Bool) (bs : List Bool) :
    (fun j => row event (b::bs) (endpoint j)) = (fun i => row event bs (endpoint i)) ᵥ* mat b := by
  funext j
  rw [row_glue,((entries b j).map (row event bs)).sum_eq,bind_sum]
  simp only [List.map_replicate,List.sum_replicate,smul_eq_mul]
  change ((List.finRange 80).map _).sum = ∑ i : State, row event bs (endpoint i)*mat b i j
  rw [List.finRange,List.map_ofFn,List.sum_ofFn]
  exact Finset.sum_congr rfl (fun _ _ => Nat.mul_comm _ _)

private def materialize (A : Matrix State State Nat) : Windows.Matrix :=
  Array.ofFn fun i : State => Array.ofFn (A i)
private theorem read_materialize (A : Matrix State State Nat) : table (materialize A)=A := by
  ext i j
  simp [table,materialize,getElem!_pos,i.isLt,j.isLt]

private theorem square : mat false * mat false=table squared := by
  have h : materialize (mat false * mat false)=squared := by native_decide
  exact (read_materialize _).symm.trans (congrArg table h)

private def leftTable (b : Bool) := Windows.multiply squared (if b then marked else paths)
private theorem left_mul (b : Bool) : table squared * mat b=table (leftTable b) := by
  have h : materialize (table squared * mat b)=leftTable b := by cases b <;> native_decide
  exact (read_materialize _).symm.trans (congrArg table h)

private theorem block_product (b : Bool) : (mat false * mat false) * mat b * (mat false * mat false) =
    table (if b then markedMiddle else fiveBlocks) := by
  rw [square,left_mul]
  have h : materialize (table (leftTable b) * table squared)=(if b then markedMiddle else fiveBlocks) := by
    cases b <;> native_decide
  exact (read_materialize _).symm.trans (congrArg table h)

def block (b : Bool) (rest : List Bool) := false::false::b::false::false::rest

private theorem middle (event : Tile → Bool) (bs : List Bool) (j : State) :
    546*row event (block false bs) (endpoint j) ≤ 1135*row event (block true bs) (endpoint j) := by
  have eval (b : Bool) : (fun j => row event (block b bs) (endpoint j)) =
      (fun i => row event bs (endpoint i)) ᵥ* table (if b then markedMiddle else fiveBlocks) := by
    unfold block
    rw [row_matrix,row_matrix,row_matrix,row_matrix,row_matrix]
    simp only [Matrix.vecMul_vecMul]
    rw [← block_product, mul_assoc, mul_assoc, mul_assoc]
  rw [congrFun (eval false) j,congrFun (eval true) j]
  change 546*(∑ i : State, row event bs (endpoint i)*(fiveBlocks[i.val]!)[j.val]!) ≤
    1135*(∑ i : State, row event bs (endpoint i)*(markedMiddle[i.val]!)[j.val]!)
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [Nat.mul_left_comm] using
    Nat.mul_le_mul_left (row event bs (endpoint i)) (marked_minimum.1 i j)

private theorem prefix_mark (event : Tile → Bool) (outside inside : List Bool) (j : State) :
    546*row event (outside ++ block false inside) (endpoint j) ≤
      1135*row event (outside ++ block true inside) (endpoint j) := by
  induction outside generalizing j with
  | nil => exact middle event inside j
  | cons b bs ih =>
    simp only [List.cons_append]
    rw [congrFun (row_matrix event b _) j,congrFun (row_matrix event b _) j]
    simp only [Matrix.vecMul,dotProduct,Finset.mul_sum,← Nat.mul_assoc]
    exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right (mat b i j) (ih i))

def belts (extra : Bool) (n : Nat) := if extra then 2*n+1 else 2*n

private def south (extra : Bool) (r : Residue) : List Endpoint :=
  (ends 5 FiveFold.majorityRed).flatMap fun p => if extra then
    (beltTiles true p.upper).map (fun l => (l.upper,r-p.offset-l.offset))
  else [(p.upper,r-p.offset)]

def observer (event : Tile → Bool) (extra : Bool) (flags : List Bool) (r : Residue) : Code → Bool
  | p::xs => if extra then match xs with
      | l::tail => accepts event flags (r-p.offset-l.offset) tail
      | [] => false
    else accepts event flags (r-p.offset) xs
  | [] => false

/-- Counts in the actual enumeration of proper, fixed-majority labeled
colorings. The extra belt accounts for the other length parity. -/
def closedCount (event : Tile → Bool) (extra : Bool) (r : Residue) (flags : List Bool) : Nat :=
  (closedCodes 5 (belts extra flags.length) FiveFold.majorityRed).countP (observer event extra flags r)

private theorem close_row (event : Tile → Bool) (extra : Bool) (r : Residue) (flags : List Bool) :
    closedCount event extra r flags=((south extra r).map (row event flags)).sum := by
  cases extra <;> simp [closedCount,closedCodes,belts,observer,south,bind_sum,row,
    codes,show (2*flags.length)%2=0 by omega,Function.comp_def,List.countP_flatMap,List.countP_map]

private theorem south_covered (extra : Bool) (r : Residue) {v : Endpoint} (hv : v∈south extra r) :
    ∃ j : State, endpoint j=v := by
  have test : ∀ (e : Bool) (t : Residue), (south e t).all (fun x =>
      (List.finRange 80).any (fun j => decide (endpoint j=x)))=true := by native_decide
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp (List.all_eq_true.mp (test extra r) v hv)
  exact ⟨i,of_decide_eq_true hi⟩

/-- Every ten-belt insertion in a closed tube satisfies the marked
fraction, with fixed residue and an arbitrary north-cap event. -/
theorem closed_mark (event : Tile → Bool) (extra : Bool) (r : Residue) (outside inside : List Bool) :
    546*closedCount event extra r (outside ++ block false inside) ≤
      1135*closedCount event extra r (outside ++ block true inside) := by
  rw [close_row,close_row]
  have compare (vs : List Endpoint) (h : ∀ v∈vs, ∃ j : State, endpoint j=v) :
      546*(vs.map (row event (outside ++ block false inside))).sum ≤
      1135*(vs.map (row event (outside ++ block true inside))).sum := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      obtain ⟨j,rfl⟩ := h v (by simp)
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (prefix_mark event outside inside j) (ih (fun w hw => h w (by simp [hw])))
  exact compare _ (fun _ h => south_covered extra r h)

private theorem phase_one : ∀ a b r : Residue, decide (a=r-b)=decide (a+b=r) := by decide
private theorem phase_two : ∀ a b c r : Residue, decide (a=r-b-c)=decide (a+c+b=r) := by decide
private theorem phase_zero : ∀ a : Residue, (0:Residue)+a=a := by decide

private theorem all_unmarked (event : Tile → Bool) (n : Nat) (r : Residue) (xs : Code)
    (h : xs.length=2*n+1) : accepts event (List.replicate n false) r xs =
      (xs.getLast?.any event && decide (residue xs=r)) := by
  induction n generalizing xs r with
  | zero =>
    cases xs with
    | nil => simp at h
    | cons p xs =>
      have len : xs.length=0 := by simpa using h
      obtain rfl := List.length_eq_zero_iff.mp len
      simp [accepts,residue,phase_zero]
  | succ n ih =>
    cases xs with
    | nil => simp at h
    | cons l ls =>
      cases ls with
      | nil => simp at h
      | cons u us =>
        have len : us.length=2*n+1 := by simp at h; omega
        have ne : us≠[] := by intro e; simp [e] at len
        simp [List.replicate_succ,accepts,ih _ us len,List.getLast?_cons_of_ne_nil ne,residue,phase_two] <;>
          congr 1 <;> apply Bool.eq_iff_iff.mpr <;> simp only [decide_eq_true_eq]

theorem closed_unmarked (event : Tile → Bool) (extra : Bool) (r : Residue) (n : Nat) :
    closedCount event extra r (List.replicate n false) =
      (closedCodes 5 (belts extra n) FiveFold.majorityRed).countP
        (fun x => x.getLast?.any event && decide (residue x=r)) := by
  simp only [closedCount,List.length_replicate]
  apply List.countP_congr
  intro x hx
  obtain ⟨p,_,tail⟩ := List.mem_flatMap.mp hx
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp tail
  cases extra with
  | false =>
    have len := Gluing.cap_length hxs
    change xs.length=2*n+1 at len
    have ne : xs≠[] := by intro e; simp [e] at len
    change accepts event (List.replicate n false) (r-p.offset) xs = true ↔
      ((p::xs).getLast?.any event && decide (residue xs+p.offset=r)) = true
    rw [all_unmarked event n _ xs len,phase_one,List.getLast?_cons_of_ne_nil ne]
  | true =>
    obtain ⟨b,_,tail⟩ := List.mem_flatMap.mp hxs
    obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp tail
    have len := Gluing.cap_length hys
    have ne : ys≠[] := by intro e; simp [e] at len
    change accepts event (List.replicate n false) (r-p.offset-b.offset) ys = true ↔
      ((p::b::ys).getLast?.any event && decide (residue ys+b.offset+p.offset=r)) = true
    rw [all_unmarked event n _ ys len,phase_two,List.getLast?_cons_of_ne_nil (List.cons_ne_nil b ys),
      List.getLast?_cons_of_ne_nil ne]

def markedSchedule (n j : Nat) :=
  List.replicate (5*j) false ++ block true (List.replicate (n-5*j-5) false)

/-- The uniform estimate summed over all disjoint ten-belt blocks of
the actual closed tube. It holds separately for each residue and event. -/
theorem closed_marked_average (event : Tile → Bool) (extra : Bool) (r : Residue) (n : Nat) :
    546*(n/5)*(closedCodes 5 (belts extra n) FiveFold.majorityRed).countP
        (fun x => x.getLast?.any event && decide (residue x=r)) ≤
      1135*((List.range (n/5)).map (fun j => closedCount event extra r (markedSchedule n j))).sum := by
  rw [← closed_unmarked]
  have one (j : Nat) (hj : j<n/5) :
      546*closedCount event extra r (List.replicate n false) ≤
      1135*closedCount event extra r (markedSchedule n j) := by
    have eq : List.replicate (5*j) false ++ block false (List.replicate (n-5*j-5) false) =
        List.replicate n false := by
      unfold block
      repeat rw [← List.replicate_succ]
      rw [← List.replicate_add]
      congr 1
      omega
    exact eq ▸ closed_mark event extra r (List.replicate (5*j) false) (List.replicate (n-5*j-5) false)
  have sum (m : Nat) (hm : m≤n/5) :
      m*(546*closedCount event extra r (List.replicate n false)) ≤
        1135*((List.range m).map (fun j => closedCount event extra r (markedSchedule n j))).sum := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,List.range_succ,List.map_append,List.sum_append,Nat.mul_add]
      exact Nat.add_le_add (ih (by omega)) (by simpa only [List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Nat.add_zero] using one m (by omega))
  simpa only [Nat.mul_left_comm,Nat.mul_assoc] using sum (n/5) le_rfl
end ParityTunneling.GradedGluing
