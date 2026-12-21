import ParityTunneling.Windows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
A marked two-belt insertion in an arbitrary closed six-fold tube.
The observable is evaluated on the actual colored tiles of each code. -/
namespace ParityTunneling.Gluing
open Tait.Nanotube Tait.Nanotube.Connectivity
open Matrix Finset
set_option maxRecDepth 8192
abbrev Cut := Fin 90
def word (i : Cut) := Windows.balancedCuts[i.val]!
def matrix (b : Bool) : Matrix Cut Cut Nat := fun i j =>
  ((if b then Windows.six.marked else Windows.six.paths)[i.val]!)[j.val]!

/-- Flags are listed from south to north, one per pair of belts.
The north-cap event may inspect its full proper coloring. -/
def accepts (event : Tile → Bool) : List Bool → Code → Bool
  | [], [p] => event p
  | b::bs,lo::hi::xs => (!b || Windows.markedTiles 6 lo hi) && accepts event bs xs
  | _,_ => false

def row (event : Tile → Bool) (bs : List Bool) (v : Word) : Nat :=
  (codes (2*bs.length) v).countP (accepts event bs)

private def endpoints (b : Bool) (v : Word) : List Word :=
  (beltTiles false v).flatMap fun lo =>
    ((beltTiles true lo.upper).filter (fun hi => !b || Windows.markedTiles 6 lo hi)).map Tile.upper

theorem bind_sum (xs : List α) (out : α → List β) (f : β → Nat) :
    ((xs.flatMap out).map f).sum = (xs.map fun x => ((out x).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,ih]

theorem select_sum (xs : List α) (p : α → Bool) (f : α → Nat) :
    ((xs.filter p).map f).sum = (xs.map fun x => if p x then f x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih]

theorem gate (b : Bool) (xs : List α) (p : α → Bool) :
    xs.countP (fun y => b && p y) = if b then xs.countP p else 0 := by
  cases b <;> simp

private theorem row_glue (event : Tile → Bool) (b : Bool) (bs : List Bool) (v : Word) :
    row event (b::bs) v = ((endpoints b v).map (row event bs)).sum := by
  unfold row
  rw [show 2*(b::bs).length = 2*bs.length+1+1 by simp; omega]
  simp only [codes,show (2*bs.length+1)%2=1 by omega,show (2*bs.length)%2=0 by omega,
    beq_self_eq_true,show (1==0)=false by decide,List.countP_flatMap,List.countP_map,
    Function.comp_def,accepts,gate]
  rw [endpoints,bind_sum]
  simp only [List.map_map,Function.comp_def,select_sum]

/-- An exact comparison of the list of actual tile endpoints with the
matrix multiplicities, retaining repetitions of proper fillings. -/
private theorem entry_lists : ∀ (b : Bool) (j : Cut),
    (endpoints b (word j)).Perm ((List.finRange 90).flatMap
      (fun i => List.replicate (matrix b i j) (word i))) := by native_decide

theorem row_matrix (event : Tile → Bool) (b : Bool) (bs : List Bool) :
    (fun j => row event (b::bs) (word j)) = (fun i => row event bs (word i)) ᵥ* matrix b := by
  funext j
  rw [row_glue,((entry_lists b j).map (row event bs)).sum_eq,bind_sum]
  simp only [List.map_replicate,List.sum_replicate,smul_eq_mul]
  change ((List.finRange 90).map _).sum = ∑ i : Cut, row event bs (word i)*matrix b i j
  rw [List.finRange,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  exact Nat.mul_comm _ _

private def table (A : Windows.Matrix) : Matrix Cut Cut Nat := fun i j => (A[i.val]!)[j.val]!

private def materialize (A : Matrix Cut Cut Nat) : Windows.Matrix :=
  Array.ofFn fun i : Cut => Array.ofFn (A i)

private theorem read_materialize (A : Matrix Cut Cut Nat) : table (materialize A) = A := by
  ext i j
  simp [table,materialize,getElem!_pos,i.isLt,j.isLt]

private theorem array_mul (b : Bool) :
    matrix false * matrix b = table (Windows.multiply Windows.six.paths
      (if b then Windows.six.marked else Windows.six.paths)) := by
  have h : materialize (matrix false * matrix b) = Windows.multiply Windows.six.paths
      (if b then Windows.six.marked else Windows.six.paths) := by cases b <;> native_decide
  exact (read_materialize _).symm.trans (congrArg table h)

private theorem triple (b : Bool) : matrix false * matrix b * matrix false =
    table (if b then Windows.sixMarkedMiddle else Windows.sixCubed) := by
  rw [array_mul]
  have h : materialize (table (Windows.multiply Windows.six.paths
      (if b then Windows.six.marked else Windows.six.paths)) * matrix false) =
        (if b then Windows.sixMarkedMiddle else Windows.sixCubed) := by cases b <;> native_decide
  exact (read_materialize _).symm.trans (congrArg table h)

private theorem middle (event : Tile → Bool) (bs : List Bool) (j : Cut) :
    1636*row event (false::false::false::bs) (word j) ≤
      2251*row event (false::true::false::bs) (word j) := by
  have eval (b : Bool) : (fun m => row event (false::b::false::bs) (word m)) =
      (fun i => row event bs (word i)) ᵥ* table (if b then Windows.sixMarkedMiddle else Windows.sixCubed) := by
    rw [row_matrix,row_matrix,row_matrix,Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,← mul_assoc,triple]
  rw [congrFun (eval false) j,congrFun (eval true) j]
  change 1636*(∑ i : Cut, row event bs (word i)*(Windows.sixCubed[i.val]!)[j.val]!) ≤
    2251*(∑ i : Cut, row event bs (word i)*(Windows.sixMarkedMiddle[i.val]!)[j.val]!)
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [Nat.mul_left_comm] using
    Nat.mul_le_mul_left (row event bs (word i)) ((Windows.six_marked_minimum.1 i j).2)

theorem prefix_mark (event : Tile → Bool) (outside inside : List Bool) (j : Cut) :
    1636*row event (outside ++ false::false::false::inside) (word j) ≤
      2251*row event (outside ++ false::true::false::inside) (word j) := by
  induction outside generalizing j with
  | nil => exact middle event inside j
  | cons b bs ih =>
    simp only [List.cons_append]
    rw [congrFun (row_matrix event b _) j,congrFun (row_matrix event b _) j]
    simp only [Matrix.vecMul,dotProduct,Finset.mul_sum,← Nat.mul_assoc]
    exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right (matrix b i j) (ih i))

private def southWords : List Word :=
  (ends 6 Sector.balanced.accepts).flatMap (fun p => (beltTiles true p.upper).map Tile.upper)

/-- Number of full labeled balanced colorings with the selected windows
marked and the given north-cap event. The south cap and its adjoining
unpaired belt lie outside every marked window. Here k = 2*flags.length+2. -/
def closedCount (event : Tile → Bool) (flags : List Bool) : Nat :=
  (closedCodes 6 (2*flags.length+1) Sector.balanced.accepts).countP
    (fun xs => accepts event flags (xs.drop 2))

private theorem close_row (event : Tile → Bool) (flags : List Bool) :
    closedCount event flags = (southWords.map (row event flags)).sum := by
  simp only [closedCount,closedCodes,codes,show (2*flags.length)%2=0 by omega,beq_self_eq_true,
    List.countP_flatMap,List.countP_map,Function.comp_def,List.drop_succ_cons,List.drop_zero,
    southWords,bind_sum,List.map_map,row]

private theorem south_covered {v : Word} (hv : v∈southWords) : ∃ i : Cut, word i=v := by
  have test : southWords.all (fun x => (List.finRange 90).any (fun j => decide (word j=x)))=true := by
    native_decide
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp (List.all_eq_true.mp test v hv)
  exact ⟨i,of_decide_eq_true hi⟩

theorem sum_bounds (ws : List Word) (a b : Word → Nat)
    (h : ∀ v ∈ ws, 1636*a v ≤ 2251*b v) :
    1636*(ws.map a).sum ≤ 2251*(ws.map b).sum := by
  induction ws with
  | nil => simp
  | cons v vs ih =>
    have head := h v (by simp)
    have tail := ih (fun w hw => h w (by simp [hw]))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

/-- The exact local lower bound holds on each side of any north-cap
event, for each exhibited six-belt block of the closed physical tube. -/
theorem closed_mark (event : Tile → Bool) (outside inside : List Bool) :
    1636*closedCount event (outside ++ false::false::false::inside) ≤
      2251*closedCount event (outside ++ false::true::false::inside) := by
  rw [close_row,close_row]
  apply sum_bounds
  intro v hv
  obtain ⟨j,rfl⟩ := south_covered hv
  exact prefix_mark event outside inside j

theorem cap_length {L v x} (hx : x ∈ codes L v) : x.length=L+1 := by
  induction L generalizing v x with
  | zero => obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx; rfl
  | succ L ih =>
    obtain ⟨p,_,tail⟩ := List.mem_flatMap.mp hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp tail
    simp [ih hy]

theorem all_unmarked (event : Tile → Bool) (n : Nat) (xs : Code) (h : xs.length=2*n+1) :
    accepts event (List.replicate n false) xs = xs.getLast?.any event := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      have len : xs.length=0 := by simpa only [List.length_cons,Nat.mul_zero,Nat.zero_add,Nat.succ.injEq] using h
      obtain rfl := List.length_eq_zero_iff.mp len
      rfl
  | succ n ih =>
    cases xs with
    | nil => simp at h
    | cons l ls =>
      cases ls with
      | nil => simp at h
      | cons u us =>
        have len : us.length=2*n+1 := by simp at h; omega
        have ne : us≠[] := by intro e; simp [e] at len
        simpa [List.replicate_succ,accepts,List.getLast?_cons_of_ne_nil ne] using ih us len

theorem closed_unmarked (event : Tile → Bool) (n : Nat) :
    closedCount event (List.replicate n false) =
      (closedCodes 6 (2*n+1) Sector.balanced.accepts).countP (fun x => x.getLast?.any event) := by
  simp only [closedCount,List.length_replicate]
  apply List.countP_congr
  intro x hx
  obtain ⟨p,_,tail⟩ := List.mem_flatMap.mp hx
  obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp tail
  obtain ⟨b,_,tail⟩ := List.mem_flatMap.mp hys
  obtain ⟨zs,hzs,rfl⟩ := List.mem_map.mp tail
  have len := cap_length hzs
  have ne : zs≠[] := by intro e; simp [e] at len
  simp [all_unmarked event n zs len,List.getLast?_cons_of_ne_nil ne]

def markedSchedule (n j : Nat) :=
  List.replicate (3*j) false ++ false::true::false::List.replicate (n-3*j-3) false

theorem sum_marked (count : List Bool → Nat)
    (step : ∀ outside inside, 1636*count (outside ++ false::false::false::inside) ≤
      2251*count (outside ++ false::true::false::inside)) (n : Nat) :
    1636*(n/3)*count (List.replicate n false) ≤
      2251*((List.range (n/3)).map (fun j => count (markedSchedule n j))).sum := by
  have one (j : Nat) (hj : j<n/3) :
      1636*count (List.replicate n false) ≤ 2251*count (markedSchedule n j) := by
    have eq : List.replicate (3*j) false ++ false::false::false::List.replicate (n-3*j-3) false =
        List.replicate n false := by
      rw [← List.replicate_succ,← List.replicate_succ,← List.replicate_succ,← List.replicate_add]
      congr 1
      omega
    exact eq ▸ step (List.replicate (3*j) false) (List.replicate (n-3*j-3) false)
  have sum (m : Nat) (hm : m≤n/3) :
      m*(1636*count (List.replicate n false)) ≤
        2251*((List.range m).map (fun j => count (markedSchedule n j))).sum := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,List.range_succ,List.map_append,List.sum_append,Nat.mul_add]
      exact Nat.add_le_add (ih (by omega)) (by simpa only [List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Nat.add_zero] using one m (by omega))
  simpa only [Nat.mul_left_comm,Nat.mul_assoc] using sum (n/3) le_rfl

/-- The sum of the numbers of marked blocks over all proper labeled
colorings with a fixed north cap event is at least δ times the number of
available disjoint blocks times the number of colorings. -/
theorem closed_marked_average (event : Tile → Bool) (n : Nat) :
    1636*(n/3)*(closedCodes 6 (2*n+1) Sector.balanced.accepts).countP
        (fun x => x.getLast?.any event) ≤
      2251*(((List.range (n/3)).map (fun j => closedCount event (markedSchedule n j))).sum) := by
  rw [← closed_unmarked]
  exact sum_marked _ (closed_mark event) n

end ParityTunneling.Gluing
