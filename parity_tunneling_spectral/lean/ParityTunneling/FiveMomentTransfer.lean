import ParityTunneling.GradedGluing
import ParityTunneling.CapEvents

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The first moment of the number of strictly interior cycles in disjoint
two-belt windows, with the north-cap event and the exact residue retained. -/
namespace ParityTunneling.FiveMoment
open Tait.Nanotube Tait.Nanotube.Connectivity GradedWindows
open Matrix
abbrev Endpoint := Word × Residue
def endpoint (i : State) : Endpoint := (word i,phase i)

def incomingCycles (v : Endpoint) : List (Endpoint × Nat) :=
  (beltTiles false v.1).flatMap fun l => (beltTiles true l.upper).map fun h =>
    ((h.upper,v.2-l.offset-h.offset),Windows.cycleMultiplicity 5 l h)

private def table := Array.ofFn (n:=80) (fun j => incomingCycles (endpoint j))
def coeff (marked : Bool) (i j : State) : Nat := ((table[j.val]!).filter (fun t =>
  decide (t.1=endpoint i))).foldl (fun s t => s + (if marked then t.2 else 1)) 0
def south (extra : Bool) (r : Residue) : List Endpoint :=
  (ends 5 FiveFold.majorityRed).flatMap fun p => if extra then
    (beltTiles true p.upper).map (fun l => (l.upper,r-p.offset-l.offset))
  else [(p.upper,r-p.offset)]
def terminal (extra : Bool) (r : Residue) (i : State) := (south extra r).count (endpoint i)

/-- Starting at the south cap, skip the unpaired belt if there is one.
Only disjoint pairs lying entirely between the caps are counted. -/
def inPairs : Code → Nat
  | l::h::xs => Windows.cycleMultiplicity 5 l h + inPairs xs
  | _ => 0
def totalCycles (extra : Bool) (xs : Code) := inPairs (xs.drop (if extra then 2 else 1))
def accepts (r : Residue) (xs : Code) := xs.getLast?.any CapEvents.fiveEvent && decide (residue xs=r)
def population (extra : Bool) (r : Residue) (n : Nat) :=
  (closedCodes 5 (GradedGluing.belts extra n) FiveFold.majorityRed).countP (accepts r)
def totalMoment (extra : Bool) (r : Residue) (n : Nat) :=
  (((closedCodes 5 (GradedGluing.belts extra n) FiveFold.majorityRed).filter (accepts r)).map (totalCycles extra)).sum

private def weight (marked : Bool) (r : Residue) (xs : Code) :=
  if accepts r xs then (if marked then inPairs xs else 1) else 0
def row (marked : Bool) (n : Nat) (v : Endpoint) :=
  ((codes (2*n) v.1).map (weight marked v.2)).sum
def start (i : State) := ((poleTiles true (word i)).filter fun p =>
  CapEvents.fiveEvent p && decide (p.offset=phase i)).length

private theorem sum_add (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs <;> simp_all <;> omega
private theorem sum_scale (xs : List α) (a : Nat) (f : α → Nat) :
    (xs.map (fun x => a*f x)).sum=a*(xs.map f).sum := by induction xs <;> simp_all [Nat.mul_add]
private theorem count_ones (xs : List α) (f : α → Bool) :
    (xs.map (fun x => if f x then 1 else 0)).sum=xs.countP f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h,ih,Nat.add_comm]
private theorem peel (p : Tile) {xs : Code} (ne : xs≠[]) (r : Residue) :
    accepts r (p::xs)=accepts (r-p.offset) xs := by
  apply Bool.eq_iff_iff.mpr
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.getLast?_cons_of_ne_nil ne]
  apply and_congr_right'
  change residue xs+p.offset=r ↔ residue xs=r-p.offset
  exact (by decide : ∀ a b t : Residue, a+b=t ↔ a=t-b) (residue xs) p.offset r
private theorem nonempty_codes {n v xs} (hx : xs∈codes n v) : xs≠[] := by
  have l := Gluing.cap_length hx; intro e; simp [e] at l
private theorem two (l h : Tile) {xs : Code} (ne : xs≠[]) (r : Residue) (b : Bool) :
    weight b r (l::h::xs)=weight b (r-l.offset-h.offset) xs+
      (if b then Windows.cycleMultiplicity 5 l h else 0)*weight false (r-l.offset-h.offset) xs := by
  simp only [weight,peel l (List.cons_ne_nil h xs),peel h ne,inPairs]
  cases b <;> cases accepts (r-l.offset-h.offset) xs <;> simp [Nat.add_comm]

private theorem row_one (b : Bool) (n : Nat) (v : Endpoint) :
    row b (n+1) v = ((incomingCycles v).map (fun t => row b n t.1 +
      (if b then t.2 else 0)*row false n t.1)).sum := by
  unfold row
  rw [show 2*(n+1)=2*n+1+1 by omega]
  simp only [codes,show (2*n+1)%2=1 by omega,show (2*n)%2=0 by omega,
    show (1==0)=false by decide,beq_self_eq_true,
    Gluing.bind_sum,List.map_map,Function.comp_def,incomingCycles]
  congr 1; apply List.map_congr_left; intro l _
  congr 1; apply List.map_congr_left; intro h _
  rw [← sum_scale,← sum_add]
  congr 1; apply List.map_congr_left; intro xs hx
  exact two l h (nonempty_codes hx) v.2 b

private def tickets (b : Bool) (v : Endpoint) := (incomingCycles v).flatMap (fun t =>
  List.replicate (if b then t.2 else 1) t.1)
private theorem entries : ∀ (b : Bool) (j : State), (tickets b (endpoint j)).Perm
    ((List.finRange 80).flatMap fun i => List.replicate (coeff b i j) (endpoint i)) := by native_decide
private theorem outgoing (b : Bool) (j : State) (f : Endpoint → Nat) :
    ((incomingCycles (endpoint j)).map (fun t => (if b then t.2 else 1)*f t.1)).sum =
      ∑ i : State, f (endpoint i)*coeff b i j := by
  have eq := ((entries b j).map f).sum_eq
  simp only [tickets,Gluing.bind_sum,List.map_replicate,List.sum_replicate,smul_eq_mul,
    List.finRange,List.map_ofFn,List.sum_ofFn] at eq
  simpa only [Nat.mul_comm (coeff b _ j),Function.comp_apply] using eq

abbrev Vec := State → Nat
def matrix (b : Bool) : Matrix State State Nat := coeff b
def counts (n : Nat) : Vec := fun i => row false n (endpoint i)
def moments (n : Nat) : Vec := fun i => row true n (endpoint i)
theorem step_counts (n : Nat) : counts (n+1)=counts n ᵥ* matrix false := by
  funext j
  simpa only [counts,row_one,Bool.false_eq_true,ite_false,zero_mul,add_zero,one_mul,Matrix.vecMul,dotProduct,matrix]
    using outgoing false j (row false n)
theorem step_moments (n : Nat) :
    moments (n+1)=moments n ᵥ* matrix false + counts n ᵥ* matrix true := by
  funext j
  change row true (n+1) _=_; rw [row_one,sum_add]
  simpa only [moments,counts,Bool.false_eq_true,ite_false,ite_true,one_mul,Matrix.vecMul,dotProduct,
    Pi.add_apply,matrix] using congrArg₂ (·+·) (outgoing false j (row true n)) (outgoing true j (row false n))
theorem initial : counts 0=start ∧ moments 0=0 := by
  constructor <;> funext i
  · exact (by native_decide : ∀ i : State, counts 0 i=start i) i
  · exact (by native_decide : ∀ i : State, moments 0 i=0) i

private theorem ends_sum (e : Bool) (r : Residue) (f : Endpoint → Nat) :
    ((south e r).map f).sum=∑ i : State, f (endpoint i)*terminal e r i := by
  have cert : ∀ (e : Bool) (r : Residue), (south e r).Perm ((List.finRange 80).flatMap fun i =>
    List.replicate (terminal e r i) (endpoint i)) := by native_decide
  have eq := ((cert e r).map f).sum_eq
  simpa only [Gluing.bind_sum,List.map_replicate,List.sum_replicate,smul_eq_mul,List.finRange,
    List.map_ofFn,List.sum_ofFn,Nat.mul_comm (terminal e r _),Function.comp_apply] using eq

private def closedWeight (b e : Bool) (r : Residue) (xs : Code) :=
  if accepts r xs then (if b then totalCycles e xs else 1) else 0
private theorem finish (b e : Bool) (r : Residue) (n : Nat) :
    ((closedCodes 5 (GradedGluing.belts e n) FiveFold.majorityRed).map (closedWeight b e r)).sum =
      ((south e r).map (row b n)).sum := by
  cases e with
  | false =>
    simp only [GradedGluing.belts,ite_false,Bool.false_eq_true,closedCodes,south,Gluing.bind_sum,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,List.map_map,Function.comp_def]
    congr 1; apply List.map_congr_left; intro p _
    unfold row
    congr 1; apply List.map_congr_left; intro xs hx
    simp [closedWeight,totalCycles,weight,peel p (nonempty_codes hx)]
  | true =>
    simp only [GradedGluing.belts,ite_true,closedCodes,south,Gluing.bind_sum,codes,show (2*n)%2=0 by omega,beq_self_eq_true,
      List.map_map,Function.comp_def]
    congr 1; apply List.map_congr_left; intro p _
    congr 1; apply List.map_congr_left; intro l _
    unfold row
    congr 1; apply List.map_congr_left; intro xs hx
    simp [closedWeight,totalCycles,weight,peel p (List.cons_ne_nil l xs),peel l (nonempty_codes hx)]

theorem closed (e : Bool) (r : Residue) (n : Nat) :
    population e r n=dotProduct (counts n) (terminal e r) ∧
    totalMoment e r n=dotProduct (moments n) (terminal e r) := by
  constructor
  · rw [population,← count_ones]
    exact (finish false e r n).trans (ends_sum e r (row false n))
  · rw [totalMoment,Gluing.select_sum]
    exact (finish true e r n).trans (ends_sum e r (row true n))
end ParityTunneling.FiveMoment
