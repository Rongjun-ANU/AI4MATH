import ParityTunneling.Gluing
import ParityTunneling.SixOrbits

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Balanced fillings and both north-polar events on tubes with an even
number of belts. Four north belts already admit both polar events for
every incoming balanced word. -/
namespace ParityTunneling.OddGluing
open Tait.Nanotube Tait.Nanotube.Connectivity Gluing

def closedCount (event : Tile → Bool) (flags : List Bool) :=
  (closedCodes 6 (2*flags.length) Sector.balanced.accepts).countP
    (fun x => accepts event flags (x.drop 1))
private def south := (ends 6 Sector.balanced.accepts).map Tile.upper
private theorem close (event : Tile → Bool) (flags : List Bool) :
    closedCount event flags=(south.map (row event flags)).sum := by
  simp only [closedCount,closedCodes,List.countP_flatMap,List.countP_map,Function.comp_def,
    List.drop_succ_cons,List.drop_zero,south,List.map_map,row]
private theorem covered {v : Word} (hv : v∈south) : ∃ i : Cut, word i=v := by
  have test : south.all (fun x => (List.finRange 90).any (fun j => decide (word j=x)))=true := by native_decide
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp (List.all_eq_true.mp test v hv)
  exact ⟨i,of_decide_eq_true hi⟩
private theorem marked (event : Tile → Bool) (outside inside : List Bool) :
    1636*closedCount event (outside ++ false::false::false::inside) ≤
      2251*closedCount event (outside ++ false::true::false::inside) := by
  rw [close,close]; apply sum_bounds
  intro v hv
  obtain ⟨j,rfl⟩ := covered hv
  exact prefix_mark event outside inside j
theorem unmarked (event : Tile → Bool) (n : Nat) :
    closedCount event (List.replicate n false)=
    (closedCodes 6 (2*n) Sector.balanced.accepts).countP (fun x => x.getLast?.any event) := by
  simp only [closedCount,List.length_replicate]
  apply List.countP_congr
  intro x hx
  obtain ⟨p,_,tail⟩ := List.mem_flatMap.mp hx
  obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp tail
  have len := cap_length hy
  have ne : ys≠[] := by intro e; simp [e] at len
  simp [all_unmarked event n ys len,List.getLast?_cons_of_ne_nil ne]

theorem average (event : Tile → Bool) (n : Nat) :
    1636*(n/3)*(closedCodes 6 (2*n) Sector.balanced.accepts).countP (fun x => x.getLast?.any event) ≤
      2251*((List.range (n/3)).map (fun j => closedCount event (markedSchedule n j))).sum := by
  rw [← unmarked]; exact sum_marked _ (marked event) n

def cap (b : Bool) (p : Tile) := SixOrbits.opposite p.upper == b
private def fourTest := [false,true].all (fun b => (List.finRange 90).all (fun i =>
  decide (row (fun _ => true) [false,false] (word i) ≤ 16*row (cap b) [false,false] (word i))))
private theorem four_belts_checked : fourTest=true := by native_decide
private theorem four_belts (b : Bool) (i : Cut) :
    row (fun _ => true) [false,false] (word i) ≤ 16*row (cap b) [false,false] (word i) :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp four_belts_checked b (by cases b <;> simp)) i
    (List.mem_finRange i))
private theorem uniform (b : Bool) (xs : List Bool) (j : Cut) :
    row (fun _ => true) (xs++[false,false]) (word j) ≤ 16*row (cap b) (xs++[false,false]) (word j) := by
  induction xs generalizing j with
  | nil => simpa only [List.nil_append] using four_belts b j
  | cons f fs ih =>
    simp only [List.cons_append]
    rw [congrFun (row_matrix _ f _) j,congrFun (row_matrix _ f _) j]
    simp only [Matrix.vecMul,dotProduct,Finset.mul_sum,← Nat.mul_assoc]
    exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right (matrix f i j) (ih i))

theorem total_le_polar (n : Nat) (b : Bool) :
    (closedCodes 6 (2*(n+2)) Sector.balanced.accepts).length ≤
      16*(closedCodes 6 (2*(n+2)) Sector.balanced.accepts).countP (fun x => x.getLast?.any (cap b)) := by
  let states := closedCodes 6 (2*(n+2)) Sector.balanced.accepts
  have all : states.countP (fun x => x.getLast?.any (fun _ => true))=states.length := by
    apply List.countP_eq_length.mpr
    intro x hx
    obtain ⟨p,_,part⟩ := List.mem_flatMap.mp hx
    obtain ⟨ys,_,rfl⟩ := List.mem_map.mp part
    cases last : (p::ys).getLast? with
    | none => exact False.elim (List.cons_ne_nil _ _ (List.getLast?_eq_none_iff.mp last))
    | some t => rfl
  change states.length ≤ _
  rw [← all]
  dsimp only [states]
  rw [← unmarked,← unmarked,close,close]
  let flags := List.replicate (n+2) false
  have sums (vs : List Word) (sub : ∀ v∈vs, v∈south) :
      (vs.map (row (fun _ => true) flags)).sum ≤ 16*(vs.map (row (cap b) flags)).sum := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      obtain ⟨j,rfl⟩ := covered (sub v (by simp))
      have tail := ih (fun u hu => sub u (List.mem_cons_of_mem _ hu))
      have head := uniform b (List.replicate n false) j
      have eq : flags=List.replicate n false++[false,false] := by simp [flags,List.replicate_add]
      simp only [List.map_cons,List.sum_cons,Nat.mul_add,eq] at tail ⊢
      exact Nat.add_le_add head tail
  exact sums south (fun _ h => h)
end ParityTunneling.OddGluing
