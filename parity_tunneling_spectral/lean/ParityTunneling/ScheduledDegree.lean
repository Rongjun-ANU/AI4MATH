import ParityTunneling.OrbitSwitches
import ParityTunneling.GradedGluing
import ParityTunneling.OddGluing
import Mathlib.Data.Fintype.Sets

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Double counting on complete tubes with caps. Each vertex counted on the
right of the degree estimates is a distinct color orbit that is reached
by one certified interior cycle. The average is over labeled lifts. -/
namespace ParityTunneling.BlockSwitches
open Tait.Nanotube Tait.Nanotube.Connectivity

noncomputable def certifiedDegree {w L : Nat} {Q : Type} (project : Source w L → Q) (x : Source w L) :=
  Nat.card {q // Witnessed project x q}

private theorem degree_count {w L b : Nat} {Q : Type} (project : Source w L → Q) (x : Source w L)
    (pos : Fin b → Nat) (inj : Nonempty (Marked w x.val pos ↪ {q // Witnessed project x q}))
    (f : Nat → Bool) (ok : ∀ j : Fin b, f j.val=true → markedAt w (pos j) x.val=true) :
    (List.range b).countP f ≤ certifiedDegree project x := by
  classical
  let ys := (List.range b).filter f
  letI : Finite (Source w L) := inferInstanceAs (Finite {z // z∈closedCodes w L (sector w)})
  let rep (q : {q // Witnessed project x q}) := q.property.2.choose
  have proj (q : {q // Witnessed project x q}) : project (rep q)=q.val := q.property.2.choose_spec.1
  letI : Finite {q // Witnessed project x q} := Finite.of_injective rep
    (fun a b e => Subtype.ext ((proj a).symm.trans ((congrArg project e).trans (proj b))))
  let fwd (z : {v // v∈ys}) : Marked w x.val pos :=
    let j : Fin b := ⟨z.val,List.mem_range.mp (List.mem_filter.mp z.property).1⟩
    ⟨j,ok j (List.mem_filter.mp z.property).2⟩
  have inject : Function.Injective fwd := fun _ _ e => Subtype.ext (congrArg (fun j => j.val.val) e)
  let e := List.Nodup.getEquiv ys (List.nodup_range.sublist List.filter_sublist)
  let emb := e.toEmbedding.trans ((⟨fwd,inject⟩ : _ ↪ _).trans inj.some)
  have card := Nat.card_le_card_of_injective emb emb.injective
  simpa only [Nat.card_fin,List.countP_eq_length_filter,ys,certifiedDegree] using card

private theorem double_count (js : List Nat) (xs : List Code) (sel : Nat → Code → Bool) :
    (js.map (fun j => xs.countP (sel j))).sum = (xs.map (fun x => js.countP (fun j => sel j x))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    clear ih
    induction js with
    | nil => simp
    | cons j js sub =>
      simp only [List.map_cons,List.sum_cons]
      rw [sub]
      simp only [List.countP_cons]
      cases h : sel j x <;> simp only [h,ite_true,ite_false,Bool.false_eq_true] <;> omega

private theorem six_skip (ev : Tile → Bool) (i : Nat) (rest : List Bool) (xs : Code)
    (h : Gluing.accepts ev (List.replicate i false ++ true::rest) xs=true) : markedAt 6 (2*i) xs=true := by
  induction i generalizing xs with
  | zero => cases xs with
    | nil => contradiction
    | cons l tail => cases tail with
      | nil => contradiction
      | cons u ys => exact (Bool.and_eq_true_iff.mp h).1
  | succ i ih => cases xs with
    | nil => simpa [List.replicate_succ,Gluing.accepts] using h
    | cons l tail => cases tail with
      | nil => simpa [List.replicate_succ,Gluing.accepts] using h
      | cons u ys =>
        simpa only [Nat.mul_succ,markedAt,List.drop_succ_cons] using
          ih ys (by simpa [List.replicate_succ,Gluing.accepts] using h)

private theorem five_skip (ev : Tile → Bool) (i : Nat) (rest : List Bool) (r : Residue) (xs : Code)
    (h : GradedGluing.accepts ev (List.replicate i false ++ true::rest) r xs=true) : markedAt 5 (2*i) xs=true := by
  induction i generalizing xs r with
  | zero => cases xs with
    | nil => contradiction
    | cons l tail => cases tail with
      | nil => contradiction
      | cons u ys => exact (Bool.and_eq_true_iff.mp h).1
  | succ i ih => cases xs with
    | nil => simpa [List.replicate_succ,GradedGluing.accepts] using h
    | cons l tail => cases tail with
      | nil => simpa [List.replicate_succ,GradedGluing.accepts] using h
      | cons u ys =>
        simpa only [Nat.mul_succ,markedAt,List.drop_succ_cons] using
          ih (r-l.offset-u.offset) ys (by simpa [List.replicate_succ,GradedGluing.accepts] using h)

private theorem six_cap {ev flags xs} (h : Gluing.accepts ev flags xs=true) : xs.getLast?.any ev=true := by
  induction flags generalizing xs with
  | nil => cases xs with
    | nil => contradiction
    | cons p tail => cases tail with | nil => exact h | cons _ _ => contradiction
  | cons b bs ih => cases xs with
    | nil => contradiction
    | cons l ls => cases ls with
      | nil => contradiction
      | cons u us =>
        have tail := ih (Bool.and_eq_true_iff.mp h).2
        have ne : us≠[] := by intro e; simp [e] at tail
        simpa [List.getLast?_cons_of_ne_nil ne] using tail

private theorem add_phases : ∀ a b c r : Residue, a=r-b-c → a+c+b=r := by decide
private theorem add_phase : ∀ a b r : Residue, a=r-b → a+b=r := by decide

private theorem five_cap {ev flags r xs} (h : GradedGluing.accepts ev flags r xs=true) :
    xs.getLast?.any ev=true ∧ residue xs=r := by
  induction flags generalizing xs r with
  | nil => cases xs with
    | nil => contradiction
    | cons p tail => cases tail with
      | nil => exact ⟨(Bool.and_eq_true_iff.mp h).1,by simpa [residue] using of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩
      | cons _ _ => contradiction
  | cons b bs ih => cases xs with
    | nil => contradiction
    | cons l ls => cases ls with
      | nil => contradiction
      | cons u us =>
        obtain ⟨cap,rr⟩ := ih (Bool.and_eq_true_iff.mp h).2
        have ne : us≠[] := by intro e; simp [e] at cap
        exact ⟨by simpa [List.getLast?_cons_of_ne_nil ne] using cap,add_phases _ _ _ _ rr⟩

noncomputable def countedDegree {w L : Nat} {Q : Type} (project : Source w L → Q) (accept : Code → Bool) (x : Code) : Nat :=
  open Classical in if h : x∈closedCodes w L (sector w) then if accept x then certifiedDegree project ⟨x,h⟩ else 0 else 0

noncomputable def degreeSum {w L : Nat} {Q : Type} (project : Source w L → Q) (accept : Code → Bool) :=
  ((closedCodes w L (sector w)).map (countedDegree project accept)).sum

private theorem summed {w L b : Nat} {Q : Type} (project : Source w L → Q)
    (accept : Code → Bool) (sel : Nat → Code → Bool)
    (bound : ∀ x : Source w L, (List.range b).countP (fun j => sel j x.val) ≤ certifiedDegree project x)
    (selected : ∀ j, j<b → ∀ x, sel j x=true → accept x=true) :
    ((List.range b).map (fun j => (closedCodes w L (sector w)).countP (sel j))).sum ≤ degreeSum project accept := by
  classical
  rw [double_count]
  unfold degreeSum
  apply List.sum_le_sum
  intro x hx
  by_cases ev : accept x=true
  · simpa [countedDegree,hx,ev] using bound ⟨x,hx⟩
  · have zero : (List.range b).countP (fun j => sel j x)=0 :=
      List.countP_eq_zero.mpr (fun j hj yes => ev (selected j (List.mem_range.mp hj) x yes))
    simp [countedDegree,ev,hx,zero]

theorem six_degree_sum (event : Tile → Bool) (n : Nat) :
    1636*(n/3)*(closedCodes 6 (2*n+1) Sector.balanced.accepts).countP (fun x => x.getLast?.any event) ≤
      2251*degreeSum (sixProject (L:=2*n+1)) (fun x => x.getLast?.any event) := by
  let sel j (x : Code) := Gluing.accepts event (Gluing.markedSchedule n j) (x.drop 2)
  let pos (j : Fin (n/3)) := 6*j.val+4
  have mark (x : Code) (j : Fin (n/3)) (h : sel j.val x=true) : markedAt 6 (pos j) x=true := by
    have e := six_skip event (3*j.val+1) (false::List.replicate (n-3*j.val-3) false) (x.drop 2)
      (by simpa only [sel,Gluing.markedSchedule,List.replicate_add,List.replicate_one,List.append_assoc,List.cons_append,
        List.nil_append] using h)
    simpa only [markedAt,List.drop_drop,show 2+2*(3*j.val+1)=pos j by dsimp [pos]; omega,
      show 2*(3*j.val+1)+2=pos j by dsimp [pos]; omega] using e
  have valid (j : Fin (n/3)) : Eligible (2*n+1) (pos j) := by
    exact ⟨6*j.val+3,n-3*j.val-2,rfl,by omega⟩
  have apart (i j : Fin (n/3)) (h : i<j) : pos i+2≤pos j := by dsimp [pos]; omega
  have hsum := summed (sixProject (L:=2*n+1)) (fun x => x.getLast?.any event) sel
    (fun x => degree_count _ x pos (six_injection x pos valid apart) _ (mark x.val)) (by
      intro j hj x h
      have cap := six_cap h
      cases x with
      | nil => exact cap
      | cons p xs => cases xs with
        | nil => contradiction
        | cons q ys =>
          have ne : ys≠[] := by intro e; simp [e] at cap
          simpa [List.getLast?_cons_of_ne_nil ne] using cap)
  apply (Gluing.closed_marked_average event n).trans
  apply Nat.mul_le_mul_left
  convert hsum using 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have len : (Gluing.markedSchedule n j).length=n := by
    simp [Gluing.markedSchedule]; have := List.mem_range.mp hj; omega
  simp [Gluing.closedCount,len,sel,sector]

theorem odd_six_degree_sum (event : Tile → Bool) (n : Nat) :
    1636*(n/3)*(closedCodes 6 (2*n) Sector.balanced.accepts).countP (fun x => x.getLast?.any event) ≤
      2251*degreeSum (sixProject (L:=2*n)) (fun x => x.getLast?.any event) := by
  let sel j (x : Code) := Gluing.accepts event (Gluing.markedSchedule n j) (x.drop 1)
  let pos (j : Fin (n/3)) := 6*j.val+3
  have mark (x : Code) (j : Fin (n/3)) (h : sel j.val x=true) : markedAt 6 (pos j) x=true := by
    have e := six_skip event (3*j.val+1) (false::List.replicate (n-3*j.val-3) false) (x.drop 1)
      (by simpa only [sel,Gluing.markedSchedule,List.replicate_add,List.replicate_one,List.append_assoc,List.cons_append,
        List.nil_append] using h)
    simpa only [markedAt,List.drop_drop,show 1+2*(3*j.val+1)=pos j by dsimp [pos]; omega,
      show 2*(3*j.val+1)+1=pos j by dsimp [pos]; omega] using e
  have valid (j : Fin (n/3)) : Eligible (2*n) (pos j) := by
    exact ⟨6*j.val+2,n-3*j.val-2,rfl,by omega⟩
  have apart (i j : Fin (n/3)) (h : i<j) : pos i+2≤pos j := by dsimp [pos]; omega
  have hsum := summed (sixProject (L:=2*n)) (fun x => x.getLast?.any event) sel
    (fun x => degree_count _ x pos (six_injection x pos valid apart) _ (mark x.val)) (by
      intro j hj x h
      have cap := six_cap h
      cases x with
      | nil => exact cap
      | cons p xs =>
        have ne : xs≠[] := by intro e; simp [e] at cap
        simpa [List.getLast?_cons_of_ne_nil ne] using cap)
  apply (OddGluing.average event n).trans
  apply Nat.mul_le_mul_left
  convert hsum using 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have len : (Gluing.markedSchedule n j).length=n := by
    simp [Gluing.markedSchedule]; have := List.mem_range.mp hj; omega
  simp [OddGluing.closedCount,len,sel,sector]

theorem five_degree_sum (event : Tile → Bool) (extra : Bool) (r : Residue) (n : Nat) :
    546*(n/5)*(closedCodes 5 (GradedGluing.belts extra n) FiveFold.majorityRed).countP
      (fun x => x.getLast?.any event && decide (residue x=r)) ≤
      1135*degreeSum (fiveProject (L:=GradedGluing.belts extra n))
        (fun x => x.getLast?.any event && decide (residue x=r)) := by
  let sel j := GradedGluing.observer event extra (GradedGluing.markedSchedule n j) r
  let pos (j : Fin (n/5)) := 10*j.val+5+extra.toNat
  have strip (j : Nat) (rr : Residue) (ys : Code)
      (h : GradedGluing.accepts event (GradedGluing.markedSchedule n j) rr ys=true) :
      markedAt 5 (2*(5*j+2)) ys=true :=
    five_skip event (5*j+2) (false::false::List.replicate (n-5*j-5) false) rr ys (by
      rw [List.replicate_add,List.append_assoc]
      exact h)
  have mark (x : Code) (j : Fin (n/5)) (h : sel j.val x=true) : markedAt 5 (pos j) x=true := by
    cases x with
    | nil => contradiction
    | cons p xs =>
      cases extra with
      | false =>
        have he : pos j=2*(5*j.val+2)+1 := by dsimp [pos]; omega
        simpa only [he,markedAt,List.drop_succ_cons] using strip j.val _ xs h
      | true => cases xs with
        | nil => contradiction
        | cons q ys =>
          have he : pos j=2*(5*j.val+2)+1+1 := by dsimp [pos]; omega
          simpa only [he,markedAt,List.drop_succ_cons] using strip j.val _ ys h
  have valid (j : Fin (n/5)) : Eligible (GradedGluing.belts extra n) (pos j) := by
    refine ⟨10*j.val+4+extra.toNat,n-5*j.val-3,?_,?_⟩ <;>
      cases extra <;> dsimp [pos,GradedGluing.belts] <;> omega
  have apart (i j : Fin (n/5)) (h : i<j) : pos i+2≤pos j := by dsimp [pos]; omega
  have selected (j : Nat) (_ : j<n/5) (x : Code) (h : sel j x=true) :
      (x.getLast?.any event && decide (residue x=r))=true := by
    cases x with
    | nil => contradiction
    | cons p xs =>
      cases extra with
      | false =>
        obtain ⟨cap,rr⟩ := five_cap (show GradedGluing.accepts event _ (r-p.offset) xs=true from h)
        have ne : xs≠[] := by intro e; simp [e] at cap
        exact Bool.and_eq_true_iff.mpr ⟨by simpa [List.getLast?_cons_of_ne_nil ne] using cap,
          decide_eq_true (add_phase _ _ _ rr)⟩
      | true => cases xs with
        | nil => contradiction
        | cons q ys =>
          obtain ⟨cap,rr⟩ := five_cap (show GradedGluing.accepts event _ (r-p.offset-q.offset) ys=true from h)
          have ne : ys≠[] := by intro e; simp [e] at cap
          exact Bool.and_eq_true_iff.mpr ⟨by simpa [List.getLast?_cons_of_ne_nil ne] using cap,
            decide_eq_true (add_phases _ _ _ _ rr)⟩
  have hsum := summed (fiveProject (L:=GradedGluing.belts extra n))
    (fun x => x.getLast?.any event && decide (residue x=r)) sel
    (fun x => degree_count _ x pos (five_injection x pos valid apart) _ (mark x.val)) selected
  apply (GradedGluing.closed_marked_average event extra r n).trans
  apply Nat.mul_le_mul_left
  convert hsum using 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have len : (GradedGluing.markedSchedule n j).length=n := by
    simp [GradedGluing.markedSchedule,GradedGluing.block]; have := List.mem_range.mp hj; omega
  simp only [GradedGluing.closedCount,len,sel,sector,ite_true]
end ParityTunneling.BlockSwitches
