import ParityTunneling.ScheduledDegree
import ParityTunneling.ComponentSizes
import ParityTunneling.CapEvents
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The five-fold polar event, sector sizes, and distinct interior switch
targets on actual global-color orbits. -/
namespace ParityTunneling.FiveVolume
open Tait.Nanotube Tait.Nanotube.Connectivity FiveFoldQuotient BlockSwitches

noncomputable instance (L : Nat) : Fintype (QuotientColoring L) := by
  classical
  let e := red_lift_equiv L
  letI : Finite (RedLift L) := inferInstanceAs (Finite {x // x∈closedCodes 5 L FiveFold.majorityRed})
  haveI := Finite.of_surjective (fun x => (e x).1) (fun q => ⟨e.symm (q,true),by simp⟩)
  exact Fintype.ofFinite _

noncomputable def index (L : Nat) :
    Fin (closedCodes 5 L FiveFold.majorityRed).length ≃ QuotientColoring L × Bool :=
  (List.Nodup.getEquiv _ (FiveFold.labelled_coverage L).1).trans (red_lift_equiv L)

theorem weighted_lifts (L : Nat) (f : QuotientColoring L → Nat) :
    (∑ i : Fin (closedCodes 5 L FiveFold.majorityRed).length,
      f (fiveProject ⟨(closedCodes 5 L FiveFold.majorityRed)[i.val],List.getElem_mem i.isLt⟩)) =
      2*∑ q : QuotientColoring L, f q := by
  classical
  calc
    _ = ∑ i, (fun t : QuotientColoring L × Bool => f t.1) (index L i) := rfl
    _ = ∑ z : QuotientColoring L × Bool, f z.1 :=
      (index L).sum_comp (fun z : QuotientColoring L × Bool => f z.1)
    _ = _ := by simp [Fintype.sum_prod_type,Finset.mul_sum,two_mul]

private def observe (x : Code) := x.getLast?.any CapEvents.fiveEvent
private theorem unchanged (n : Residue) (p : Tile) :
    CapEvents.fiveEvent (renameTile 1 n p)=CapEvents.fiveEvent p := by
  simp only [CapEvents.fiveEvent,renameTile,List.length_map,List.getElem?_map]
  cases z : p.edgeColors[p.upper.length]? with
  | none => rfl
  | some c => cases c <;> rfl

private theorem sameLast (L : Nat) (xs : Code) :
    (renameCap 1 L xs).getLast?.any CapEvents.fiveEvent=observe xs ∧
    (renameCap 1 L xs=[] ↔ xs=[]) := by
  induction L generalizing xs with
  | zero =>
    constructor
    · simp only [renameCap,List.getLast?_map,observe]
      cases eq : xs.getLast? with | none => rfl | some t => exact unchanged 1 t
    · simp [renameCap]
  | succ L ih =>
    cases xs with
    | nil => exact ⟨rfl,Iff.rfl⟩
    | cons t ts =>
      refine ⟨?_,by simp [renameCap]⟩
      by_cases emp : ts=[]
      · subst ts
        simp only [renameCap,(ih []).2.mpr rfl,observe,List.getLast?_singleton,Option.any_some]
        exact unchanged 2 t
      · simpa only [renameCap,observe,List.getLast?_cons_of_ne_nil emp,
          List.getLast?_cons_of_ne_nil (fun h => emp ((ih ts).2.mp h))] using (ih ts).1

noncomputable def polar {L} (q : QuotientColoring L) := observe ((red_lift_equiv L).symm (q,true)).val

theorem projected {L} (x : Source 5 L) : polar (fiveProject x)=observe x.val := by
  apply red_observable observe _ x
  intro y
  cases eq : y.val with
  | nil => rfl
  | cons p xs =>
    by_cases emp : xs=[]
    · subst xs
      simp only [rename,(sameLast L []).2.mpr rfl,observe,List.getLast?_singleton,Option.any_some]
      exact unchanged 1 p
    · simpa only [rename,observe,List.getLast?_cons_of_ne_nil emp,
        List.getLast?_cons_of_ne_nil (fun h => emp ((sameLast L xs).2.mp h))] using (sameLast L xs).1

def Interior {L} (q z : QuotientColoring L) :=
  ∃ x : Source 5 L, fiveProject x=q ∧ Witnessed fiveProject x z

noncomputable def selected {L} (h : 2≤L+1) (r : Residue) (b : Bool) (q : QuotientColoring L) :=
  (polar q == b) && decide (quotientResidue (L+1) h q=r)

private theorem observations {L} (x : Source 5 L) (h : 2≤L+1) (r : Residue) (b : Bool) :
    (x.val.getLast?.any (fun t => CapEvents.fiveEvent t == b) && decide (residue x.val=r)) =
    selected h r b (fiveProject x) := by
  have ne : x.val≠[] := by
    obtain ⟨p,_,tem⟩ := List.mem_flatMap.mp x.property
    obtain ⟨ys,_,eq⟩ := List.mem_map.mp tem
    rw [← eq]; exact List.cons_ne_nil _ _
  simp only [selected,projected,observe]
  cases eq : x.val.getLast? with
  | none => exact False.elim (ne (List.getLast?_eq_none_iff.mp eq))
  | some t => rfl

private theorem list_sum (xs : List α) (f : α → Nat) :
    (xs.map f).sum=∑ i : Fin xs.length, f xs[i.val] := by
  have t := congrArg (fun ys : List α => (ys.map f).sum) (List.ofFn_getElem (xs:=xs))
  simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_apply] using t.symm

private theorem count_sum (xs : List α) (p : α → Bool) :
    xs.countP p=(xs.map (fun x => if p x then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.countP_cons,List.map_cons,List.sum_cons,ih]; omega

theorem polar_count (L : Nat) (h : 2≤L+1) (r : Residue) (b : Bool) :
    (closedCodes 5 L FiveFold.majorityRed).countP (fun x =>
      x.getLast?.any (fun t => CapEvents.fiveEvent t == b) && decide (residue x=r)) =
    2*(∑ q : QuotientColoring L, if selected h r b q then 1 else 0) := by
  rw [count_sum,list_sum,← weighted_lifts]
  exact Finset.sum_congr rfl (fun i _ => congrArg (fun test : Bool => if test then 1 else 0)
    (observations ⟨_,List.getElem_mem i.isLt⟩ h r b))

theorem quotient_average (extra : Bool) (n : Nat) (r : Residue) (b : Bool)
    (h : 2≤GradedGluing.belts extra n+1) :
    let L := GradedGluing.belts extra n
    546*(n/5)*(∑ q : QuotientColoring L, if selected h r b q then 1 else 0) ≤
    1135*(∑ q : QuotientColoring L, if selected h r b q then Nat.card {z // Interior q z} else 0) := by
  classical
  let L := GradedGluing.belts extra n
  let accept (x : Code) := x.getLast?.any (fun t => CapEvents.fiveEvent t == b) && decide (residue x=r)
  let W (q : QuotientColoring L) := if selected h r b q then Nat.card {z // Interior q z} else 0
  have each (x : Source 5 L) : countedDegree (fiveProject (L:=L)) accept x.val ≤ W (fiveProject x) := by
    simp only [countedDegree,x.property,dif_pos,accept,observations x h r b,W]
    split
    · let inc (z : {y // Witnessed fiveProject x y}) : {y // Interior (fiveProject x) y} :=
        ⟨z.val,x,rfl,z.property⟩
      exact Nat.card_le_card_of_injective inc (fun _ _ eq => Subtype.ext
        (congrArg (fun c : {y // Interior (fiveProject x) y} => c.val) eq))
    · exact le_rfl
  have lifts : degreeSum (fiveProject (L:=L)) accept ≤ 2*∑ q, W q := by
    rw [degreeSum,list_sum,← weighted_lifts]
    exact Finset.sum_le_sum (fun i _ => each ⟨_,List.getElem_mem i.isLt⟩)
  have count := five_degree_sum (fun t => CapEvents.fiveEvent t == b) extra r n
  rw [polar_count _ h] at count
  have both := count.trans (Nat.mul_le_mul_left 1135 lifts)
  dsimp only
  have cancelled : 2*(546*(n/5)*(∑ q : QuotientColoring L, if selected h r b q then 1 else 0)) ≤
      2*(1135*∑ q, W q) := by convert both using 1 <;> ring
  exact Nat.le_of_mul_le_mul_left cancelled (by decide)
end ParityTunneling.FiveVolume
