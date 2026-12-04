import ParityTunneling.FiveConditionedMean
import ParityTunneling.FiveVolume
import ParityTunneling.Diameter

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Uniform averages over distinct quotient colorings in the specified polar
sector and residue. The two red-majority lifts count identical cycles. -/
namespace ParityTunneling.FiveMoment
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows FiveFoldQuotient BlockSwitches
open Filter Asymptotics

private theorem cycle_swap {v : Word} (width : v.length=5) {l h : Tile}
    (lo : l∈beltTiles false v) (hi : h∈beltTiles true l.upper) :
    Windows.cycleMultiplicity 5 (renameTile 1 2 l) (renameTile 1 2 h)=Windows.cycleMultiplicity 5 l h := by
  have ok : (words 5).all (fun u => (beltTiles false u).all (fun l => (beltTiles true l.upper).all (fun h =>
    decide (Windows.cycleMultiplicity 5 (renameTile 1 2 l) (renameTile 1 2 h)=Windows.cycleMultiplicity 5 l h))))=true := by
    native_decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok v
    ((mem_words _ _).mpr width)) l lo) h hi)
private theorem swapped_pairs (n : Nat) {v : Word} {xs : Code} (width : v.length=5) (valid : xs∈codes (2*n) v) :
    inPairs (renameCap 1 (2*n) xs)=inPairs xs := by
  induction n generalizing v xs with
  | zero =>
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp valid
    rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega] at valid ⊢
    obtain ⟨l,lo,tail⟩ := List.mem_flatMap.mp valid
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp tail
    obtain ⟨h,hi,tail⟩ := List.mem_flatMap.mp hy
    obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp tail
    have low : l∈beltTiles false v := by simpa [show (2*n+1)%2=1 by omega] using lo
    have high : h∈beltTiles true l.upper := by simpa [show (2*n)%2=0 by omega] using hi
    simp only [renameCap,inPairs,cycle_swap width low high,ih ((belt_local hi).1.trans ((belt_local lo).1.trans width)) hx]
private theorem swap_closed (e : Bool) (n : Nat) (x : RedLift (GradedGluing.belts e n)) :
    totalCycles e (rename (GradedGluing.belts e n) 1 x.val)=totalCycles e x.val := by
  obtain ⟨p,hp,tail⟩ := List.mem_flatMap.mp x.property
  obtain ⟨xs,hx,eq⟩ := List.mem_map.mp tail
  rw [← eq]
  cases e with
  | false => exact swapped_pairs n (ends_good hp).1 hx
  | true =>
    obtain ⟨l,hl,ts⟩ := List.mem_flatMap.mp hx
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp ts
    exact swapped_pairs n ((belt_local hl).1.trans (ends_good hp).1) hy

noncomputable def orbitCycles (e : Bool) (n : Nat) (q : QuotientColoring (GradedGluing.belts e n)) :=
  totalCycles e ((red_lift_equiv _).symm (q,true)).val
private theorem projects (e : Bool) (n : Nat) (x : RedLift (GradedGluing.belts e n)) :
    orbitCycles e n (fiveProject x)=totalCycles e x.val := by
  let test (v : Code) := decide (totalCycles e v=totalCycles e x.val)
  have keep (w : RedLift (GradedGluing.belts e n)) : test (rename (GradedGluing.belts e n) 1 w.val)=test w.val := by
    unfold test; rw [swap_closed e n w]
  have result := red_observable test keep x
  exact of_decide_eq_true (result.trans (decide_eq_true rfl))

noncomputable def chosen (e high : Bool) (n : Nat) (hk : 2≤GradedGluing.belts e n+1)
    (q : QuotientColoring (GradedGluing.belts e n)) :=
  FiveVolume.polar q && decide (quotientResidue (GradedGluing.belts e n+1) hk q=residueFor e high)
noncomputable def quotientMean (e high : Bool) (n : Nat) : ℝ :=
  if hk : 2≤GradedGluing.belts e n+1 then
    (∑ q, if chosen e high n hk q then orbitCycles e n q else 0 : Nat) /
    ((∑ q, if chosen e high n hk q then 1 else 0 : Nat) : ℝ)
  else 0

theorem quotient_mean_eq (e high : Bool) (n : Nat) (hk : 2≤GradedGluing.belts e n+1) :
    quotientMean e high n=mean e high n := by
  let L := GradedGluing.belts e n
  let r := residueFor e high
  have select (x : RedLift L) : accepts r x.val=chosen e high n hk (fiveProject x) := by
    unfold accepts chosen
    rw [FiveVolume.projected (L:=L) x]; rfl
  have sums (b : Bool) :
      (if b then totalMoment e r n else population e r n) =
      2*∑ q, if chosen e high n hk q then (if b then orbitCycles e n q else 1) else 0 := by
    let f (x : Code) := if accepts r x then (if b then totalCycles e x else 1) else 0
    have arr : (if b then totalMoment e r n else population e r n) =
        ((closedCodes 5 L FiveFold.majorityRed).map f).sum := by
      cases b
      · have ones (xs : List Code) : xs.countP (accepts r)=(xs.map (fun x => if accepts r x then 1 else 0)).sum := by
          induction xs with
          | nil => rfl
          | cons x xs ih => cases hx : accepts r x <;> simp [hx,ih,Nat.add_comm]
        exact ones _
      · simp [totalMoment,f,Gluing.select_sum,L]
    rw [arr,← FiveVolume.weighted_lifts]
    have idx := congrArg (fun xs : List Code => (xs.map f).sum)
      (List.ofFn_getElem (xs:=closedCodes 5 L FiveFold.majorityRed))
    rw [← idx,List.map_ofFn,List.sum_ofFn]
    apply Finset.sum_congr rfl; intro i _
    let x : RedLift L := ⟨_,List.getElem_mem (l:=closedCodes 5 L FiveFold.majorityRed) i.isLt⟩
    change f x.val=if chosen e high n hk (fiveProject x) then (if b then orbitCycles e n (fiveProject x) else 1) else 0
    unfold f; rw [select x,projects e n x]
  have a := sums false; have b := sums true
  simp only [Bool.false_eq_true,ite_false,ite_true] at a b
  rw [quotientMean,dite_eq_left hk,mean,show residueFor e high=r from rfl,b,a,Nat.cast_mul,Nat.cast_mul]
  push_cast; ring

theorem quotient_conditioned_mean_bigO (e high : Bool) :
    (fun n : Nat => quotientMean e high n - bulk*((GradedGluing.belts e n + 1 : Nat) : ℝ)/2)
      =O[atTop] (fun _ : Nat => (1:ℝ)) := by
  apply (Asymptotics.isBigO_congr (f₂:=fun n : Nat => mean e high n - bulk*((GradedGluing.belts e n + 1 : Nat) : ℝ)/2)
    ?_ Filter.EventuallyEq.rfl).mpr (conditioned_mean_bigO e high)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [quotient_mean_eq e high n (by cases e <;> simp [GradedGluing.belts] <;> omega)]

theorem closure_residue (e high : Bool) (n : Nat) :
    residueFor e high=CapEvents.fiveResidue (GradedGluing.belts e n) high := by
  apply Fin.ext
  cases e <;> cases high <;> simp [residueFor,CapEvents.fiveResidue,GradedGluing.belts] <;> omega

private theorem choose_error {f g : Nat → ℝ} (p : Nat → Bool)
    (a : f =O[atTop] (fun _ : Nat => (1:ℝ))) (b : g =O[atTop] (fun _ : Nat => (1:ℝ))) :
    (fun k => if p k then f k else g k) =O[atTop] (fun _ : Nat => (1:ℝ)) := by
  obtain ⟨C,hC⟩ := isBigO_iff.mp a
  obtain ⟨D,hD⟩ := isBigO_iff.mp b
  apply isBigO_iff.mpr
  refine ⟨max C D,?_⟩
  filter_upwards [hC,hD] with k hk dk
  cases step : p k <;> simp_all only [ite_true,ite_false,Bool.false_eq_true,norm_one,mul_one]
  · exact dk.trans (le_max_right _ _)
  · exact hk.trans (le_max_left _ _)

/-- The residue may depend arbitrarily on the actual tube length. -/
theorem all_lengths (high : Nat → Bool) :
    (fun k : Nat => quotientMean ((k-1)%2==1) (high k) ((k-1)/2) - bulk*(k:ℝ)/2)
      =O[atTop] (fun _ : Nat => (1:ℝ)) := by
  let m (k : Nat) := (k-1)/2
  let f (e h : Bool) (k : Nat) := quotientMean e h (m k) - bulk*((GradedGluing.belts e (m k)+1 : Nat):ℝ)/2
  have grow : Tendsto m atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b; exact ⟨2*b+1,fun n hn => by dsimp [m]; omega⟩
  have bound (e h : Bool) : f e h =O[atTop] (fun _ : Nat => (1:ℝ)) :=
    (quotient_conditioned_mean_bigO e h).comp_tendsto grow
  have side (e : Bool) := choose_error high (bound e true) (bound e false)
  have both := choose_error (fun k => (k-1)%2==1) (side true) (side false)
  refine (isBigO_congr ?_ Filter.EventuallyEq.rfl).mpr both
  filter_upwards [eventually_ge_atTop 1] with k hk
  have length : GradedGluing.belts ((k-1)%2==1) (m k)+1=k := by
    dsimp [GradedGluing.belts,m]; split <;> rename_i b <;> simp_all <;> omega
  change _=if (k-1)%2==1 then _ else _
  cases he : ((k-1)%2==1) <;> cases high k <;> simp only [he,f,ite_true,Bool.false_eq_true,ite_false] at length ⊢ <;>
    rw [length]

/-- The event is S₂ in the unique largest physical component, whose residue
is selected by the cardinalities of the two quotient components. -/
theorem largest_conditioned_mean_bigO :
    let high (k : Nat) := if h : 2≤(k-1)+1 then Diameter.larger (k-1) h else false
    (fun k : Nat => quotientMean ((k-1)%2==1) (high k) ((k-1)/2) - bulk*(k:ℝ)/2)
      =O[atTop] (fun _ : Nat => (1:ℝ)) :=
  all_lengths _
end ParityTunneling.FiveMoment
