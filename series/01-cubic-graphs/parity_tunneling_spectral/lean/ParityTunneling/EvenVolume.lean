import ParityTunneling.ScheduledDegree
import ParityTunneling.MarkedCuts
import ParityTunneling.CapEvents
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Transport weighted counts of single-cycle witnesses to the balanced
six-fold quotient and its opposite-spoke cut. -/
namespace ParityTunneling.EvenVolume
open Tait.Nanotube Tait.Nanotube.Connectivity
open SixOrbits BlockSwitches Spectral Finset

noncomputable instance (L : Nat) (s : Sector) : Fintype (Orbits L s) := by
  classical
  let e := indexWithNames L s
  haveI : Finite (Orbits L s) := Finite.of_surjective (fun i => (e i).1) (fun q =>
    ⟨e.symm (q,1),by simp⟩)
  exact Fintype.ofFinite _

private theorem list_sum (xs : List α) (f : α → Nat) :
    (xs.map f).sum = ∑ i : Fin xs.length, f xs[i.val] := by
  have e := congrArg (fun ys : List α => (ys.map f).sum) (List.ofFn_getElem (xs:=xs))
  simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_apply] using e.symm

theorem six_weighted_lifts (L : Nat) (s : Sector) (f : Orbits L s → Nat) :
    (∑ i : Fin (closedCodes 6 L s.accepts).length,
      f (orbit ⟨(closedCodes 6 L s.accepts)[i.val],List.getElem_mem i.isLt⟩)) =
      6*∑ q : Orbits L s, f q := by
  classical
  let e := indexWithNames L s
  have c : Fintype.card Names=6 := by simpa only [Nat.card_eq_fintype_card] using names_count
  calc
    _ = ∑ i, (fun t : Orbits L s × Names => f t.1) (e i) := rfl
    _ = ∑ z : Orbits L s × Names, f z.1 := e.sum_comp (fun z : Orbits L s × Names => f z.1)
    _ = _ := by simp [Fintype.sum_prod_type,c,Finset.mul_sum]

private def chooseEvent (b : Bool) (p : Tile) := opposite p.upper == b

private theorem accepts_iff {L} (x : CodeAt L .balanced) (b : Bool) :
    x.val.getLast?.any (chooseEvent b)=(polar (orbit x) == b) := by
  rw [projected_polar]
  have nonempty : x.val≠[] := by
    obtain ⟨p,_,part⟩ := List.mem_flatMap.mp x.property
    obtain ⟨xs,_,eq⟩ := List.mem_map.mp part
    rw [← eq]; exact List.cons_ne_nil _ _
  cases h : x.val.getLast? with
  | none => exact False.elim (nonempty (List.getLast?_eq_none_iff.mp h))
  | some t => rfl

private theorem count_list (xs : List α) (p : α → Bool) :
    xs.countP p=(xs.map (fun x => if p x then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.countP_cons,List.map_cons,List.sum_cons,ih]; omega

theorem polar_count (L : Nat) (b : Bool) :
    (closedCodes 6 L Sector.balanced.accepts).countP (fun x => x.getLast?.any (chooseEvent b)) =
    6*sideSize (fun q : Orbits L .balanced => polar q == b) := by
  rw [count_list,list_sum,sideSize,← six_weighted_lifts]
  exact Finset.sum_congr rfl (fun i _ => congrArg (fun bit : Bool => if bit then 1 else 0)
    (accepts_iff ⟨_,List.getElem_mem i.isLt⟩ b))

/-- The weighted contribution of the orbit targets that admit a certified
interior switch, taken over the quotient polar side. A vertex with more
than one witness for the same target counts the target once. -/
def Interior {L} (q t : Orbits L .balanced) := ∃ x : Source 6 L, sixProject x=q ∧ Witnessed sixProject x t
noncomputable def interiorVolume (L : Nat) (b : Bool) : Nat := ∑ q : Orbits L .balanced,
  if polar q == b then Nat.card {t // Interior q t} else 0

private theorem average_of_lifts (L n : Nat) (b : Bool)
    (count : 1636*(n/3)*(closedCodes 6 L Sector.balanced.accepts).countP (fun x => x.getLast?.any (chooseEvent b)) ≤
      2251*degreeSum (sixProject (L:=L)) (fun x => x.getLast?.any (chooseEvent b))) :
    1636*(n/3)*sideSize (fun q : Orbits L .balanced => polar q == b) ≤ 2251*interiorVolume L b := by
  classical
  let accept := fun x : Code => x.getLast?.any (chooseEvent b)
  let W := fun q : Orbits L .balanced => if polar q == b then Nat.card {t // Interior q t} else 0
  have comp (x : CodeAt L .balanced) : countedDegree (sixProject (L:=L)) accept x.val ≤ W (orbit x) := by
    simp only [countedDegree,show x.val∈closedCodes 6 L (sector 6) from x.property,dif_pos,accept,
      accepts_iff,W]
    split
    · let inclusion (z : {t // Witnessed sixProject x t}) : {t // Interior (orbit x) t} :=
        ⟨z.val,x,rfl,z.property⟩
      exact Nat.card_le_card_of_injective inclusion (fun _ _ e =>
        Subtype.ext (congrArg (fun z : {t // Interior (orbit x) t} => z.val) e))
    · exact le_rfl
  have lift : degreeSum (sixProject (L:=L)) accept ≤ 6*interiorVolume L b := by
    rw [degreeSum,list_sum]
    change _ ≤ 6*∑ q, W q
    rw [← six_weighted_lifts]
    exact Finset.sum_le_sum (fun i _ => comp ⟨_,List.getElem_mem i.isLt⟩)
  rw [polar_count] at count
  have scaled := count.trans (Nat.mul_le_mul_left 2251 lift)
  have cancelled : 6*(1636*(n/3)*sideSize (fun q : Orbits L .balanced => polar q == b)) ≤
      6*(2251*interiorVolume L b) := by
    convert scaled using 1 <;> ring
  exact (Nat.le_of_mul_le_mul_left cancelled (by decide))

theorem quotient_average (n : Nat) (b : Bool) :
    1636*(n/3)*sideSize (fun q : Orbits (2*n+1) .balanced => polar q == b) ≤
      2251*interiorVolume (2*n+1) b :=
  average_of_lifts _ n b (six_degree_sum (chooseEvent b) n)

theorem odd_quotient_average (n : Nat) (b : Bool) :
    1636*(n/3)*sideSize (fun q : Orbits (2*n) .balanced => polar q == b) ≤
      2251*interiorVolume (2*n) b :=
  average_of_lifts _ n b (odd_six_degree_sum (chooseEvent b) n)

theorem sides_positive (t : Nat) (b : Bool) :
    0<sideSize (fun q : Orbits (3+2*t) .balanced => polar q == b) := by
  obtain ⟨x,hx,cap⟩ := CapEvents.six_sides t b
  have pos : 0<(closedCodes 6 (3+2*t) Sector.balanced.accepts).countP (fun y => y.getLast?.any (chooseEvent b)) := by
    exact List.countP_pos_iff.mpr ⟨x,hx,cap⟩
  rw [polar_count] at pos
  omega

theorem order (t : Nat) : 2≤Fintype.card (Orbits (2*(t+3)+1) .balanced) := by
  let L := 2*(t+3)+1
  have h := balanced_quotient_larger L (by dsimp [L]; omega)
  obtain ⟨m,d⟩ := nonbalanced_quotient_sizes L
  rw [m,d,Nat.card_eq_fintype_card] at h
  have p : 0<2^(L+1) := Nat.two_pow_pos _
  change 2≤Fintype.card (Orbits L .balanced)
  omega

/-- This last graph-theoretic implication records the two adjacency
hypotheses on the same physical quotient. The quotient volume estimate
and the nonempty polar sides have already been discharged. -/
theorem estimates_of_adjacency (t : Nat) (G : SimpleGraph (Orbits (2*(t+3)+1) .balanced))
    [DecidableEq (Orbits (2*(t+3)+1) .balanced)] [DecidableRel G.Adj]
    (localMoves : ∀ q z, Interior q z → G.Adj q z) (polarMoves : ∀ q, across G polar q≤4) :
    conductance G polar ≤ 4/((1636/2251)*(((t+3)/3 : Nat):ℝ)) ∧
    gap G (order t) ≤ 8/((1636/2251)*(((t+3)/3 : Nat):ℝ)) := by
  let n := t+3
  let L := 2*n+1
  have lower (b : Bool) : 1636*(n/3)*sideSize (fun q : Orbits L .balanced => polar q == b) ≤
      2251*volumeNat G (fun q => polar q == b) := by
    apply (quotient_average n b).trans
    apply Nat.mul_le_mul_left
    unfold interiorVolume volumeNat
    apply Finset.sum_le_sum
    intro q _
    split <;> rename_i side
    · let emb (z : {z // Interior q z}) : G.neighborSet q := ⟨z.val,localMoves q z.val z.property⟩
      exact (Nat.card_le_card_of_injective emb (fun _ _ eq =>
        Subtype.ext (congrArg (fun z : G.neighborSet q => z.val) eq))).trans_eq
        ((Nat.card_eq_fintype_card).trans (G.card_neighborSet_eq_degree q))
    · exact le_rfl
  let m := min (sideSize (polar (L:=L) (s:=.balanced))) (sideSize (fun q : Orbits L .balanced => !(polar q)))
  have pop (b : Bool) : 0<sideSize (fun q : Orbits L .balanced => polar q == b) := by
    rw [show L=3+2*(t+2) by dsimp [L,n]; omega]
    exact sides_positive (t+2) b
  have hm : 0<(m:ℝ) := by exact_mod_cast lt_min (by simpa using pop true) (by simpa using pop false)
  have blocks : 0<(n/3:Nat) := by dsimp [n]; omega
  have d : 0<(1636/2251:ℝ)*((n/3:Nat):ℝ) := by positivity
  have vol (b : Bool) : (1636/2251:ℝ)*((n/3:Nat):ℝ)*m ≤ volume G (fun q => polar q == b) := by
    have hm' : m ≤ sideSize (fun q : Orbits L .balanced => polar q == b) := by
      cases b <;> simp [m]
    have bound := (Nat.mul_le_mul_left (1636*(n/3)) hm').trans (lower b)
    have realB : (1636:ℝ)*((n/3:Nat):ℝ)*m ≤ 2251*volumeNat G (fun q => polar q == b) := by exact_mod_cast bound
    rw [volume_eq_nat]
    linarith
  have crossing := boundary_le_min_size G polar 4 polarMoves
  exact ⟨conductance_le_of_volumes G polar hm d (by norm_num) crossing
    (by simpa [n] using vol true) (by simpa [n] using vol false),
    gap_le_of_volumes G (order t) polar m _ hm d crossing
    (by simpa [n] using vol true) (by simpa [n] using vol false)⟩

theorem gap_of_adjacency (t : Nat) (G : SimpleGraph (Orbits (2*(t+3)+1) .balanced))
    [DecidableEq (Orbits (2*(t+3)+1) .balanced)] [DecidableRel G.Adj]
    (localMoves : ∀ q z, Interior q z → G.Adj q z) (polarMoves : ∀ q, across G polar q≤4) :
    gap G (order t) ≤ 8/((1636/2251)*(((t+3)/3 : Nat):ℝ)) :=
  (estimates_of_adjacency t G localMoves polarMoves).2

theorem inverse_length_of_adjacency (t : Nat) (G : SimpleGraph (Orbits (2*(t+3)+1) .balanced))
    [DecidableEq (Orbits (2*(t+3)+1) .balanced)] [DecidableRel G.Adj]
    (localMoves : ∀ q z, Interior q z → G.Adj q z) (polarMoves : ∀ q, across G polar q≤4) :
    gap G (order t) ≤ (96/(1636/2251))/((2*(t+3)+2 : Nat):ℝ) := by
  have b : (2*(t+3)+2-1)/6=(t+3)/3 := by omega
  exact (gap_of_adjacency t G localMoves polarMoves).trans
    (by simpa only [b] using six_block_rate (2*(t+3)+2) (by omega))
end ParityTunneling.EvenVolume
