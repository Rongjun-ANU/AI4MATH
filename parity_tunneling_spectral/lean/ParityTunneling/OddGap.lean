import ParityTunneling.EvenGap
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
An independent inverse-length bound on the full odd six-fold Kempe
graph. Balanced colorings on either polar side supply the volume.
Unbalanced colorings are included in the graph and in the boundary. -/
namespace ParityTunneling.OddGap
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows
open SixOrbits PhysicalMoves Spectral
open Filter Asymptotics

def allNames {L} (x : Labeled L .balanced) : Labeled L .all :=
  ⟨x.val,x.property.1,x.property.2.1,rfl⟩
private def includeOrbit {L} : Orbits L .balanced → Orbits L .all :=
  Quotient.lift (fun x => Quotient.mk _ (allNames x)) (by
    rintro x y ⟨s,eq⟩
    exact Quotient.sound ⟨s,Subtype.ext (congrArg (fun u : Labeled L .balanced => u.val) eq)⟩)
def inclusion (L : Nat) : Orbits L .balanced ↪ Orbits L .all where
  toFun := includeOrbit
  inj' := by
    intro q z
    induction q using Quotient.inductionOn with
    | _ x =>
      induction z using Quotient.inductionOn with
      | _ y =>
        intro eq
        obtain ⟨s,hs⟩ := (Quotient.exact eq : MulAction.orbitRel Names (Labeled L .all) (allNames x) (allNames y))
        exact Quotient.sound ⟨s,Subtype.ext (congrArg (fun u : Labeled L .all => u.val) hs)⟩
private theorem same_polar {L} (q : Orbits L .balanced) : polar (inclusion L q)=polar q := by
  induction q using Quotient.inductionOn with | _ x => rfl
theorem preserves_adj {L} {q z : Orbits L .balanced} (e : (graph L .balanced).Adj q z) :
    (graph L .all).Adj (inclusion L q) (inclusion L z) := by
  obtain ⟨ne,x,y,rfl,rfl,move⟩ := e
  exact ⟨(inclusion L).injective.ne ne,allNames x,allNames y,rfl,rfl,move⟩

theorem all_count (L : Nat) : Fintype.card (Orbits L .all) = Fintype.card (Orbits L .balanced) +
    Fintype.card (Orbits L .monochromatic) + Fintype.card (Orbits L .twoColors) := by
  have pp : (ends 6 Sector.all.accepts).Perm ((ends 6 Sector.balanced.accepts) ++
    (ends 6 Sector.monochromatic.accepts) ++ (ends 6 Sector.twoColors.accepts)) := by native_decide
  have decomp := (pp.map (fun t => (codes L t.upper).length)).sum_eq
  have raw (s : Sector) : (closedCodes 6 L s.accepts).length=((ends 6 s.accepts).map
      (fun t => (codes L t.upper).length)).sum := by simp [closedCodes,List.length_flatMap]
  simp only [List.map_append,List.sum_append,← raw] at decomp
  have card (s : Sector) : (closedCodes 6 L s.accepts).length=6*Fintype.card (Orbits L s) := by
    have t := quotient_count L s
    rw [Nat.card_eq_fintype_card] at t
    unfold TubeCounts.closed at t
    apply Int.ofNat.inj
    change _ = ((6*Fintype.card (Orbits L s) : Nat) : Int)
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using t
  simp only [card] at decomp
  omega

private theorem comparison (t : Nat) (b : Bool) :
    Fintype.card (Orbits (2*(t+2)) .all) ≤
      32*sideSize (fun q : Orbits (2*(t+2)) .balanced => polar q == b) := by
  let L := 2*(t+2)
  have big := balanced_quotient_larger L (by dsimp [L]; omega)
  simp only [Nat.card_eq_fintype_card] at big
  have full := all_count L
  have count := OddGluing.total_le_polar t b
  have rat := EvenVolume.polar_count L b
  have total := quotient_count L .balanced
  rw [Nat.card_eq_fintype_card] at total
  unfold TubeCounts.closed at total
  have exactTotal : (closedCodes 6 L Sector.balanced.accepts).length=6*Fintype.card (Orbits L .balanced) := by
    apply Int.ofNat.inj
    change _ = ((6*Fintype.card (Orbits L .balanced) : Nat) : Int)
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using total
  change (closedCodes 6 L Sector.balanced.accepts).length ≤ 16*(closedCodes 6 L Sector.balanced.accepts).countP _ at count
  rw [exactTotal] at count
  change (closedCodes 6 L Sector.balanced.accepts).countP (fun x => x.getLast?.any (OddGluing.cap b))=_ at rat
  rw [rat] at count
  let side := sideSize (fun q : Orbits L .balanced => polar q == b)
  change 6*Fintype.card (Orbits L .balanced) ≤ 16*(6*side) at count
  change Fintype.card (Orbits L .all) ≤ 32*side
  omega

private theorem ambient_volume (n : Nat) (b : Bool) :
    1636*(n/3)*sideSize (fun q : Orbits (2*n) .balanced => polar q == b) ≤
    2251*volumeNat (graph (2*n) .all) (fun q => polar q == b) := by
  classical
  let L := 2*n
  let G := graph L .all
  let f (q : Orbits L .all) := if polar q == b then G.degree q else 0
  apply (EvenVolume.odd_quotient_average n b).trans
  apply Nat.mul_le_mul_left
  calc
    EvenVolume.interiorVolume L b ≤ ∑ q : Orbits L .balanced, f (inclusion L q) := by
      unfold EvenVolume.interiorVolume
      apply Finset.sum_le_sum
      intro q _
      simp only [f,same_polar]
      split
      · let inc (z : {z // EvenVolume.Interior q z}) : G.neighborSet (inclusion L q) :=
          ⟨inclusion L z.val,preserves_adj (EvenGap.interior_adjacent z.property)⟩
        exact (Nat.card_le_card_of_injective inc (fun _ _ eq => Subtype.ext ((inclusion L).injective
          (congrArg (fun z : G.neighborSet (inclusion L q) => z.val) eq)))).trans_eq
          (Nat.card_eq_fintype_card.trans (G.card_neighborSet_eq_degree _))
      · rfl
    _ = ∑ q ∈ Finset.univ.map (inclusion L), f q := (Finset.sum_map _ _ _).symm
    _ ≤ ∑ q : Orbits L .all, f q := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Nat.zero_le _)
    _ = _ := rfl

theorem order (t : Nat) : 2≤Fintype.card (Orbits (2*(t+3)) .all) := by
  let L := 2*(t+3)
  have card := all_count L
  have mono := (nonbalanced_quotient_sizes L).1
  rw [Nat.card_eq_fintype_card,pow_succ] at mono
  have pos := Nat.two_pow_pos L
  change 2≤Fintype.card (Orbits L .all)
  omega

theorem block_bound (t : Nat) : gap (graph (2*(t+3)) .all) (order t) ≤
    256/((1636/2251)*(((t+3)/3:Nat):ℝ)) := by
  let n := t+3
  let L := 2*n
  let G := graph L .all
  let m := Fintype.card (Orbits L .all)
  let d := (1636/2251:ℝ)*((n/3:Nat):ℝ)/32
  have mh : 0<(m:ℝ) := by exact_mod_cast (show 0<m from lt_of_lt_of_le (by decide : 0<2) (order t))
  have nb : 0<n/3 := by dsimp [n]; omega
  have hd : 0<d := by dsimp [d]; positivity
  have lower (b : Bool) : d*m ≤ volume G (fun q => polar q == b) := by
    have weight := ambient_volume n b
    have sizes := comparison (t+1) b
    change m ≤ 32*sideSize (fun q : Orbits L .balanced => polar q == b) at sizes
    have h := Nat.mul_le_mul_left (1636*(n/3)) sizes
    have bound : (1636*(n/3))*m ≤ 32*(2251*volumeNat G (fun q => polar q == b)) := by
      calc _ ≤ _ := h
           _ = 32*((1636*(n/3))*sideSize (fun q : Orbits L .balanced => polar q == b)) := by ring
           _ ≤ _ := Nat.mul_le_mul_left 32 weight
    have br : (1636:ℝ)*((n/3:Nat):ℝ)*m ≤ 32*(2251*volumeNat G (fun q => polar q == b)) := by exact_mod_cast bound
    rw [volume_eq_nat]; dsimp [d]; linarith
  let s := polar (L:=L) (s:=Sector.all)
  have small : min (sideSize s) (sideSize (fun q => !(s q))) ≤ m := by
    apply (min_le_left ..).trans
    unfold sideSize
    calc _ ≤ ∑ _ : Orbits L .all, 1 := Finset.sum_le_sum (fun q _ => by split <;> decide)
         _ = m := by simp [m]
  have cross := (boundary_le_min_size G s 4 (polar_four L .all)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr small) (by norm_num : (0:ℝ)≤4))
  have out := gap_le_of_volumes G (order t) s m d mh hd cross
    (by simpa [s] using lower true) (by simpa [s] using lower false)
  convert out using 1 <;> dsimp [d,n] <;> ring

/-- Here k=2t+7. This proof treats the full single-cycle adjacency at
every odd length in the tail. -/
theorem spectral_gap_bigO :
    (fun t : Nat => gap (graph (2*(t+3)) .all) (order t)) =O[atTop]
      (fun t : Nat => 1/((2*(t+3)+1:Nat):ℝ)) := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨3072/(1636/2251),Filter.Eventually.of_forall (fun t => ?_)⟩
  rw [Real.norm_of_nonneg (gap_nonneg _ _),Real.norm_of_nonneg (by positivity),mul_one_div]
  apply (block_bound t).trans
  have pos : 0<(t+3)/3 := by omega
  have size : (2*(t+3)+1 : ℝ)≤12*((((t+3)/3:Nat)):ℝ) := by exact_mod_cast (show 2*(t+3)+1≤12*((t+3)/3) by omega)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  push_cast
  nlinarith only [size]
end ParityTunneling.OddGap
