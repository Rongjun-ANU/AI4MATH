import ParityTunneling.FiveGap
import ParityTunneling.Equipartition
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The ball estimate and the logarithmic lower bound for the diameter of
the more populous five-fold parity sector. -/
namespace ParityTunneling.Diameter
open FiveFoldQuotient Tait.Nanotube

section Ball
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
private def ball : Nat → V → Finset V
  | 0,v => {v}
  | n+1,v => (insert v (G.neighborFinset v)).biUnion (ball n)

private theorem self_mem (n : Nat) (v : V) : v∈ball G n v := by
  induction n with
  | zero => simp [ball]
  | succ n ih => exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_insert_self ..,ih⟩
private theorem contains (n : Nat) {v u : V} (p : G.Walk v u) (h : p.length≤n) : u∈ball G n v := by
  induction n generalizing v u with
  | zero =>
    cases p with | nil => exact self_mem G 0 _ | cons _ _ => simp at h
  | succ n ih =>
    cases p with
    | nil => exact self_mem G _ _
    | cons edge rest =>
      exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr edge),
        ih rest (by simpa using h)⟩

theorem card_le_pow (d D : Nat) (degree : ∀ v, G.degree v≤d) (v : V)
    (covers : ∀ u, ∃ p : G.Walk v u, p.length≤D) : Fintype.card V ≤ (d+1)^D := by
  have upper (n : Nat) (z : V) : (ball G n z).card≤(d+1)^n := by
    induction n generalizing z with
    | zero => simp [ball]
    | succ n ih =>
      have num : (insert z (G.neighborFinset z)).card≤d+1 :=
        (Finset.card_insert_le _ _).trans (by simpa using Nat.add_le_add_right (degree z) 1)
      change ((insert z (G.neighborFinset z)).biUnion (ball G n)).card≤_
      exact (Finset.card_biUnion_le_card_mul _ _ _ (fun i _ => ih i)).trans
        ((Nat.mul_le_mul_right _ num).trans_eq (by ring))
  have full : ball G D v=Finset.univ := Finset.eq_univ_of_forall (fun u => by
    obtain ⟨p,h⟩ := covers u; exact contains G D p h)
  simpa only [full,Finset.card_univ] using upper D v
end Ball

theorem sector_degree {L h r} (q : FiveGap.Part L h r) : (FiveGap.graph L h r).degree q≤360*(L+2) := by
  classical
  let G := FiveGap.graph L h r
  obtain ⟨zs,len,covers⟩ := FiveMoves.all_targets q.val
  let insertNeighbor (t : G.neighborSet q) : {z // z∈zs.toFinset} :=
    ⟨t.val.val,List.mem_toFinset.mpr (covers t.val.val t.property)⟩
  have le := Fintype.card_le_of_injective insertNeighbor (fun _ _ eq => Subtype.ext
    (Subtype.ext (congrArg (fun t : {z // z∈zs.toFinset} => t.val) eq)))
  rw [G.card_neighborSet_eq_degree,Fintype.card_coe] at le
  exact le.trans ((List.toFinset_card_le _).trans_eq len)

noncomputable def larger (L : Nat) (h : 2≤L+1) := decide (Nat.card (SectorAt (L+1) h (lowResidue (L+1))) <
  Nat.card (SectorAt (L+1) h (highResidue (L+1))))
private theorem maximum_card (L : Nat) (h : 2≤L+1) :
    Nat.card (FiveGap.Part L h (CapEvents.fiveResidue L (larger L h))) =
    max (Nat.card (SectorAt (L+1) h (lowResidue (L+1)))) (Nat.card (SectorAt (L+1) h (highResidue (L+1)))) := by
  by_cases lt : Nat.card (SectorAt (L+1) h (lowResidue (L+1))) < Nat.card (SectorAt (L+1) h (highResidue (L+1)))
  · rw [max_eq_right lt.le]; simp only [larger,decide_eq_true lt]; rfl
  · rw [max_eq_left (le_of_not_gt lt)]; simp only [larger,decide_eq_false lt]; rfl

/-- Every finite radius covering this entire parity class obeys the lower
bound. In particular this applies to the ordinary graph diameter whenever
the single-cycle sector graph is connected. -/
theorem lower (L : Nat) (hL : 10≤L) (D : Nat)
    (covers : let G := FiveGap.graph L (by omega) (CapEvents.fiveResidue L (larger L (by omega)))
      ∃ v, ∀ u, ∃ p : G.Walk v u, p.length≤D) :
    (Real.log 2/16)*((L+1:ℝ)/Real.log (L+1)) ≤ D := by
  let k := L+1
  let h : 2≤L+1 := by omega
  let r := CapEvents.fiveResidue L (larger L h)
  let P := FiveGap.Part L h r
  let G := FiveGap.graph L h r
  obtain ⟨v,all⟩ := covers
  have card := card_le_pow G (360*(L+2)) D sector_degree v all
  have large := largest_population_lower k (by dsimp [k]; omega)
  rw [← maximum_card L h,Nat.card_eq_fintype_card] at large
  have rate : (2:ℝ)≤unsignedRate := by change 2≤14+6*Real.sqrt 5; linarith [Real.sqrt_nonneg 5]
  have exp : (2:ℝ)^((k-2)/2) ≤ (Fintype.card P:ℝ) := by
    apply (pow_le_pow_left₀ (by norm_num) rate _).trans
    exact (le_mul_of_one_le_left (pow_nonneg ((by norm_num : (0:ℝ)≤2).trans rate) _) (by norm_num : (1:ℝ)≤5/2)).trans large
  have cub : 11^3≤k^3 := Nat.pow_le_pow_left (by dsimp [k]; omega) 3
  have base : 360*(L+2)+1≤k^4 := by
    calc _ ≤ 721*k := by dsimp [k]; omega
         _ ≤ k^3*k := Nat.mul_le_mul_right _ (by omega)
         _ = k^4 := by ring
  have up : Fintype.card P≤(k^4)^D := card.trans (Nat.pow_le_pow_left base _)
  have total : (2:ℝ)^((k-2)/2) ≤ ((k:ℝ)^4)^D := exp.trans (by exact_mod_cast up)
  have logs := Real.log_le_log (by positivity) total
  simp only [Real.log_pow,Nat.cast_ofNat] at logs
  have size : (k:ℝ)≤4*((((k-2)/2:Nat)):ℝ) := by exact_mod_cast (show k≤4*((k-2)/2) by dsimp [k]; omega)
  have positive : 0<Real.log (k:ℝ) := Real.log_pos (by exact_mod_cast (show 1<k by dsimp [k]; omega))
  have small := mul_le_mul_of_nonneg_right size (Real.log_nonneg (by norm_num) : 0≤Real.log 2)
  change (Real.log 2/16)*((L+1:ℝ)/Real.log (L+1)) ≤ D
  have cast : (L:ℝ)+1=(k:ℝ) := by simp [k]
  rw [cast,mul_div_assoc',div_le_iff₀ positive]
  nlinarith only [small,logs]

theorem connected_diameter (L : Nat) (hL : 10≤L)
    (conn : (FiveGap.graph L (by omega) (CapEvents.fiveResidue L (larger L (by omega)))).Connected) :
    (Real.log 2/16)*((L+1:ℝ)/Real.log (L+1)) ≤
      (FiveGap.graph L (by omega) (CapEvents.fiveResidue L (larger L (by omega)))).diam := by
  let G := FiveGap.graph L (by omega) (CapEvents.fiveResidue L (larger L (by omega)))
  haveI := conn.nonempty
  apply lower L hL G.diam
  let v := Classical.choice conn.nonempty
  refine ⟨v,fun u => ?_⟩
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist v u
  exact ⟨p,hp.le.trans (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp conn))⟩
end ParityTunneling.Diameter
