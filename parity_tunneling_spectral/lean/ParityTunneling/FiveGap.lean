import ParityTunneling.FiveCrossing
import Mathlib.Analysis.Asymptotics.Defs

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Polar conductance and the second normalized-Laplacian eigenvalue of each
five-fold parity sector. The choice of sector may vary with length. -/
namespace ParityTunneling.FiveGap
open Tait.Nanotube Tait.Nanotube.Connectivity FiveFoldQuotient FiveVolume Spectral
open Filter Asymptotics

abbrev Part (L : Nat) (h : 2≤L+1) (r : Residue) := SectorAt (L+1) h r
noncomputable instance (L : Nat) (h : 2≤L+1) (r : Residue) : Fintype (Part L h r) := by
  classical
  exact inferInstanceAs (Fintype {q : QuotientColoring L // quotientResidue (L+1) h q=r})
def graph (L : Nat) (h : 2≤L+1) (r : Residue) : SimpleGraph (Part L h r) :=
  (FiveMoves.graph L).induce {q | quotientResidue (L+1) h q=r}
noncomputable instance {L h r} : DecidableEq (Part L h r) := Classical.decEq _
noncomputable instance {L h r} : DecidableRel (graph L h r).Adj := Classical.decRel _
noncomputable def side {L h r} (q : Part L h r) := polar q.val

private theorem sector_sum {L h r} (b : Bool) (F : QuotientColoring L → Nat) :
    (∑ q : QuotientColoring L, if selected h r b q then F q else 0) =
    ∑ q : Part L h r, if side q == b then F q.val else 0 := by
  classical
  let p := fun q : QuotientColoring L => quotientResidue (L+1) h q=r
  let f := fun q : QuotientColoring L => if polar q == b then F q else 0
  change _ = ∑ q : {q // p q}, f q.val
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp) f,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  by_cases ok : p q <;> simp_all [selected,p,f]

theorem degree_volume (L : Nat) (h : 2≤L+1) (r : Residue) (b : Bool) :
    546*(L/10)*sideSize (fun q : Part L h r => side q == b) ≤
    1135*volumeNat (graph L h r) (fun q => side q == b) := by
  classical
  obtain ⟨n,extra,size⟩ : ∃ n extra, L=GradedGluing.belts extra n := by
    refine ⟨L/2,L%2==1,?_⟩
    dsimp [GradedGluing.belts]; split <;> rename_i e <;> simp_all <;> omega
  have counted (T : Nat) (eq : T=GradedGluing.belts extra n) (hh : 2≤T+1) :
      546*(n/5)*(∑ q : Part T hh r, if side q == b then 1 else 0) ≤
        1135*(∑ q : Part T hh r, if side q == b then Nat.card {z // Interior q.val z} else 0) := by
    subst T
    have weights := quotient_average extra n r b hh
    simp only [sector_sum] at weights
    convert weights using 1 <;> congr 3 <;> first | rfl | apply Subsingleton.elim
  have avg := counted L size h
  have div : L/10=n/5 := by rw [size]; cases extra <;> dsimp [GradedGluing.belts] <;> omega
  rw [← div] at avg
  change 546*(L/10)*(∑ q : Part L h r, if side q == b then 1 else 0) ≤ _
  apply avg.trans
  apply Nat.mul_le_mul_left
  unfold volumeNat
  apply Finset.sum_le_sum
  intro q _
  split
  · let inc (t : {z // Interior q.val z}) : (graph L h r).neighborSet q :=
      ⟨⟨t.val,(FiveMoves.interior_residue t.property h).symm.trans q.property⟩,FiveMoves.interior_adjacent t.property⟩
    exact (Nat.card_le_card_of_injective inc (fun _ _ eq => Subtype.ext
      (congrArg (fun t : (graph L h r).neighborSet q => t.val.val) eq))).trans_eq
      (Nat.card_eq_fintype_card.trans ((graph L h r).card_neighborSet_eq_degree q))
  · rfl

theorem cap_bound {L h r} (q : Part L h r) : across (graph L h r) side q≤4 := by
  classical
  obtain ⟨zs,len,covers⟩ := FiveCrossing.four_targets q.val
  let outside := Finset.univ.filter (fun z => (graph L h r).Adj q z ∧ side q≠side z)
  have cover : outside.image Subtype.val ⊆ zs.toFinset := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    have a := (Finset.mem_filter.mp hu).2
    exact List.mem_toFinset.mpr (covers u.val a.1 (fun eq => a.2 (by
      simp only [side,FiveCrossing.port_polar,eq])))
  have card : across (graph L h r) side q = outside.card := by
    unfold across outside; simp only [Finset.sum_boole,Nat.cast_id]
  rw [card,← Finset.card_image_of_injective outside Subtype.val_injective,← len]
  exact (Finset.card_le_card cover).trans (List.toFinset_card_le zs)

private theorem point (L : Nat) (hL : 4≤L) (high b : Bool) :
    ∃ q : Part L (by omega) (CapEvents.fiveResidue L high), side q=b := by
  obtain ⟨xs,mem,cap,phase⟩ := CapEvents.five_sides L hL b high
  let x : BlockSwitches.Source 5 L := ⟨xs,mem⟩
  let q : Part L (by omega) (CapEvents.fiveResidue L high) := ⟨BlockSwitches.fiveProject x,phase⟩
  refine ⟨q,?_⟩
  change polar (BlockSwitches.fiveProject x)=b
  rw [FiveVolume.projected]
  change xs.getLast?.any CapEvents.fiveEvent=b
  cases hb : xs.getLast? with
  | none => simp [hb] at cap
  | some t => exact eq_of_beq (by simpa only [hb,Option.any_some] using cap)

theorem order (L : Nat) (hL : 4≤L) (high : Bool) :
    2≤Fintype.card (Part L (by omega) (CapEvents.fiveResidue L high)) := by
  obtain ⟨a,ha⟩ := point L hL high true
  obtain ⟨b,hb⟩ := point L hL high false
  exact Fintype.one_lt_card_iff.mpr ⟨a,b,fun eq => (by decide : true≠false) (ha.symm.trans ((congrArg side eq).trans hb))⟩

theorem cut_estimates (L : Nat) (hL : 10≤L) (high : Bool) :
    let G := graph L (by omega) (CapEvents.fiveResidue L high)
    conductance G side ≤ 4/((546/1135)*((L/10 : Nat):ℝ)) ∧
    gap G (order L (by omega) high) ≤ 8/((546/1135)*((L/10 : Nat):ℝ)) := by
  let r := CapEvents.fiveResidue L high
  let G := graph L (by omega) r
  let s := side (L:=L) (h:=by omega) (r:=r)
  let m := min (sideSize s) (sideSize (fun q => !(s q)))
  let d := (546/1135:ℝ)*((L/10:Nat):ℝ)
  have dh : 0<d := by
    have pos : 0<(L/10:Nat) := by omega
    dsimp [d]; positivity
  have pop (b : Bool) : 0<sideSize (fun q => s q == b) := by
    obtain ⟨q,hq⟩ := point L (by omega) high b
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨q,Finset.mem_univ _,by simp [s,hq]⟩
  have mh : 0<(m:ℝ) := by exact_mod_cast lt_min (by simpa using pop true) (by simpa using pop false)
  have lower (b : Bool) : d*m ≤ volume G (fun q => s q == b) := by
    have le : m≤sideSize (fun q => s q == b) := by cases b <;> simp [m]
    have v := (Nat.mul_le_mul_left (546*(L/10)) le).trans (degree_volume L (by omega) r b)
    have realV : (546:ℝ)*((L/10:Nat):ℝ)*m ≤ 1135*volumeNat G (fun q => s q == b) := by exact_mod_cast v
    rw [volume_eq_nat]
    dsimp [d]; linarith
  have l : d*m ≤ volume G s := by simpa using lower true
  have rr : d*m ≤ volume G (fun q => !(s q)) := by simpa using lower false
  have cut := conductance_le_of_volumes G s mh dh (by norm_num : (0:ℝ)≤4)
    (boundary_le_min_size G s 4 cap_bound) l rr
  have gapB := gap_le_cut_volumes G (order L (by omega) high) s
    ((mul_pos dh mh).trans_le l) ((mul_pos dh mh).trans_le rr)
  refine ⟨cut,?_⟩
  change gap G _ ≤ 8/d
  change boundary G s / _ ≤ 4/d at cut
  linarith only [cut,show gap G (order L (by omega) high) ≤ 2*(boundary G s / min (volume G s) (volume G (fun q => !(s q)))) by
    simpa only [mul_div_assoc] using gapB,show (8:ℝ)/d=2*(4/d) by ring]

/-- The two parity residues may be chosen independently at each length,
including the residue with larger cardinality. Here k=t+11. -/
theorem spectral_gap_bigO (high : Nat → Bool) :
    (fun t : Nat => gap (graph (t+10) (by omega) (CapEvents.fiveResidue (t+10) (high t)))
      (order (t+10) (by omega) (high t))) =O[atTop] (fun t : Nat => 1/((t+11 : Nat):ℝ)) := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨160/(546/1135),Filter.Eventually.of_forall (fun t => ?_)⟩
  rw [Real.norm_of_nonneg (gap_nonneg _ _),Real.norm_of_nonneg (by positivity),mul_one_div]
  apply (cut_estimates (t+10) (by omega) (high t)).2.trans
  have n : 0<(t+10)/10 := by omega
  have size : (t+11:ℝ)≤20*((((t+10)/10 : Nat)):ℝ) := by exact_mod_cast (show t+11≤20*((t+10)/10) by omega)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  push_cast
  nlinarith only [size]
end ParityTunneling.FiveGap
