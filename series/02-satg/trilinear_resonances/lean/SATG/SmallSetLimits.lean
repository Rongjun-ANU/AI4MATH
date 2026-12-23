import SATG.SmallSets

open scoped BigOperators
open Filter Topology

namespace SATG
namespace Data

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Algebraic factorisation of the two-full-root majorant. -/
lemma third_root_factor {Cs Cf X S F : ℝ} (hCs : 0 ≤ Cs) (hCf : 0 ≤ Cf)
    (hX : 0 ≤ X) (hS : 0 ≤ S) (hF : 0 ≤ F) :
    (Cs * X * S) ^ (1 / 3 : ℝ) * (Cf * X * F) ^ (1 / 3 : ℝ) *
        (Cf * X * F) ^ (1 / 3 : ℝ) =
      Cs ^ (1 / 3 : ℝ) * Cf ^ (2 / 3 : ℝ) *
        (X * S ^ (1 / 3 : ℝ)) * F ^ (2 / 3 : ℝ) := by
  simp only [Real.mul_rpow (mul_nonneg hCs hX) hS, Real.mul_rpow hCs hX,
    Real.mul_rpow (mul_nonneg hCf hX) hF, Real.mul_rpow hCf hX]
  have hXroot : X ^ (1 / 3 : ℝ) * X ^ (1 / 3 : ℝ) * X ^ (1 / 3 : ℝ) = X := by
    rw [← Real.rpow_add_of_nonneg hX (by norm_num) (by norm_num),
      ← Real.rpow_add_of_nonneg hX (by norm_num) (by norm_num)]
    norm_num [Real.rpow_one]
  have hCfroot : Cf ^ (1 / 3 : ℝ) * Cf ^ (1 / 3 : ℝ) = Cf ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add_of_nonneg hCf (by norm_num) (by norm_num)]
    norm_num
  have hFroot : F ^ (1 / 3 : ℝ) * F ^ (1 / 3 : ℝ) = F ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add_of_nonneg hF (by norm_num) (by norm_num)]
    norm_num
  calc
    _ = Cs ^ (1 / 3 : ℝ) * (X ^ (1 / 3 : ℝ) * X ^ (1 / 3 : ℝ) * X ^ (1 / 3 : ℝ)) *
        S ^ (1 / 3 : ℝ) * (Cf ^ (1 / 3 : ℝ) * Cf ^ (1 / 3 : ℝ)) *
          (F ^ (1 / 3 : ℝ) * F ^ (1 / 3 : ℝ)) := by ac_rfl
    _ = _ := by rw [hXroot, hCfroot, hFroot]; ac_rfl

/- Nonnegativity of `E` is supplied by `SATG.L2CGL`. -/

/-- Discarded triple products vanish along any admissible sequence with a
fixed negative-power bound for `E`. -/
theorem tendsto_discarded_of_error_bound (H : UniformTruncatedThirdMomentStatement)
    (d : ℕ → Data) (hd : ∀ j, FrozenRange (d j))
    (u v w : ∀ j, Weight (d j).L)
    {c CE : ℝ} (hc : 0 < c) (hCE : 0 ≤ CE)
    (hE : ∀ j, (d j).E ≤ CE * ((d j).L : ℝ) ^ (-c))
    (hL : Tendsto (fun j => (d j).L) atTop atTop) :
    Tendsto (fun j => tripleProductSum (d j) (u j) (v j) (w j)
      (discardedCharacters (d j) (simultaneousLarge (d j) (u j) (v j) (w j))))
      atTop (nhds 0) := by
  let κ := min eta c
  let ε := κ / 6
  have hκ : 0 < κ := by dsimp [κ, eta]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨Cs, Cf, hCs, hCf, Hbound⟩ :=
    discarded_tripleProductSum_le_of_thirdMoment H ε hε
  have hLreal : Tendsto (fun j => ((d j).L : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hL
  have hE0 : Tendsto (fun j => (d j).E) atTop (nhds 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun j => stability_E_nonneg (d j))
      (Filter.Eventually.of_forall hE)
    simpa using (tendsto_rpow_neg_atTop hc).comp hLreal |>.const_mul CE
  have hFroot : Tendsto (fun j => (1 + (d j).E) ^ (2 / 3 : ℝ)) atTop (nhds 1) := by
    convert (tendsto_const_nhds.add hE0).rpow_const
      (.inr (show 0 ≤ (2 / 3 : ℝ) by norm_num)) using 1 <;> norm_num
  have hsmall (j : ℕ) : (d j).L ^ (-eta) + (d j).E ≤
      (1 + CE) * ((d j).L : ℝ) ^ (-κ) := by
    have hL1 : (1 : ℝ) ≤ (d j).L := by exact_mod_cast (d j).hL
    have heta : ((d j).L : ℝ) ^ (-eta) ≤ ((d j).L : ℝ) ^ (-κ) := by
      apply Real.rpow_le_rpow_of_exponent_le hL1
      exact neg_le_neg (min_le_left eta c)
    have hcκ : ((d j).L : ℝ) ^ (-c) ≤ ((d j).L : ℝ) ^ (-κ) := by
      apply Real.rpow_le_rpow_of_exponent_le hL1
      exact neg_le_neg (min_le_right eta c)
    calc
      _ ≤ ((d j).L : ℝ) ^ (-κ) + CE * ((d j).L : ℝ) ^ (-κ) :=
        add_le_add heta ((hE j).trans (mul_le_mul_of_nonneg_left hcκ hCE))
      _ = (1 + CE) * ((d j).L : ℝ) ^ (-κ) := by ring
  have hbracket : Tendsto (fun j => ((d j).L : ℝ) ^ ε *
      (((d j).L : ℝ) ^ (-eta) + (d j).E) ^ (1 / 3 : ℝ)) atTop (nhds 0) := by
    have hmajor : Tendsto (fun j => (1 + CE) ^ (1 / 3 : ℝ) *
        ((d j).L : ℝ) ^ (-(κ / 6))) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop (by positivity : 0 < κ / 6)).comp hLreal |>.const_mul _
    apply squeeze_zero' (Filter.Eventually.of_forall fun j =>
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (stability_E_nonneg (d j))) _))
      (Filter.Eventually.of_forall fun j => ?_) hmajor
    have hLpos : (0 : ℝ) < (d j).L := by exact_mod_cast (d j).hL
    have hsmall0 : 0 ≤ ((d j).L : ℝ) ^ (-eta) + (d j).E :=
      add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (stability_E_nonneg (d j))
    have hroot := Real.rpow_le_rpow hsmall0 (hsmall j) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    calc
      ((d j).L : ℝ) ^ ε * (((d j).L : ℝ) ^ (-eta) + (d j).E) ^ (1 / 3 : ℝ) ≤
          ((d j).L : ℝ) ^ ε * ((1 + CE) * ((d j).L : ℝ) ^ (-κ)) ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hLpos.le _)
      _ = (1 + CE) ^ (1 / 3 : ℝ) * ((d j).L : ℝ) ^ (-(κ / 6)) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hLpos.le _)]
        have heq : ((d j).L : ℝ) ^ ε * (((d j).L : ℝ) ^ (-κ)) ^ (1 / 3 : ℝ) =
            ((d j).L : ℝ) ^ (-(κ / 6)) := by
          rw [← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
          congr 1
          dsimp [ε]
          ring
        calc
          _ = (1 + CE) ^ (1 / 3 : ℝ) *
              (((d j).L : ℝ) ^ ε * (((d j).L : ℝ) ^ (-κ)) ^ (1 / 3 : ℝ)) := by ring
          _ = _ := by rw [heq]
  have hfactor (j : ℕ) :
      (Cs * ((d j).L : ℝ) ^ ε * (((d j).L : ℝ) ^ (-eta) + (d j).E)) ^ (1 / 3 : ℝ) *
          (Cf * ((d j).L : ℝ) ^ ε * (1 + (d j).E)) ^ (1 / 3 : ℝ) *
            (Cf * ((d j).L : ℝ) ^ ε * (1 + (d j).E)) ^ (1 / 3 : ℝ) =
        Cs ^ (1 / 3 : ℝ) * Cf ^ (2 / 3 : ℝ) *
          (((d j).L : ℝ) ^ ε * (((d j).L : ℝ) ^ (-eta) + (d j).E) ^ (1 / 3 : ℝ)) *
            (1 + (d j).E) ^ (2 / 3 : ℝ) := by
    apply third_root_factor hCs hCf (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (stability_E_nonneg (d j)))
      (add_nonneg (by norm_num) (stability_E_nonneg (d j)))
  have hmajor : Tendsto (fun j => 3 * (Cs ^ (1 / 3 : ℝ) * Cf ^ (2 / 3 : ℝ)) *
      (((d j).L : ℝ) ^ ε * (((d j).L : ℝ) ^ (-eta) + (d j).E) ^ (1 / 3 : ℝ)) *
        (1 + (d j).E) ^ (2 / 3 : ℝ)) atTop (nhds 0) := by
    have hprod := (hbracket.const_mul (3 * (Cs ^ (1 / 3 : ℝ) * Cf ^ (2 / 3 : ℝ)))).mul hFroot
    simpa using hprod
  apply squeeze_zero' (Filter.Eventually.of_forall fun j =>
    Finset.sum_nonneg fun χ hχ => norm_nonneg _)
    (Filter.Eventually.of_forall fun j => ?_) hmajor
  have hb := Hbound (d j) (hd j) (u j) (v j) (w j)
  rw [hfactor j] at hb
  simpa only [tripleProductSum, mul_assoc] using hb

end
end Data
end SATG
