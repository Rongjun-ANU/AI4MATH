import SATG.L1Character

open scoped BigOperators ComplexConjugate
open Complex

namespace SATG
namespace Data

noncomputable section

set_option autoImplicit false

variable (d : Data)

lemma N_pos : 0 < d.N := by
  have hL := d.hL
  have h2L := d.h2L
  dsimp [N]
  omega

lemma N_ne_zero : (d.N : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.ne_of_gt d.N_pos)

lemma N_real_ne_zero : (d.N : ℝ) ≠ 0 := by
  exact_mod_cast (Nat.ne_of_gt d.N_pos)

lemma L_ne_zero : (d.L : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.ne_of_gt d.hL)

lemma L_real_ne_zero : (d.L : ℝ) ≠ 0 := by
  exact_mod_cast (Nat.ne_of_gt d.hL)

lemma p_ne_zero : (d.p : ℂ) ≠ 0 := by
  exact_mod_cast d.hp.ne_zero

lemma p_real_ne_zero : (d.p : ℝ) ≠ 0 := by
  exact_mod_cast d.hp.ne_zero

lemma N_totient : d.N = d.p.totient := by
  simp [N, Nat.totient_prime d.hp]

lemma card_units : Fintype.card (ZMod d.p)ˣ = d.N := by
  rw [ZMod.card_units_eq_totient, ← d.N_totient]

lemma card_dirichletCharacters : Fintype.card (DirichletCharacter ℂ d.p) = d.N := by
  rw [← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, ← d.N_totient]

lemma nonprincipal_nonempty : Nonempty {χ : DirichletCharacter ℂ d.p // χ ≠ 1} := by
  have hN : 1 < d.N := by
    have hL := d.hL
    have h2L := d.h2L
    dsimp [N]
    omega
  obtain ⟨χ, hχ⟩ := Fintype.exists_ne_of_one_lt_card
    (by simpa only [d.card_dirichletCharacters] using hN) (1 : DirichletCharacter ℂ d.p)
  exact ⟨⟨χ, hχ⟩⟩

lemma intervalResidue_ne_zero (i : Fin d.L) : d.intervalResidue i ≠ 0 := by
  intro hi
  change (d.intervalIndex i : ZMod d.p) = 0 at hi
  have hdvd : d.p ∣ d.intervalIndex i := (ZMod.natCast_eq_zero_iff _ _).mp hi
  have hpos : 0 < d.intervalIndex i := by
    have := (intervalIndex_bounds d i).1
    omega
  have hle := Nat.le_of_dvd hpos hdvd
  have hu := (intervalIndex_bounds d i).2
  have h2L := d.h2L
  omega

lemma intervalResidue_isUnit (i : Fin d.L) : IsUnit (d.intervalResidue i) :=
  isUnit_iff_ne_zero.mpr (d.intervalResidue_ne_zero i)

def intervalUnit (i : Fin d.L) : (ZMod d.p)ˣ :=
  (d.intervalResidue_isUnit i).unit

@[simp] lemma coe_intervalUnit (i : Fin d.L) :
    (d.intervalUnit i : ZMod d.p) = d.intervalResidue i :=
  (d.intervalResidue_isUnit i).unit_spec

lemma sum_expP_mul (t : ZMod d.p) :
    (∑ y : ZMod d.p, d.expP (t * y)) = if t = 0 then (d.p : ℂ) else 0 := by
  split_ifs with ht
  · simp [ht, Data.expP]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d.p ht)

lemma sum_expP_units : (∑ r : (ZMod d.p)ˣ, d.expP (r : ZMod d.p)) = -1 := by
  have hzero : (∑ x : ZMod d.p, d.expP x) = 0 := by
    have h := d.sum_expP_mul 1
    simpa using h
  have hunits : (∑ r : (ZMod d.p)ˣ, d.expP (r : ZMod d.p)) =
      ∑ r : {r : ZMod d.p // r ≠ 0}, d.expP r.1 := by
    exact Fintype.sum_equiv unitsEquivNeZero _ _ (fun _ => rfl)
  rw [hunits]
  have hsplit := Fintype.sum_eq_add_sum_subtype_ne (fun x : ZMod d.p => d.expP x) 0
  rw [hzero] at hsplit
  simp only [Data.expP, AddChar.map_zero_eq_one] at hsplit ⊢
  linear_combination -hsplit

lemma weight_norm_le_one {L : ℕ} (a : Weight L) (i : Fin L) : ‖(a i : ℂ)‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp (a i).property

lemma trilinear_eq_sum_bilinear_first (f a b : Weight d.L) :
    d.trilinearSum f a b =
      ∑ i, (f i : ℂ) * d.bilinear a b (d.h * d.intervalResidue i) := by
  simp only [trilinearSum, bilinear, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  have he : d.h * d.intervalResidue i * d.intervalResidue j * d.intervalResidue k =
      (d.h * d.intervalResidue i) * d.intervalResidue j * d.intervalResidue k := by ring
  rw [he]
  ring

lemma norm_sum_weight_bilinear_sq_le (f a b : Weight d.L) :
    ‖∑ i, (f i : ℂ) * d.bilinear a b (d.h * d.intervalResidue i)‖ ^ 2 ≤
      (d.L : ℝ) * d.energyAt a b := by
  let B : Fin d.L → ℂ := fun i => d.bilinear a b (d.h * d.intervalResidue i)
  have hnorm : ‖∑ i, (f i : ℂ) * B i‖ ≤ ∑ i, ‖(f i : ℂ)‖ * ‖B i‖ := by
    simpa only [norm_mul] using norm_sum_le Finset.univ (fun i => (f i : ℂ) * B i)
  calc
    ‖∑ i, (f i : ℂ) * B i‖ ^ 2 ≤ (∑ i, ‖(f i : ℂ)‖ * ‖B i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (∑ i, ‖(f i : ℂ)‖ ^ 2) * ∑ i, ‖B i‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (d.L : ℝ) * ∑ i, ‖B i‖ ^ 2 := by
      have hf : (∑ i, ‖(f i : ℂ)‖ ^ 2) ≤ (d.L : ℝ) := by
        calc
          (∑ i, ‖(f i : ℂ)‖ ^ 2) ≤ ∑ _i : Fin d.L, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            simpa using pow_le_pow_left₀ (norm_nonneg _) (weight_norm_le_one f i) 2
          _ = (d.L : ℝ) := by simp
      exact mul_le_mul_of_nonneg_right hf (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = (d.L : ℝ) * d.energyAt a b := by rfl


lemma sum_char_conj_mul (r : (ZMod d.p)ˣ) (b : ZMod d.p) :
    (∑ χ : DirichletCharacter ℂ d.p,
      (starRingEnd ℂ) (χ (r : ZMod d.p)) * χ b) =
      if (r : ZMod d.p) = b then (d.N : ℂ) else 0 := by
  have he (χ : DirichletCharacter ℂ d.p) :
      (starRingEnd ℂ) (χ (r : ZMod d.p)) = χ (r : ZMod d.p)⁻¹ := by
    exact (MulChar.star_apply' χ _).trans (MulChar.inv_apply' χ _)
  simp_rw [he]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ r.isUnit b]
  simp only [d.N_totient]


lemma sum4_reorder {A B C D R : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [AddCommMonoid R] (F : A → B → C → D → R) :
    (∑ a, ∑ b, ∑ c, ∑ e, F a b c e) =
      ∑ c, ∑ e, ∑ b, ∑ a, F a b c e := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ e, F a b c e) =
        ∑ a, ∑ c, ∑ b, ∑ e, F a b c e := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ e, ∑ b, F a b c e := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ e, ∑ b, F a b c e := Finset.sum_comm
    _ = ∑ c, ∑ e, ∑ a, ∑ b, F a b c e := by
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm
    _ = ∑ c, ∑ e, ∑ b, ∑ a, F a b c e := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro e _
      exact Finset.sum_comm

lemma sum4_reorder_kjr {A B C D R : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [AddCommMonoid R] (F : A → B → C → D → R) :
    (∑ a, ∑ b, ∑ c, ∑ e, F a b c e) =
      ∑ c, ∑ b, ∑ e, ∑ a, F a b c e := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ e, F a b c e) =
        ∑ a, ∑ c, ∑ b, ∑ e, F a b c e := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ e, F a b c e := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, ∑ e, F a b c e := by
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ e, ∑ a, F a b c e := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm

lemma sum3_rotate {A B C R : Type*} [Fintype A] [Fintype B] [Fintype C]
    [AddCommMonoid R] (F : A → B → C → R) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ b, ∑ c, ∑ a, F a b c := by
  calc
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ b, ∑ a, ∑ c, F a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, F a b c := by
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm

lemma additive_parseval_complex {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (v : ι → (ZMod d.p)ˣ) :
    ((∑ y : ZMod d.p, ‖∑ q, c q * d.expP (y * (v q : ZMod d.p))‖ ^ 2 : ℝ) : ℂ) =
      (d.p : ℂ) * ∑ q, ∑ q', if v q = v q' then
        (starRingEnd ℂ) (c q) * c q' else 0 := by
  have hnorm (y : ZMod d.p) :
      ((‖∑ q, c q * d.expP (y * (v q : ZMod d.p))‖ ^ 2 : ℝ) : ℂ) =
        ∑ q, ∑ q', (starRingEnd ℂ) (c q) * c q' *
          d.expP (y * ((v q' : ZMod d.p) - (v q : ZMod d.p))) := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
    simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro q' _
    have hc : (starRingEnd ℂ) (d.expP (y * (v q : ZMod d.p))) =
        d.expP (-(y * (v q : ZMod d.p))) := by
      change (starRingEnd ℂ) (ZMod.stdAddChar (y * (v q : ZMod d.p))) =
        ZMod.stdAddChar (-(y * (v q : ZMod d.p)))
      exact (AddChar.map_neg_eq_conj (K := ℂ) (G := ZMod d.p)
        (ZMod.stdAddChar (N := d.p)) _).symm
    rw [hc]
    rw [show y * ((v q' : ZMod d.p) - (v q : ZMod d.p)) =
      -(y * (v q : ZMod d.p)) + y * (v q' : ZMod d.p) by ring]
    simp only [Data.expP, AddChar.map_add_eq_mul]
    ring
  rw [Complex.ofReal_sum]
  simp_rw [hnorm]
  rw [sum3_rotate]
  have hsum (q q' : ι) :
      (∑ y : ZMod d.p, (starRingEnd ℂ) (c q) * c q' *
        d.expP (y * ((v q' : ZMod d.p) - (v q : ZMod d.p)))) =
        if v q = v q' then (d.p : ℂ) * ((starRingEnd ℂ) (c q) * c q') else 0 := by
    calc
      (∑ y : ZMod d.p, (starRingEnd ℂ) (c q) * c q' *
        d.expP (y * ((v q' : ZMod d.p) - (v q : ZMod d.p)))) =
        (starRingEnd ℂ) (c q) * c q' *
          ∑ y : ZMod d.p, d.expP (y * ((v q' : ZMod d.p) - (v q : ZMod d.p))) := by
        rw [Finset.mul_sum]
      _ = _ := by
        have hs := d.sum_expP_mul ((v q' : ZMod d.p) - (v q : ZMod d.p))
        simp_rw [mul_comm ((v q' : ZMod d.p) - (v q : ZMod d.p))] at hs
        rw [hs]
        by_cases hq : v q = v q'
        · simp [hq]
          ring
        · have hv : (v q' : ZMod d.p) - (v q : ZMod d.p) ≠ 0 := by
            exact sub_ne_zero.mpr (fun h => hq (Units.ext h.symm))
          simp [hq, hv]
  simp_rw [hsum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q' _
  by_cases hq : v q = v q' <;> simp [hq]

lemma multiplicative_parseval_complex {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (v : ι → (ZMod d.p)ˣ) :
    ((∑ χ : DirichletCharacter ℂ d.p, ‖∑ q, c q * χ (v q : ZMod d.p)‖ ^ 2 : ℝ) : ℂ) =
      (d.N : ℂ) * ∑ q, ∑ q', if v q = v q' then
        (starRingEnd ℂ) (c q) * c q' else 0 := by
  have hnorm (χ : DirichletCharacter ℂ d.p) :
      ((‖∑ q, c q * χ (v q : ZMod d.p)‖ ^ 2 : ℝ) : ℂ) =
        ∑ q, ∑ q', (starRingEnd ℂ) (c q) * c q' *
          (starRingEnd ℂ) (χ (v q : ZMod d.p)) * χ (v q' : ZMod d.p) := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
    simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro q' _
    ring
  rw [Complex.ofReal_sum]
  simp_rw [hnorm]
  rw [sum3_rotate]
  have hsum (q q' : ι) :
      (∑ χ : DirichletCharacter ℂ d.p, (starRingEnd ℂ) (c q) * c q' *
        (starRingEnd ℂ) (χ (v q : ZMod d.p)) * χ (v q' : ZMod d.p)) =
        if v q = v q' then (d.N : ℂ) * ((starRingEnd ℂ) (c q) * c q') else 0 := by
    calc
      (∑ χ : DirichletCharacter ℂ d.p, (starRingEnd ℂ) (c q) * c q' *
        (starRingEnd ℂ) (χ (v q : ZMod d.p)) * χ (v q' : ZMod d.p)) =
        (starRingEnd ℂ) (c q) * c q' *
          ∑ χ : DirichletCharacter ℂ d.p,
            (starRingEnd ℂ) (χ (v q : ZMod d.p)) * χ (v q' : ZMod d.p) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _
        ring
      _ = _ := by
        rw [d.sum_char_conj_mul]
        by_cases hq : v q = v q'
        · simp [hq]
          ring
        · have hv : (v q : ZMod d.p) ≠ (v q' : ZMod d.p) := by
            exact fun h => hq (Units.ext h)
          simp [hq, hv]
  simp_rw [hsum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q' _
  by_cases hq : v q = v q' <;> simp [hq]

lemma completed_dual_all (a b : Weight d.L) (n : (ZMod d.p)ˣ) :
    (∑ χ : DirichletCharacter ℂ d.p,
      d.gaussNormalised χ * χ d.h * d.x a χ * d.x b χ * χ (n : ZMod d.p)) =
      (d.N : ℂ) * d.bilinear a b (d.h * (n : ZMod d.p)) /
        ((Real.sqrt d.p : ℂ) * (d.L : ℂ) ^ 2) := by
  let C : ℂ := ((Real.sqrt d.p : ℂ) * (d.L : ℂ) ^ 2)⁻¹
  let F : DirichletCharacter ℂ d.p → (ZMod d.p)ˣ → Fin d.L → Fin d.L → ℂ :=
    fun χ r j k => (a j : ℂ) * (b k : ℂ) * d.expP (r : ZMod d.p) *
      (starRingEnd ℂ) (χ (r : ZMod d.p)) *
        χ (d.h * d.intervalResidue j * d.intervalResidue k * (n : ZMod d.p))
  have hterm (χ : DirichletCharacter ℂ d.p) :
      d.gaussNormalised χ * χ d.h * d.x a χ * d.x b χ * χ (n : ZMod d.p) =
        C * ∑ k, ∑ j, ∑ r, F χ r j k := by
    simp only [F, C, gaussNormalised, x, D, div_eq_mul_inv, Finset.mul_sum,
      Finset.sum_mul, map_mul]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hweighted (r : (ZMod d.p)ˣ) (j k : Fin d.L) :
      (∑ χ : DirichletCharacter ℂ d.p, F χ r j k) =
        (a j : ℂ) * (b k : ℂ) * d.expP (r : ZMod d.p) *
          (if (r : ZMod d.p) =
            d.h * d.intervalResidue j * d.intervalResidue k * (n : ZMod d.p)
          then (d.N : ℂ) else 0) := by
    dsimp [F]
    calc
      (∑ χ : DirichletCharacter ℂ d.p,
          (a j : ℂ) * (b k : ℂ) * d.expP (r : ZMod d.p) *
            (starRingEnd ℂ) (χ (r : ZMod d.p)) *
              χ (d.h * d.intervalResidue j * d.intervalResidue k * (n : ZMod d.p))) =
        (a j : ℂ) * (b k : ℂ) * d.expP (r : ZMod d.p) *
          ∑ χ : DirichletCharacter ℂ d.p,
            (starRingEnd ℂ) (χ (r : ZMod d.p)) *
              χ (d.h * d.intervalResidue j * d.intervalResidue k * (n : ZMod d.p)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _
        ring
      _ = _ := by rw [d.sum_char_conj_mul]
  have hphys (j k : Fin d.L) : IsUnit
      (d.h * d.intervalResidue j * d.intervalResidue k * (n : ZMod d.p)) := by
    exact (((isUnit_iff_ne_zero.mpr d.hh).mul (d.intervalResidue_isUnit j)).mul
      (d.intervalResidue_isUnit k)).mul n.isUnit
  calc
    (∑ χ : DirichletCharacter ℂ d.p,
      d.gaussNormalised χ * χ d.h * d.x a χ * d.x b χ * χ (n : ZMod d.p)) =
        ∑ χ : DirichletCharacter ℂ d.p, C * ∑ k, ∑ j, ∑ r, F χ r j k := by
      apply Finset.sum_congr rfl
      intro χ _
      exact hterm χ
    _ = C * ∑ χ : DirichletCharacter ℂ d.p, ∑ k, ∑ j, ∑ r, F χ r j k :=
      (Finset.mul_sum _ _ _).symm
    _ = C * ∑ j, ∑ k, ∑ r, ∑ χ : DirichletCharacter ℂ d.p, F χ r j k := by
      rw [sum4_reorder_kjr]
    _ = C * ∑ j, ∑ k, ∑ r : (ZMod d.p)ˣ,
        (a j : ℂ) * (b k : ℂ) * d.expP (r : ZMod d.p) *
          (if (r : ZMod d.p) =
            d.h * d.intervalResidue j * d.intervalResidue k * (n : ZMod d.p)
          then (d.N : ℂ) else 0) := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro r _
      exact hweighted r j k
    _ = C * ∑ j, ∑ k, (a j : ℂ) * (b k : ℂ) *
        d.expP (d.h * d.intervalResidue j * d.intervalResidue k * (n : ZMod d.p)) *
          (d.N : ℂ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      let u : (ZMod d.p)ˣ := (hphys j k).unit
      have hu : (u : ZMod d.p) =
          d.h * d.intervalResidue j * d.intervalResidue k * (n : ZMod d.p) :=
        (hphys j k).unit_spec
      have heq (r : (ZMod d.p)ˣ) : ((r : ZMod d.p) =
          d.h * d.intervalResidue j * d.intervalResidue k * (n : ZMod d.p)) ↔ r = u := by
        rw [← hu]
        exact Units.val_inj
      simp_rw [heq]
      calc
        (∑ r : (ZMod d.p)ˣ, (a j : ℂ) * (b k : ℂ) * d.expP (r : ZMod d.p) *
            if r = u then (d.N : ℂ) else 0) =
          ∑ r : (ZMod d.p)ˣ, if r = u then
            (a j : ℂ) * (b k : ℂ) * d.expP (u : ZMod d.p) * (d.N : ℂ) else 0 := by
          apply Finset.sum_congr rfl
          intro r _
          by_cases hr : r = u <;> simp [hr]
        _ = _ := by rw [Fintype.sum_ite_eq' u]; simp only [hu]
    _ = (d.N : ℂ) * d.bilinear a b (d.h * (n : ZMod d.p)) /
        ((Real.sqrt d.p : ℂ) * (d.L : ℂ) ^ 2) := by
      simp only [bilinear, Finset.mul_sum]
      have he (j k : Fin d.L) :
          d.h * d.intervalResidue j * d.intervalResidue k * (n : ZMod d.p) =
            (d.h * (n : ZMod d.p)) * d.intervalResidue j * d.intervalResidue k := by ring
      simp_rw [he]
      dsimp [C]
      field_simp [d.N_ne_zero]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      ring

lemma D_one (a : Weight d.L) : d.D a 1 = ∑ i, (a i : ℂ) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [MulChar.one_apply (d.intervalResidue_isUnit i), mul_one]

lemma bilinear_zero (a b : Weight d.L) : d.bilinear a b 0 = d.A0 a b := by
  simp only [bilinear, zero_mul, Data.expP, AddChar.map_zero_eq_one, mul_one,
    A0, D_one]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]

lemma bilinear_eq_pair_sum (a b : Weight d.L) (y : ZMod d.p) :
    d.bilinear a b y = ∑ q : Fin d.L × Fin d.L, (a q.1 : ℂ) * (b q.2 : ℂ) *
      d.expP (y * ((d.intervalUnit q.1 * d.intervalUnit q.2 : (ZMod d.p)ˣ) : ZMod d.p)) := by
  rw [Fintype.sum_prod_type]
  simp only [Units.val_mul, coe_intervalUnit, bilinear, mul_assoc]

lemma D_mul_eq_pair_sum (a b : Weight d.L) (χ : DirichletCharacter ℂ d.p) :
    d.D a χ * d.D b χ = ∑ q : Fin d.L × Fin d.L, (a q.1 : ℂ) * (b q.2 : ℂ) *
      χ ((d.intervalUnit q.1 * d.intervalUnit q.2 : (ZMod d.p)ˣ) : ZMod d.p) := by
  rw [Fintype.sum_prod_type]
  simp only [Units.val_mul, map_mul, coe_intervalUnit]
  rw [D, D, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma physical_parseval (a b : Weight d.L) :
    (∑ y : ZMod d.p, ‖d.bilinear a b y‖ ^ 2) =
      (d.p : ℝ) / d.N * ∑ χ : DirichletCharacter ℂ d.p, ‖d.D a χ * d.D b χ‖ ^ 2 := by
  let c : Fin d.L × Fin d.L → ℂ := fun q => (a q.1 : ℂ) * (b q.2 : ℂ)
  let v : Fin d.L × Fin d.L → (ZMod d.p)ˣ := fun q =>
    d.intervalUnit q.1 * d.intervalUnit q.2
  have ha := d.additive_parseval_complex c v
  have hm := d.multiplicative_parseval_complex c v
  have hB (y : ZMod d.p) : (∑ q, c q * d.expP (y * (v q : ZMod d.p))) =
      d.bilinear a b y := (d.bilinear_eq_pair_sum a b y).symm
  have hD (χ : DirichletCharacter ℂ d.p) : (∑ q, c q * χ (v q : ZMod d.p)) =
      d.D a χ * d.D b χ := (d.D_mul_eq_pair_sum a b χ).symm
  simp_rw [hB] at ha
  simp_rw [hD] at hm
  have hc : ((∑ y : ZMod d.p, ‖d.bilinear a b y‖ ^ 2 : ℝ) : ℂ) =
      (((d.p : ℝ) / d.N : ℝ) : ℂ) *
        ((∑ χ : DirichletCharacter ℂ d.p, ‖d.D a χ * d.D b χ‖ ^ 2 : ℝ) : ℂ) := by
    rw [ha, hm]
    push_cast
    field_simp [d.N_ne_zero]
  exact_mod_cast hc

lemma character_pair_energy_split (a b : Weight d.L) :
    (∑ χ : DirichletCharacter ℂ d.p, ‖d.D a χ * d.D b χ‖ ^ 2) =
      ‖d.A0 a b‖ ^ 2 + (d.L : ℝ) ^ 4 * d.P a b := by
  let F : DirichletCharacter ℂ d.p → ℝ := fun χ => ‖d.D a χ * d.D b χ‖ ^ 2
  have hsplit := Fintype.sum_eq_add_sum_subtype_ne F 1
  have hx (χ : DirichletCharacter ℂ d.p) :
      ‖d.x a χ * d.x b χ‖ ^ 2 = ((d.L : ℝ) ^ 4)⁻¹ * F χ := by
    simp only [x, F, norm_mul, norm_div, Complex.norm_natCast]
    field_simp [d.L_real_ne_zero]
  have hnon : (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, F χ.1) =
      (d.L : ℝ) ^ 4 * d.P a b := by
    rw [P, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    rw [hx]
    field_simp [d.L_real_ne_zero]
  change (∑ χ : DirichletCharacter ℂ d.p, F χ) = _
  rw [hsplit]
  change F 1 + (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, F χ.1) = _
  rw [hnon]
  rfl

lemma sum_ite_zero_eq_sub {α : Type*} [Fintype α] [DecidableEq α] [Zero α]
    (f : α → ℝ) : (∑ y, if y = 0 then 0 else f y) = (∑ y, f y) - f 0 := by
  have he : (∑ y, if y = 0 then 0 else f y) = ∑ y ∈ Finset.univ.erase 0, f y := by
    simp [Finset.sum_ite, Finset.filter_ne']
  rw [he]
  have hs := Finset.sum_erase_add Finset.univ f (Finset.mem_univ (0 : α))
  linarith

lemma N_real_add_one : (d.N : ℝ) + 1 = (d.p : ℝ) := by
  dsimp [N]
  have hp : 1 ≤ d.p := d.hp.pos
  norm_cast
  omega

/-- Proposition 4.1 (4.2): the second dual, with `B(0)` subtracted exactly once. -/
theorem second_dual (a b : Weight d.L) :
    d.energyFull a b = (d.p : ℝ) / d.N * (d.L : ℝ) ^ 4 * d.P a b +
      ‖d.A0 a b‖ ^ 2 / d.N := by
  have he : d.energyFull a b =
      (∑ y : ZMod d.p, ‖d.bilinear a b y‖ ^ 2) - ‖d.A0 a b‖ ^ 2 := by
    rw [energyFull, sum_ite_zero_eq_sub, d.bilinear_zero]
  rw [he, d.physical_parseval a b, d.character_pair_energy_split a b]
  have hp : (d.p : ℝ) = (d.N : ℝ) + 1 := d.N_real_add_one.symm
  rw [hp]
  field_simp [d.N_real_ne_zero]
  ring

lemma gaussNormalised_one :
    d.gaussNormalised 1 = -(Real.sqrt d.p : ℂ)⁻¹ := by
  simp only [gaussNormalised, MulChar.one_apply_coe, map_one, mul_one, d.sum_expP_units]
  ring

/-- Proposition 4.1 (4.1), evaluated at an arbitrary nonzero residue. -/
theorem completed_dual_unit (a b : Weight d.L) (n : (ZMod d.p)ˣ) :
    d.dualB a b (n : ZMod d.p) =
      ((d.N : ℂ) * d.bilinear a b (d.h * (n : ZMod d.p)) + d.A0 a b) /
        ((Real.sqrt d.p : ℂ) * (d.L : ℂ) ^ 2) := by
  let F : DirichletCharacter ℂ d.p → ℂ := fun χ =>
    d.gaussNormalised χ * χ d.h * d.x a χ * d.x b χ * χ (n : ZMod d.p)
  have hsplit := Fintype.sum_eq_add_sum_subtype_ne F 1
  have hall : (∑ χ : DirichletCharacter ℂ d.p, F χ) =
      (d.N : ℂ) * d.bilinear a b (d.h * (n : ZMod d.p)) /
        ((Real.sqrt d.p : ℂ) * (d.L : ℂ) ^ 2) := d.completed_dual_all a b n
  rw [hall] at hsplit
  have hh1 : (1 : DirichletCharacter ℂ d.p) d.h = 1 :=
    MulChar.one_apply (isUnit_iff_ne_zero.mpr d.hh)
  have hn1 : (1 : DirichletCharacter ℂ d.p) (n : ZMod d.p) = 1 :=
    MulChar.one_apply n.isUnit
  have hprincipal : F 1 = -d.A0 a b / ((Real.sqrt d.p : ℂ) * (d.L : ℂ) ^ 2) := by
    dsimp [F]
    rw [d.gaussNormalised_one, hh1, hn1]
    dsimp [A0, x]
    ring
  rw [hprincipal] at hsplit
  change (∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1}, F χ.1) = _
  linear_combination -hsplit

/-- Proposition 4.1 (4.1), evaluated on the manuscript's interval. -/
theorem completed_dual_interval (a b : Weight d.L) (i : Fin d.L) :
    d.dualB a b (d.intervalResidue i) =
      ((d.N : ℂ) * d.bilinear a b (d.h * d.intervalResidue i) + d.A0 a b) /
        ((Real.sqrt d.p : ℂ) * (d.L : ℂ) ^ 2) := by
  let n : (ZMod d.p)ˣ := (d.intervalResidue_isUnit i).unit
  have hn : (n : ZMod d.p) = d.intervalResidue i := (d.intervalResidue_isUnit i).unit_spec
  simpa only [hn] using d.completed_dual_unit a b n

lemma dual_norm_sq_interval (a b : Weight d.L) (i : Fin d.L) :
    ‖d.dualB a b (d.intervalResidue i)‖ ^ 2 =
      ((d.N : ℝ) ^ 2 * ‖d.bilinear a b (d.h * d.intervalResidue i)‖ ^ 2 +
        2 * d.N * (d.A0 a b *
          (starRingEnd ℂ) (d.bilinear a b (d.h * d.intervalResidue i))).re +
        ‖d.A0 a b‖ ^ 2) / ((d.p : ℝ) * (d.L : ℝ) ^ 4) := by
  have hnum : ‖(d.N : ℂ) * d.bilinear a b (d.h * d.intervalResidue i) + d.A0 a b‖ ^ 2 =
      (d.N : ℝ) ^ 2 * ‖d.bilinear a b (d.h * d.intervalResidue i)‖ ^ 2 +
        2 * d.N * (d.A0 a b *
          (starRingEnd ℂ) (d.bilinear a b (d.h * d.intervalResidue i))).re +
        ‖d.A0 a b‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq
      ((d.N : ℂ) * d.bilinear a b (d.h * d.intervalResidue i) + d.A0 a b),
      Complex.normSq_add]
    rw [Complex.normSq_mul, Complex.normSq_natCast]
    simp only [Complex.normSq_eq_norm_sq]
    have hz : (d.bilinear a b (d.h * d.intervalResidue i) *
        (starRingEnd ℂ) (d.A0 a b)).re =
        (d.A0 a b * (starRingEnd ℂ)
          (d.bilinear a b (d.h * d.intervalResidue i))).re := by
      have hh := Complex.conj_re (d.bilinear a b (d.h * d.intervalResidue i) *
        (starRingEnd ℂ) (d.A0 a b))
      simpa only [map_mul, starRingEnd_self_apply, mul_comm] using hh.symm
    have hc : (((d.N : ℂ) * d.bilinear a b (d.h * d.intervalResidue i)) *
        (starRingEnd ℂ) (d.A0 a b)).re =
        (d.N : ℝ) * (d.A0 a b * (starRingEnd ℂ)
          (d.bilinear a b (d.h * d.intervalResidue i))).re := by
      rw [show ((d.N : ℂ) * d.bilinear a b (d.h * d.intervalResidue i)) *
        (starRingEnd ℂ) (d.A0 a b) = (d.N : ℂ) *
          (d.bilinear a b (d.h * d.intervalResidue i) * (starRingEnd ℂ) (d.A0 a b)) by ring]
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, hz]
    rw [hc]
    ring
  rw [d.completed_dual_interval, norm_div, div_pow, hnum]
  have hsqrt : ‖(Real.sqrt d.p : ℂ)‖ = Real.sqrt d.p :=
    Complex.norm_of_nonneg (Real.sqrt_nonneg _)
  simp only [norm_mul, norm_pow, hsqrt, Complex.norm_natCast]
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

lemma dual_energy_sum (a b : Weight d.L) :
    (∑ i, ‖d.dualB a b (d.intervalResidue i)‖ ^ 2) =
      ((d.N : ℝ) ^ 2 * d.energyAt a b +
        2 * d.N * (d.A0 a b * (starRingEnd ℂ)
          (∑ i, d.bilinear a b (d.h * d.intervalResidue i))).re +
        (d.L : ℝ) * ‖d.A0 a b‖ ^ 2) / ((d.p : ℝ) * (d.L : ℝ) ^ 4) := by
  simp_rw [d.dual_norm_sq_interval]
  rw [← Finset.sum_div]
  congr 1
  have hcross : (∑ i, (d.A0 a b * (starRingEnd ℂ)
      (d.bilinear a b (d.h * d.intervalResidue i))).re) =
      (d.A0 a b * (starRingEnd ℂ)
        (∑ i, d.bilinear a b (d.h * d.intervalResidue i))).re := by
    simp only [map_sum, Finset.mul_sum, Complex.re_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← hcross]
  simp only [← Finset.mul_sum]
  rfl

/-- The same finite data with a different nonzero additive phase. -/
def withH (h : (ZMod d.p)ˣ) : Data where
  L := d.L
  p := d.p
  h := (h : ZMod d.p)
  hL := d.hL
  hp := d.hp
  h2L := d.h2L
  hh := Units.ne_zero h

@[simp] lemma withH_N (h : (ZMod d.p)ˣ) : (d.withH h).N = d.N := rfl

@[simp] lemma withH_energyAt (a b : Weight d.L) (h : (ZMod d.p)ˣ) :
    (d.withH h).energyAt a b =
      ∑ i, ‖d.bilinear a b ((h : ZMod d.p) * d.intervalResidue i)‖ ^ 2 := rfl

@[simp] lemma withH_energyFull (a b : Weight d.L) (h : (ZMod d.p)ˣ) :
    (d.withH h).energyFull a b = d.energyFull a b := rfl

@[simp] lemma withH_centredDefect (a b : Weight d.L) (h : (ZMod d.p)ˣ) :
    (d.withH h).centredDefect a b = (d.N : ℝ) / (d.L : ℝ) ^ 5 *
      (∑ i, ‖d.bilinear a b ((h : ZMod d.p) * d.intervalResidue i)‖ ^ 2) -
      d.energyFull a b / (d.L : ℝ) ^ 4 := rfl

lemma energyFull_eq_sum_units (a b : Weight d.L) :
    d.energyFull a b = ∑ y : (ZMod d.p)ˣ, ‖d.bilinear a b (y : ZMod d.p)‖ ^ 2 := by
  let f : ZMod d.p → ℝ := fun y => ‖d.bilinear a b y‖ ^ 2
  have hs := Fintype.sum_eq_add_sum_subtype_ne (fun y : ZMod d.p =>
    if y = 0 then 0 else f y) 0
  have he : (∑ y : ZMod d.p, if y = 0 then 0 else f y) =
      ∑ y : {y : ZMod d.p // y ≠ 0}, f y.1 := by
    rw [hs]
    simp only [ite_true, zero_add]
    apply Finset.sum_congr rfl
    intro y _
    simp [y.property]
  have hu : (∑ y : (ZMod d.p)ˣ, f (y : ZMod d.p)) =
      ∑ y : {y : ZMod d.p // y ≠ 0}, f y.1 :=
    Fintype.sum_equiv unitsEquivNeZero _ _ (fun _ => rfl)
  exact he.trans hu.symm

lemma P_nonneg (a b : Weight d.L) : 0 ≤ d.P a b := by
  dsimp [P]
  positivity

lemma bilinear_unit_eq_zero_of_energyFull_eq_zero (a b : Weight d.L)
    (hE : d.energyFull a b = 0) (y : (ZMod d.p)ˣ) :
    d.bilinear a b (y : ZMod d.p) = 0 := by
  have hs : (∑ z : (ZMod d.p)ˣ, ‖d.bilinear a b (z : ZMod d.p)‖ ^ 2) = 0 := by
    rw [← d.energyFull_eq_sum_units a b, hE]
  have hle : ‖d.bilinear a b (y : ZMod d.p)‖ ^ 2 ≤ 0 := by
    have hh := Finset.single_le_sum
      (f := fun z : (ZMod d.p)ˣ => ‖d.bilinear a b (z : ZMod d.p)‖ ^ 2)
      (fun z _ => sq_nonneg ‖d.bilinear a b (z : ZMod d.p)‖) (Finset.mem_univ y)
    rw [hs] at hh
    exact hh
  have hz : ‖d.bilinear a b (y : ZMod d.p)‖ ^ 2 = 0 :=
    le_antisymm hle (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

lemma A0_eq_zero_of_energyFull_eq_zero (a b : Weight d.L)
    (hE : d.energyFull a b = 0) : d.A0 a b = 0 := by
  have hs := d.second_dual a b
  rw [hE] at hs
  have hP := d.P_nonneg a b
  have hp : 0 ≤ (d.p : ℝ) / d.N * (d.L : ℝ) ^ 4 * d.P a b := by
    have hN : 0 < (d.N : ℝ) := by exact_mod_cast d.N_pos
    positivity
  have hA : 0 ≤ ‖d.A0 a b‖ ^ 2 / (d.N : ℝ) := by positivity
  have hz : ‖d.A0 a b‖ ^ 2 / (d.N : ℝ) = 0 := by nlinarith
  have hn : ‖d.A0 a b‖ ^ 2 = 0 := by
    rcases (div_eq_zero_iff.mp hz) with h | h
    · exact h
    · exact False.elim (d.N_real_ne_zero h)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)

lemma sum_energyAt_units (a b : Weight d.L) :
    (∑ h : (ZMod d.p)ˣ, (d.withH h).energyAt a b) =
      (d.L : ℝ) * d.energyFull a b := by
  have hreindex (i : Fin d.L) :
      (∑ h : (ZMod d.p)ˣ, ‖d.bilinear a b ((h : ZMod d.p) * d.intervalResidue i)‖ ^ 2) =
        ∑ y : (ZMod d.p)ˣ, ‖d.bilinear a b (y : ZMod d.p)‖ ^ 2 := by
    let e : (ZMod d.p)ˣ ≃ (ZMod d.p)ˣ := Equiv.mulRight (d.intervalUnit i)
    exact Fintype.sum_equiv e _ _ (fun h => by
      change ‖d.bilinear a b ((h : ZMod d.p) * d.intervalResidue i)‖ ^ 2 =
        ‖d.bilinear a b ((h * d.intervalUnit i : (ZMod d.p)ˣ) : ZMod d.p)‖ ^ 2
      simp only [Units.val_mul, coe_intervalUnit])
  simp only [withH_energyAt]
  rw [Finset.sum_comm]
  simp_rw [hreindex]
  rw [← d.energyFull_eq_sum_units a b]
  simp

/-- Proposition 4.1 (4.4): the fixed-pair mean over all nonzero `h` is zero. -/
theorem centredDefect_mean_zero (a b : Weight d.L) :
    (1 / (d.N : ℝ)) * ∑ h : (ZMod d.p)ˣ, (d.withH h).centredDefect a b = 0 := by
  have hsum : (∑ h : (ZMod d.p)ˣ, (d.withH h).centredDefect a b) = 0 := by
    have hE := d.sum_energyAt_units a b
    simp only [withH_energyAt] at hE
    simp only [withH_centredDefect]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hE]
    simp only [Finset.sum_const, Finset.card_univ, d.card_units, nsmul_eq_mul]
    field_simp [d.L_real_ne_zero]
    ring
  rw [hsum]
  ring



lemma Q0_sq : d.Q0 ^ 2 = (d.L : ℝ) ^ 6 / (d.N : ℝ) := by
  rw [Q0, div_pow, Real.sq_sqrt (by positivity)]
  ring

lemma trilinear_eq_sum_bilinear_second (a f b : Weight d.L) :
    d.trilinearSum a f b =
      ∑ j, (f j : ℂ) * d.bilinear a b (d.h * d.intervalResidue j) := by
  simp only [trilinearSum, bilinear, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  have he : d.h * d.intervalResidue i * d.intervalResidue j * d.intervalResidue k =
      (d.h * d.intervalResidue j) * d.intervalResidue i * d.intervalResidue k := by ring
  rw [he]
  ring

lemma trilinear_eq_sum_bilinear_third (a b f : Weight d.L) :
    d.trilinearSum a b f =
      ∑ k, (f k : ℂ) * d.bilinear a b (d.h * d.intervalResidue k) := by
  simp only [trilinearSum, bilinear, Finset.mul_sum]
  calc
    (∑ i, ∑ j, ∑ k, (a i : ℂ) * (b j : ℂ) * (f k : ℂ) *
        d.expP (d.h * d.intervalResidue i * d.intervalResidue j * d.intervalResidue k)) =
      ∑ i, ∑ k, ∑ j, (a i : ℂ) * (b j : ℂ) * (f k : ℂ) *
        d.expP (d.h * d.intervalResidue i * d.intervalResidue j * d.intervalResidue k) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, (a i : ℂ) * (b j : ℂ) * (f k : ℂ) *
        d.expP (d.h * d.intervalResidue i * d.intervalResidue j * d.intervalResidue k) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have he : d.h * d.intervalResidue i * d.intervalResidue j * d.intervalResidue k =
          (d.h * d.intervalResidue k) * d.intervalResidue i * d.intervalResidue j := by ring
      rw [he]
      ring

/-- Proposition 4.1 (4.5), with the arbitrary remaining leg in the first position. -/
theorem pair_cauchy_first (f a b : Weight d.L) :
    ‖d.trilinearSum f a b‖ ^ 2 / d.Q0 ^ 2 ≤
      (d.N : ℝ) / (d.L : ℝ) ^ 5 * d.energyAt a b := by
  rw [d.trilinear_eq_sum_bilinear_first f a b]
  calc
    ‖∑ i, (f i : ℂ) * d.bilinear a b (d.h * d.intervalResidue i)‖ ^ 2 / d.Q0 ^ 2 ≤
        ((d.L : ℝ) * d.energyAt a b) / d.Q0 ^ 2 :=
      div_le_div_of_nonneg_right (d.norm_sum_weight_bilinear_sq_le f a b) (sq_nonneg _)
    _ = (d.N : ℝ) / (d.L : ℝ) ^ 5 * d.energyAt a b := by
      rw [d.Q0_sq]
      field_simp [d.L_real_ne_zero, d.N_real_ne_zero]

/-- Proposition 4.1 (4.5), with the arbitrary remaining leg in the second position. -/
theorem pair_cauchy_second (a f b : Weight d.L) :
    ‖d.trilinearSum a f b‖ ^ 2 / d.Q0 ^ 2 ≤
      (d.N : ℝ) / (d.L : ℝ) ^ 5 * d.energyAt a b := by
  rw [d.trilinear_eq_sum_bilinear_second a f b]
  calc
    ‖∑ i, (f i : ℂ) * d.bilinear a b (d.h * d.intervalResidue i)‖ ^ 2 / d.Q0 ^ 2 ≤
        ((d.L : ℝ) * d.energyAt a b) / d.Q0 ^ 2 :=
      div_le_div_of_nonneg_right (d.norm_sum_weight_bilinear_sq_le f a b) (sq_nonneg _)
    _ = (d.N : ℝ) / (d.L : ℝ) ^ 5 * d.energyAt a b := by
      rw [d.Q0_sq]
      field_simp [d.L_real_ne_zero, d.N_real_ne_zero]

/-- Proposition 4.1 (4.5), with the arbitrary remaining leg in the third position. -/
theorem pair_cauchy_third (a b f : Weight d.L) :
    ‖d.trilinearSum a b f‖ ^ 2 / d.Q0 ^ 2 ≤
      (d.N : ℝ) / (d.L : ℝ) ^ 5 * d.energyAt a b := by
  rw [d.trilinear_eq_sum_bilinear_third a b f]
  calc
    ‖∑ i, (f i : ℂ) * d.bilinear a b (d.h * d.intervalResidue i)‖ ^ 2 / d.Q0 ^ 2 ≤
        ((d.L : ℝ) * d.energyAt a b) / d.Q0 ^ 2 :=
      div_le_div_of_nonneg_right (d.norm_sum_weight_bilinear_sq_le f a b) (sq_nonneg _)
    _ = (d.N : ℝ) / (d.L : ℝ) ^ 5 * d.energyAt a b := by
      rw [d.Q0_sq]
      field_simp [d.L_real_ne_zero, d.N_real_ne_zero]


theorem one_le_pair_energy_first_of_Q0_sq_le (f a b : Weight d.L)
    (h : d.Q0 ^ 2 ≤ ‖d.trilinearSum f a b‖ ^ 2) :
    1 ≤ (d.N : ℝ) / (d.L : ℝ) ^ 5 * d.energyAt a b := by
  have hq : 0 < d.Q0 ^ 2 := sq_pos_of_pos d.Q0_pos
  have hh : 1 ≤ ‖d.trilinearSum f a b‖ ^ 2 / d.Q0 ^ 2 := by
    rw [le_div_iff₀ hq]
    simpa using h
  exact hh.trans (d.pair_cauchy_first f a b)

theorem one_le_pair_energy_second_of_Q0_sq_le (a f b : Weight d.L)
    (h : d.Q0 ^ 2 ≤ ‖d.trilinearSum a f b‖ ^ 2) :
    1 ≤ (d.N : ℝ) / (d.L : ℝ) ^ 5 * d.energyAt a b := by
  have hq : 0 < d.Q0 ^ 2 := sq_pos_of_pos d.Q0_pos
  have hh : 1 ≤ ‖d.trilinearSum a f b‖ ^ 2 / d.Q0 ^ 2 := by
    rw [le_div_iff₀ hq]
    simpa using h
  exact hh.trans (d.pair_cauchy_second a f b)

theorem one_le_pair_energy_third_of_Q0_sq_le (a b f : Weight d.L)
    (h : d.Q0 ^ 2 ≤ ‖d.trilinearSum a b f‖ ^ 2) :
    1 ≤ (d.N : ℝ) / (d.L : ℝ) ^ 5 * d.energyAt a b := by
  have hq : 0 < d.Q0 ^ 2 := sq_pos_of_pos d.Q0_pos
  have hh : 1 ≤ ‖d.trilinearSum a b f‖ ^ 2 / d.Q0 ^ 2 := by
    rw [le_div_iff₀ hq]
    simpa using h
  exact hh.trans (d.pair_cauchy_third a b f)

/-- Remark 4.2 for an exact maximiser: all three uncentred pair energies are at least one. -/
theorem uncentred_obstruction_of_attained {u v w : Weight d.L}
    (hmax : d.Q = ‖d.trilinearSum u v w‖) :
    1 ≤ (d.N : ℝ) / (d.L : ℝ) ^ 5 * d.energyAt v w ∧
    1 ≤ (d.N : ℝ) / (d.L : ℝ) ^ 5 * d.energyAt u w ∧
    1 ≤ (d.N : ℝ) / (d.L : ℝ) ^ 5 * d.energyAt u v := by
  have hl : d.Q0 ^ 2 ≤ ‖d.trilinearSum u v w‖ ^ 2 := by
    rw [← hmax]
    exact pow_le_pow_left₀ d.Q0_pos.le (Character.Q_lower_bound d) 2
  exact ⟨d.one_le_pair_energy_first_of_Q0_sq_le u v w hl,
    d.one_le_pair_energy_second_of_Q0_sq_le u v w hl,
    d.one_le_pair_energy_third_of_Q0_sq_le u v w hl⟩

lemma centredDefect_eq_zero_of_energyFull_eq_zero (a b : Weight d.L)
    (hE : d.energyFull a b = 0) : d.centredDefect a b = 0 := by
  let hu : (ZMod d.p)ˣ := (isUnit_iff_ne_zero.mpr d.hh).unit
  have huval : (hu : ZMod d.p) = d.h := (isUnit_iff_ne_zero.mpr d.hh).unit_spec
  have hB (i : Fin d.L) : d.bilinear a b (d.h * d.intervalResidue i) = 0 := by
    have hh := d.bilinear_unit_eq_zero_of_energyFull_eq_zero a b hE (hu * d.intervalUnit i)
    simpa only [Units.val_mul, huval, coe_intervalUnit] using hh
  have hAt : d.energyAt a b = 0 := by
    simp [energyAt, hB]
  rw [centredDefect, hAt, hE]
  ring

/-- Proposition 4.1 (4.3): both principal corrections survive with positive sign. -/
theorem offDiagonal_eq_centred (a b : Weight d.L) :
    d.offDiagonal a b = d.centredDefect a b +
      (2 / (d.L : ℝ) ^ 5) * (d.A0 a b * (starRingEnd ℂ)
        (∑ i, d.bilinear a b (d.h * d.intervalResidue i))).re +
      2 * ‖d.A0 a b‖ ^ 2 / ((d.N : ℝ) * (d.L : ℝ) ^ 4) := by
  have hP : (d.p : ℝ) / d.N * d.P a b =
      d.energyFull a b / (d.L : ℝ) ^ 4 -
        ‖d.A0 a b‖ ^ 2 / ((d.N : ℝ) * (d.L : ℝ) ^ 4) := by
    have hs := d.second_dual a b
    field_simp [d.N_real_ne_zero, d.L_real_ne_zero] at hs ⊢
    linear_combination -hs
  rw [offDiagonal, d.dual_energy_sum a b, hP, centredDefect]
  field_simp [d.p_real_ne_zero, d.N_real_ne_zero, d.L_real_ne_zero]
  ring


/-- Entrywise scaling of a bounded weight by a real factor in `[0,1]`. -/
def scaleWeight {L : ℕ} (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (a : Weight L) : Weight L := fun i =>
  ⟨(ρ : ℂ) * (a i : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0]
    calc
      ρ * ‖(a i : ℂ)‖ ≤ ρ * 1 :=
        mul_le_mul_of_nonneg_left (weight_norm_le_one a i) hρ0
      _ ≤ 1 := by simpa using hρ1⟩

@[simp] lemma scaleWeight_apply {L : ℕ} (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (a : Weight L) (i : Fin L) :
    (scaleWeight ρ hρ0 hρ1 a i : ℂ) = (ρ : ℂ) * (a i : ℂ) := rfl

lemma trilinearSum_scaleWeight (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (u v w : Weight d.L) :
    d.trilinearSum (scaleWeight ρ hρ0 hρ1 u) (scaleWeight ρ hρ0 hρ1 v)
      (scaleWeight ρ hρ0 hρ1 w) = (ρ : ℂ) ^ 3 * d.trilinearSum u v w := by
  simp only [trilinearSum, scaleWeight_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma norm_trilinearSum_scaleWeight (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (u v w : Weight d.L) :
    ‖d.trilinearSum (scaleWeight ρ hρ0 hρ1 u) (scaleWeight ρ hρ0 hρ1 v)
      (scaleWeight ρ hρ0 hρ1 w)‖ = ρ ^ 3 * ‖d.trilinearSum u v w‖ := by
  rw [d.trilinearSum_scaleWeight ρ hρ0 hρ1, norm_mul, norm_pow,
    Complex.norm_of_nonneg hρ0]

lemma phaseDistance_scaleWeight_ge (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (a : Weight d.L) (χ : DirichletCharacter ℂ d.p) (ζ : Circle) :
    (1 - ρ) ^ 2 ≤ d.phaseDistance (scaleWeight ρ hρ0 hρ1 a) χ ζ := by
  have hχ (i : Fin d.L) : ‖χ (d.intervalResidue i)‖ = 1 := by
    have hh := χ.apply_mem_rootsOfUnity (d.intervalUnit i)
    have hn := Complex.norm_eq_one_of_mem_rootsOfUnity hh
    change ‖(χ.toUnitHom (d.intervalUnit i) : ℂ)‖ = 1 at hn
    simpa only [MulChar.coe_toUnitHom, coe_intervalUnit] using hn
  have hterm (i : Fin d.L) : (1 - ρ) ^ 2 ≤
      ‖(scaleWeight ρ hρ0 hρ1 a i : ℂ) - (ζ : ℂ) *
        (starRingEnd ℂ) (χ (d.intervalResidue i))‖ ^ 2 := by
    have ht : ‖(ζ : ℂ) * (starRingEnd ℂ) (χ (d.intervalResidue i))‖ = 1 := by
      simp [hχ i]
    have ha : ‖(scaleWeight ρ hρ0 hρ1 a i : ℂ)‖ ≤ ρ := by
      rw [scaleWeight_apply, norm_mul, Complex.norm_of_nonneg hρ0]
      calc
        ρ * ‖(a i : ℂ)‖ ≤ ρ * 1 :=
          mul_le_mul_of_nonneg_left (weight_norm_le_one a i) hρ0
        _ = ρ := mul_one _
    have hd : 1 - ρ ≤ ‖(scaleWeight ρ hρ0 hρ1 a i : ℂ) - (ζ : ℂ) *
        (starRingEnd ℂ) (χ (d.intervalResidue i))‖ := by
      have hh := norm_sub_norm_le ((ζ : ℂ) *
        (starRingEnd ℂ) (χ (d.intervalResidue i)))
        (scaleWeight ρ hρ0 hρ1 a i : ℂ)
      rw [ht, norm_sub_rev] at hh
      linarith
    exact pow_le_pow_left₀ (by linarith) hd 2
  dsimp [phaseDistance]
  calc
    (1 - ρ) ^ 2 = (d.L : ℝ)⁻¹ * ∑ _i : Fin d.L, (1 - ρ) ^ 2 := by
      simp [d.L_real_ne_zero]
    _ ≤ (d.L : ℝ)⁻¹ * ∑ i, ‖(scaleWeight ρ hρ0 hρ1 a i : ℂ) - (ζ : ℂ) *
        (starRingEnd ℂ) (χ (d.intervalResidue i))‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun i _ => hterm i

lemma phaseMin_scaleWeight_ge (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (a : Weight d.L) (χ : DirichletCharacter ℂ d.p) :
    (1 - ρ) ^ 2 ≤ d.phaseMin (scaleWeight ρ hρ0 hρ1 a) χ := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨ζ, rfl⟩
  exact d.phaseDistance_scaleWeight_ge ρ hρ0 hρ1 a χ ζ

lemma defect_scaleWeight_ge (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (u v w : Weight d.L) :
    (1 - ρ) ^ 2 ≤ d.defect (scaleWeight ρ hρ0 hρ1 u)
      (scaleWeight ρ hρ0 hρ1 v) (scaleWeight ρ hρ0 hρ1 w) := by
  let _ := d.nonprincipal_nonempty
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨χ, rfl⟩
  exact (d.phaseMin_scaleWeight_ge ρ hρ0 hρ1 u χ.1).trans (le_max_left _ _)

lemma scaled_maximiser_example (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ u v w : Weight d.L,
      ‖d.trilinearSum u v w‖ / d.Q = ρ ^ 3 ∧ (1 - ρ) ^ 2 ≤ d.defect u v w := by
  obtain ⟨u, v, w, hmax⟩ := Q_attained d
  let su := scaleWeight ρ hρ0 hρ1 u
  let sv := scaleWeight ρ hρ0 hρ1 v
  let sw := scaleWeight ρ hρ0 hρ1 w
  refine ⟨su, sv, sw, ?_, d.defect_scaleWeight_ge ρ hρ0 hρ1 u v w⟩
  dsimp [su, sv, sw]
  rw [d.norm_trilinearSum_scaleWeight ρ hρ0 hρ1, ← hmax]
  have hQ : 0 < d.Q := d.Q0_pos.trans_le (Character.Q_lower_bound d)
  field_simp [ne_of_gt hQ]

lemma scaled_maximiser_log_example (hlog : 1 ≤ Real.log (d.L : ℝ)) :
    ∃ u v w : Weight d.L,
      ‖d.trilinearSum u v w‖ / d.Q = (1 - 1 / Real.log (d.L : ℝ)) ^ 3 ∧
        1 / (Real.log (d.L : ℝ)) ^ 2 ≤ d.defect u v w := by
  have hl : 0 < Real.log (d.L : ℝ) := zero_lt_one.trans_le hlog
  have hrec : 1 / Real.log (d.L : ℝ) ≤ 1 := (div_le_one hl).mpr hlog
  have hρ0 : 0 ≤ 1 - 1 / Real.log (d.L : ℝ) := sub_nonneg.mpr hrec
  have hρ1 : 1 - 1 / Real.log (d.L : ℝ) ≤ 1 :=
    sub_le_self _ (by positivity)
  obtain ⟨u, v, w, hr, hd⟩ := d.scaled_maximiser_example
    (1 - 1 / Real.log (d.L : ℝ)) hρ0 hρ1
  refine ⟨u, v, w, hr, ?_⟩
  have he : 1 / (Real.log (d.L : ℝ)) ^ 2 =
      (1 - (1 - 1 / Real.log (d.L : ℝ))) ^ 2 := by
    field_simp [ne_of_gt hl]
    ring
  rw [he]
  exact hd

lemma tendsto_log_scaled_ratio :
    Filter.Tendsto (fun x : ℝ => (1 - 1 / Real.log x) ^ 3)
      Filter.atTop (nhds 1) := by
  have hi : Filter.Tendsto (fun x : ℝ => 1 / Real.log x) Filter.atTop (nhds 0) := by
    exact Real.tendsto_log_atTop.inv_tendsto_atTop.congr (fun x => by simp)
  convert (tendsto_const_nhds.sub hi).pow 3 using 1 ; norm_num

lemma tendsto_log_scaled_ratio_along (δ : ℕ → Data)
    (hδ : Filter.Tendsto (fun j => (δ j).L) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun j => (1 - 1 / Real.log ((δ j).L : ℝ)) ^ 3)
      Filter.atTop (nhds 1) := by
  have hreal : Filter.Tendsto (fun j => ((δ j).L : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hδ
  exact tendsto_log_scaled_ratio.comp hreal

lemma eventually_power_lt_inv_log_sq (C c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, C / x ^ c < 1 / (Real.log x) ^ 2 := by
  by_cases hC : 0 ≤ C
  · have hc' : 0 < 1 / (C + 1) := by positivity
    have ho := (isLittleO_log_rpow_rpow_atTop (s := c) 2 hc).def hc'
    filter_upwards [ho, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hlog : 0 < Real.log x := Real.log_pos hx1
    have hxpow : 0 < x ^ c := Real.rpow_pos_of_pos (zero_lt_one.trans hx1) c
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog.le _),
      Real.norm_of_nonneg hxpow.le, Real.rpow_two] at hx
    have hmul : (C + 1) * (Real.log x) ^ 2 ≤ x ^ c := by
      calc
        (C + 1) * (Real.log x) ^ 2 ≤ (C + 1) * ((1 / (C + 1)) * x ^ c) :=
          mul_le_mul_of_nonneg_left hx (by linarith)
        _ = x ^ c := by field_simp
    have hstrict : C * (Real.log x) ^ 2 < x ^ c := by
      have hs : 0 < (Real.log x) ^ 2 := sq_pos_of_pos hlog
      nlinarith
    exact (div_lt_div_iff₀ hxpow (sq_pos_of_pos hlog)).mpr (by simpa using hstrict)
  · have hC' : C < 0 := lt_of_not_ge hC
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx1
    have hlog : 0 < Real.log x := Real.log_pos hx1
    have hxpow : 0 < x ^ c := Real.rpow_pos_of_pos (zero_lt_one.trans hx1) c
    exact (div_neg_of_neg_of_pos hC' hxpow).trans (by positivity)

/-- No fixed positive power rate can hold along scaled maximisers of any admissible
sequence with `L → ∞`; the quantifier allows an arbitrary constant `C` as well. -/
theorem no_uniform_power_rate_for_scaled_maximisers (δ : ℕ → Data)
    (hδ : Filter.Tendsto (fun j => (δ j).L) Filter.atTop Filter.atTop)
    (C c : ℝ) (hc : 0 < c) :
    ¬ (∀ᶠ j in Filter.atTop, ∀ u v w : Weight (δ j).L,
      ‖(δ j).trilinearSum u v w‖ / (δ j).Q =
          (1 - 1 / Real.log ((δ j).L : ℝ)) ^ 3 →
        (δ j).defect u v w ≤ C / ((δ j).L : ℝ) ^ c) := by
  intro hb
  have hreal : Filter.Tendsto (fun j => ((δ j).L : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hδ
  have hlog : ∀ᶠ j in Filter.atTop, 1 ≤ Real.log ((δ j).L : ℝ) :=
    hreal.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)
  have hineq : ∀ᶠ j in Filter.atTop,
      C / ((δ j).L : ℝ) ^ c < 1 / (Real.log ((δ j).L : ℝ)) ^ 2 :=
    hreal.eventually (eventually_power_lt_inv_log_sq C c hc)
  have hf : Filter.Eventually (fun _ : ℕ => False) Filter.atTop := by
    filter_upwards [hb, hlog, hineq] with j hbj hlogj hineqj
    obtain ⟨u, v, w, hr, hd⟩ := (δ j).scaled_maximiser_log_example hlogj
    exact (not_lt_of_ge (hd.trans (hbj u v w hr))) hineqj
  obtain ⟨j, hj⟩ := hf.exists
  exact hj

/-- The manuscript's fixed `L⁻ᶜ` obstruction, for arbitrary admissible `L_j → ∞`. -/
theorem no_fixed_power_rate_for_scaled_maximisers (δ : ℕ → Data)
    (hδ : Filter.Tendsto (fun j => (δ j).L) Filter.atTop Filter.atTop)
    (c : ℝ) (hc : 0 < c) :
    ¬ (∀ᶠ j in Filter.atTop, ∀ u v w : Weight (δ j).L,
      ‖(δ j).trilinearSum u v w‖ / (δ j).Q =
          (1 - 1 / Real.log ((δ j).L : ℝ)) ^ 3 →
        (δ j).defect u v w ≤ ((δ j).L : ℝ) ^ (-c)) := by
  intro hb
  apply no_uniform_power_rate_for_scaled_maximisers δ hδ 1 c hc
  filter_upwards [hb] with j hbj u v w hr
  have hh := hbj u v w hr
  simpa [Real.rpow_neg (by positivity : (0 : ℝ) ≤ ((δ j).L : ℝ)), one_div] using hh

theorem offDiagonal_eq_zero_of_energyFull_eq_zero (a b : Weight d.L)
    (hE : d.energyFull a b = 0) : d.offDiagonal a b = 0 := by
  have hA := d.A0_eq_zero_of_energyFull_eq_zero a b hE
  have hD := d.centredDefect_eq_zero_of_energyFull_eq_zero a b hE
  rw [d.offDiagonal_eq_centred, hD, hA]
  simp

end
end Data
end SATG
