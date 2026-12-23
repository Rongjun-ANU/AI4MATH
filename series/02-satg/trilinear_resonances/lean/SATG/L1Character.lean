import SATG.Compactness

open scoped BigOperators ComplexConjugate
open Complex

namespace SATG
noncomputable section
set_option autoImplicit false

namespace Data

variable (d : Data)

namespace Character

lemma N_pos : 0 < d.N := by
  have hp : 2 ≤ d.p := d.hp.two_le
  dsimp [N]
  omega

lemma N_ne_zero : d.N ≠ 0 := (N_pos d).ne'

lemma N_cast_ne_zero : (d.N : ℂ) ≠ 0 := by
  exact_mod_cast N_ne_zero d

lemma N_real_ne_zero : (d.N : ℝ) ≠ 0 := by
  exact_mod_cast N_ne_zero d

lemma N_eq_totient : d.N = d.p.totient := by
  exact (Nat.totient_prime d.hp).symm

lemma intervalIndex_pos (i : Fin d.L) : 0 < d.intervalIndex i := by
  dsimp [intervalIndex]
  omega

lemma intervalIndex_lt_p (i : Fin d.L) : d.intervalIndex i < d.p := by
  exact (intervalIndex_bounds d i).2.trans_lt d.h2L

lemma intervalResidue_ne_zero (i : Fin d.L) : d.intervalResidue i ≠ 0 := by
  rw [intervalResidue, Ne, ZMod.natCast_eq_zero_iff]
  exact fun hdvd ↦ (not_le_of_gt (intervalIndex_lt_p d i))
    (Nat.le_of_dvd (intervalIndex_pos d i) hdvd)

lemma intervalResidue_isUnit (i : Fin d.L) : IsUnit (d.intervalResidue i) :=
  (intervalResidue_ne_zero d i).isUnit

lemma intervalResidue_injective : Function.Injective d.intervalResidue := by
  intro i j hij
  apply Fin.ext
  have heq : d.intervalIndex i = d.intervalIndex j := by
    rw [← Nat.mod_eq_of_lt (intervalIndex_lt_p d i),
      ← Nat.mod_eq_of_lt (intervalIndex_lt_p d j)]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hij
  dsimp [intervalIndex] at heq
  omega

lemma character_interval_norm (χ : DirichletCharacter ℂ d.p) (i : Fin d.L) :
    ‖χ (d.intervalResidue i)‖ = 1 := by
  let u : (ZMod d.p)ˣ := (intervalResidue_isUnit d i).unit
  have hu : (u : ZMod d.p) = d.intervalResidue i := (intervalResidue_isUnit d i).unit_spec
  rw [← hu]
  exact χ.unit_norm_eq_one u

/-- The bounded weight obtained by evaluating a character on the interval. -/
def characterWeight (χ : DirichletCharacter ℂ d.p) : Weight d.L :=
  fun i ↦ ⟨χ (d.intervalResidue i), by
    rw [mem_closedBall_zero_iff]
    exact χ.norm_le_one _⟩

@[simp] lemma characterWeight_apply (χ : DirichletCharacter ℂ d.p) (i : Fin d.L) :
    (characterWeight d χ i : ℂ) = χ (d.intervalResidue i) := rfl

lemma expP_apply (x : ZMod d.p) : d.expP x = ZMod.stdAddChar x := rfl

lemma expP_mulShift (a x : ZMod d.p) :
    d.expP (a * x) = (ZMod.stdAddChar.mulShift a) x := rfl

lemma sum_units_eq_gaussSum (χ : DirichletCharacter ℂ d.p) (ψ : AddChar (ZMod d.p) ℂ) :
    (∑ r : (ZMod d.p)ˣ, ψ (r : ZMod d.p) * (starRingEnd ℂ) (χ (r : ZMod d.p))) =
      gaussSum χ⁻¹ ψ := by
  calc
    _ = ∑ r ∈ ({0} : Finset (ZMod d.p))ᶜ,
        ψ r * (starRingEnd ℂ) (χ r) :=
      (Fintype.sum_compl_zero (fun r ↦ ψ r * (starRingEnd ℂ) (χ r))).symm
    _ = ∑ r : ZMod d.p, ψ r * (starRingEnd ℂ) (χ r) := by
      rw [← Finset.sum_compl_add_sum (s := ({0} : Finset (ZMod d.p)))]
      simp only [Finset.sum_singleton, Finset.mem_singleton, add_eq_left]
      rw [MulChar.map_nonunit χ not_isUnit_zero]
      simp
    _ = gaussSum χ⁻¹ ψ := by
      rw [gaussSum]
      apply Finset.sum_congr rfl
      intro r _
      change ψ r * star (χ r) = χ⁻¹ r * ψ r
      rw [MulChar.star_apply']
      ring

lemma character_norm_of_ne_zero (χ : DirichletCharacter ℂ d.p) {x : ZMod d.p}
    (hx : x ≠ 0) : ‖χ x‖ = 1 := by
  let u : (ZMod d.p)ˣ := hx.isUnit.unit
  have hu : (u : ZMod d.p) = x := hx.isUnit.unit_spec
  rw [← hu]
  exact χ.unit_norm_eq_one u

lemma charCoefficient_eq_gaussSum (χ : DirichletCharacter ℂ d.p) :
    d.charCoefficient χ = (d.N : ℂ)⁻¹ * χ d.h *
      gaussSum χ⁻¹ (ZMod.stdAddChar (N := d.p)) := by
  let hu : (ZMod d.p)ˣ := d.hh.isUnit.unit
  have huval : (hu : ZMod d.p) = d.h := d.hh.isUnit.unit_spec
  rw [charCoefficient]
  change (d.N : ℂ)⁻¹ * (∑ r : (ZMod d.p)ˣ,
    (ZMod.stdAddChar.mulShift d.h) (r : ZMod d.p) *
      (starRingEnd ℂ) (χ (r : ZMod d.p))) = _
  rw [sum_units_eq_gaussSum]
  rw [← huval, gaussSum_mulShift_eq]
  simp only [inv_inv, huval]
  ring

lemma stdAddChar_ne_one : (ZMod.stdAddChar (N := d.p)) ≠ 1 := by
  intro hψ
  have hz : (1 : ZMod d.p) = 0 := by
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_zero_eq_one]
    change ZMod.stdAddChar 1 = (1 : ℂ)
    rw [hψ]
    rfl
  exact one_ne_zero hz

lemma norm_gaussSum (χ : DirichletCharacter ℂ d.p) (hχ : χ ≠ 1) :
    ‖gaussSum χ (ZMod.stdAddChar (N := d.p))‖ = Real.sqrt d.p := by
  let G := gaussSum χ (ZMod.stdAddChar (N := d.p))
  have hG : G * (starRingEnd ℂ) G = (d.p : ℂ) := by
    change G * star G = (d.p : ℂ)
    rw [star_gaussSum_eq]
    simpa only [ZMod.card] using
      (gaussSum_mul_gaussSum_eq_card hχ (ZMod.isPrimitive_stdAddChar d.p))
  have hsq : Complex.normSq G = (d.p : ℝ) := by
    rw [Complex.mul_conj] at hG
    have hr := congrArg Complex.re hG
    simpa using hr
  calc
    ‖G‖ = Real.sqrt (‖G‖ ^ 2) := (Real.sqrt_sq (norm_nonneg G)).symm
    _ = Real.sqrt (Complex.normSq G) := by rw [Complex.normSq_eq_norm_sq]
    _ = Real.sqrt d.p := by rw [hsq]

lemma charCoefficient_principal : d.charCoefficient 1 = -(d.N : ℂ)⁻¹ := by
  rw [charCoefficient_eq_gaussSum]
  simp only [inv_one, MulChar.one_apply d.hh.isUnit, one_mul]
  rw [gaussSum_one_left (stdAddChar_ne_one d)]
  ring

lemma norm_charCoefficient_of_ne_one (χ : DirichletCharacter ℂ d.p) (hχ : χ ≠ 1) :
    ‖d.charCoefficient χ‖ = Real.sqrt d.p / d.N := by
  rw [charCoefficient_eq_gaussSum]
  have hinv : χ⁻¹ ≠ 1 := by simpa using hχ
  rw [norm_mul, norm_mul, norm_inv, character_norm_of_ne_zero d χ d.hh,
    norm_gaussSum d χ⁻¹ hinv]
  simp only [Complex.norm_natCast, one_mul]
  ring

lemma sum_characters_mul_conj {x y : ZMod d.p} (hx : IsUnit x) (hy : IsUnit y) :
    (∑ χ : DirichletCharacter ℂ d.p, χ x * (starRingEnd ℂ) (χ y)) =
      if x = y then (d.N : ℂ) else 0 := by
  calc
    _ = ∑ χ : DirichletCharacter ℂ d.p, χ y⁻¹ * χ x := by
      apply Finset.sum_congr rfl
      intro χ _
      change χ x * star (χ y) = χ y⁻¹ * χ x
      rw [MulChar.star_apply', MulChar.inv_apply']
      ring
    _ = if y = x then (d.p.totient : ℂ) else 0 :=
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ hy x
    _ = if x = y then (d.N : ℂ) else 0 := by
      by_cases h : x = y
      · subst y
        simp [N_eq_totient]
      · have h' : y ≠ x := Ne.symm h
        simp [h, h', N_eq_totient]

lemma parseval_complex (a : Weight d.L) :
    (∑ χ : DirichletCharacter ℂ d.p,
      d.D a χ * (starRingEnd ℂ) (d.D a χ)) =
      (d.N : ℂ) * ∑ i, (a i : ℂ) * (starRingEnd ℂ) (a i : ℂ) := by
  classical
  simp_rw [D, map_sum, Finset.sum_mul, Finset.mul_sum, map_mul]
  trans ∑ i : Fin d.L, ∑ χ : DirichletCharacter ℂ d.p, ∑ j : Fin d.L,
    (a i : ℂ) * χ (d.intervalResidue i) *
      ((starRingEnd ℂ) (a j : ℂ) * (starRingEnd ℂ) (χ (d.intervalResidue j)))
  · exact Finset.sum_comm
  trans ∑ i : Fin d.L, ∑ j : Fin d.L, ∑ χ : DirichletCharacter ℂ d.p,
    (a i : ℂ) * χ (d.intervalResidue i) *
      ((starRingEnd ℂ) (a j : ℂ) * (starRingEnd ℂ) (χ (d.intervalResidue j)))
  · apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  apply Finset.sum_congr rfl
  intro i _
  have hterm (j : Fin d.L) :
      (∑ χ : DirichletCharacter ℂ d.p,
        (a i : ℂ) * χ (d.intervalResidue i) *
          ((starRingEnd ℂ) (a j : ℂ) * (starRingEnd ℂ) (χ (d.intervalResidue j)))) =
        ((a i : ℂ) * (starRingEnd ℂ) (a j : ℂ)) *
          (if d.intervalResidue i = d.intervalResidue j then (d.N : ℂ) else 0) := by
    calc
      _ = ((a i : ℂ) * (starRingEnd ℂ) (a j : ℂ)) *
          ∑ χ : DirichletCharacter ℂ d.p,
            χ (d.intervalResidue i) * (starRingEnd ℂ) (χ (d.intervalResidue j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _
        ring
      _ = _ := by
        rw [sum_characters_mul_conj d (intervalResidue_isUnit d i)
          (intervalResidue_isUnit d j)]
  simp_rw [hterm]
  have hif (j : Fin d.L) : d.intervalResidue i = d.intervalResidue j ↔ i = j :=
    (intervalResidue_injective d).eq_iff
  simp_rw [hif]
  simp [mul_comm]

lemma weight_norm_le_one (a : Weight d.L) (i : Fin d.L) : ‖(a i : ℂ)‖ ≤ 1 := by
  exact mem_closedBall_zero_iff.mp (a i).property

lemma parseval (a : Weight d.L) :
    (∑ χ : DirichletCharacter ℂ d.p, ‖d.D a χ‖ ^ 2) =
      (d.N : ℝ) * ∑ i, ‖(a i : ℂ)‖ ^ 2 := by
  have h := congrArg Complex.re (parseval_complex d a)
  simpa [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, map_sum, map_mul] using h

lemma parseval_le (a : Weight d.L) :
    (∑ χ : DirichletCharacter ℂ d.p, ‖d.D a χ‖ ^ 2) ≤ (d.N : ℝ) * d.L := by
  rw [parseval]
  have hs : (∑ i : Fin d.L, ‖(a i : ℂ)‖ ^ 2) ≤ ∑ _i : Fin d.L, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    have hi := weight_norm_le_one d a i
    have hnonneg := norm_nonneg (a i : ℂ)
    nlinarith
  calc
    _ ≤ (d.N : ℝ) * ∑ _i : Fin d.L, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
    _ = (d.N : ℝ) * d.L := by simp

lemma D_norm_le (a : Weight d.L) (χ : DirichletCharacter ℂ d.p) :
    ‖d.D a χ‖ ≤ d.L := by
  rw [D]
  calc
    ‖∑ i, (a i : ℂ) * χ (d.intervalResidue i)‖ ≤
        ∑ i, ‖(a i : ℂ) * χ (d.intervalResidue i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖(a i : ℂ)‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_mul, character_interval_norm, mul_one]
    _ ≤ ∑ _i : Fin d.L, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact weight_norm_le_one d a i
    _ = d.L := by simp

lemma x_norm_le_one (a : Weight d.L) (χ : DirichletCharacter ℂ d.p) :
    ‖d.x a χ‖ ≤ 1 := by
  rw [x, norm_div, Complex.norm_natCast]
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  exact (div_le_one hL).mpr (D_norm_le d a χ)

lemma character_reconstruction (x : (ZMod d.p)ˣ) :
    (∑ χ : DirichletCharacter ℂ d.p, d.charCoefficient χ * χ (x : ZMod d.p)) =
      d.expP (d.h * (x : ZMod d.p)) := by
  classical
  unfold charCoefficient
  simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  trans ∑ r : (ZMod d.p)ˣ, ∑ χ : DirichletCharacter ℂ d.p,
    (d.N : ℂ)⁻¹ * ((d.expP (d.h * (r : ZMod d.p)) *
      (starRingEnd ℂ) (χ (r : ZMod d.p))) * χ (x : ZMod d.p))
  · exact Finset.sum_comm
  calc
    _ = (d.N : ℂ)⁻¹ * ∑ r : (ZMod d.p)ˣ,
        d.expP (d.h * (r : ZMod d.p)) *
          ∑ χ : DirichletCharacter ℂ d.p,
            χ (x : ZMod d.p) * (starRingEnd ℂ) (χ (r : ZMod d.p)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      ring
    _ = (d.N : ℂ)⁻¹ * ∑ r : (ZMod d.p)ˣ,
        d.expP (d.h * (r : ZMod d.p)) *
          (if (x : ZMod d.p) = (r : ZMod d.p) then (d.N : ℂ) else 0) := by
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      rw [sum_characters_mul_conj d x.isUnit r.isUnit]
    _ = d.expP (d.h * (x : ZMod d.p)) := by
      simp only [Units.val_inj, mul_ite, mul_zero]
      rw [Finset.sum_eq_single x]
      · simp only [ite_true]
        field_simp [N_cast_ne_zero d]
      · intro r _ hr
        simp [Ne.symm hr]
      · intro hx
        exact (hx (Finset.mem_univ x)).elim

lemma character_inversion {α : Type*} [Fintype α] (f : α → ℂ) (r : α → (ZMod d.p)ˣ) :
    (∑ χ : DirichletCharacter ℂ d.p, d.charCoefficient χ *
      ∑ t, f t * χ (r t : ZMod d.p)) =
      ∑ t, f t * d.expP (d.h * (r t : ZMod d.p)) := by
  classical
  simp_rw [Finset.mul_sum]
  trans ∑ t : α, ∑ χ : DirichletCharacter ℂ d.p,
    d.charCoefficient χ * (f t * χ (r t : ZMod d.p))
  · exact Finset.sum_comm
  apply Finset.sum_congr rfl
  intro t _
  calc
    _ = f t * ∑ χ : DirichletCharacter ℂ d.p,
        d.charCoefficient χ * χ (r t : ZMod d.p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      ring
    _ = _ := by rw [character_reconstruction]

/-- Ordered triples of interval indices, associated as `(i × j) × k`. -/
abbrev Triple := (Fin d.L × Fin d.L) × Fin d.L

/-- The product residue of an interval index, as a unit. -/
def intervalUnit (i : Fin d.L) : (ZMod d.p)ˣ := (intervalResidue_isUnit d i).unit

@[simp] lemma intervalUnit_coe (i : Fin d.L) :
    (intervalUnit d i : ZMod d.p) = d.intervalResidue i :=
  (intervalResidue_isUnit d i).unit_spec

/-- The product residue of an ordered triple, as a unit. -/
def tripleUnit (t : Triple d) : (ZMod d.p)ˣ :=
  intervalUnit d t.1.1 * intervalUnit d t.1.2 * intervalUnit d t.2

@[simp] lemma tripleUnit_coe (t : Triple d) :
    (tripleUnit d t : ZMod d.p) =
      d.intervalResidue t.1.1 * d.intervalResidue t.1.2 * d.intervalResidue t.2 := by
  simp [tripleUnit]

/-- Product of the three weights at an ordered triple. -/
def tripleWeight (u v w : Weight d.L) (t : Triple d) : ℂ :=
  (u t.1.1 : ℂ) * (v t.1.2 : ℂ) * (w t.2 : ℂ)

lemma sum_triple (f : Triple d → ℂ) :
    (∑ t, f t) = ∑ i, ∑ j, ∑ k, f ((i, j), k) := by
  rw [Fintype.sum_prod_type]
  exact Fintype.sum_prod_type _

lemma trilinearSum_eq_triple (u v w : Weight d.L) :
    d.trilinearSum u v w = ∑ t, tripleWeight d u v w t *
      d.expP (d.h * (tripleUnit d t : ZMod d.p)) := by
  rw [trilinearSum]
  let f : Triple d → ℂ := fun t ↦ tripleWeight d u v w t *
    d.expP (d.h * (tripleUnit d t : ZMod d.p))
  calc
    _ = ∑ i, ∑ j, ∑ k, f ((i, j), k) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      simp [f, tripleWeight, mul_assoc]
    _ = ∑ t, f t := (sum_triple d f).symm
    _ = _ := rfl

lemma D_mul_D_pair (u v : Weight d.L) (χ : DirichletCharacter ℂ d.p) :
    d.D u χ * d.D v χ = ∑ t : Fin d.L × Fin d.L,
      (u t.1 : ℂ) * (v t.2 : ℂ) *
        χ (intervalUnit d t.1 * intervalUnit d t.2 : (ZMod d.p)ˣ) := by
  rw [D, D, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul, Units.val_mul, intervalUnit_coe]
  ring

lemma D_mul_D_mul_D (u v w : Weight d.L) (χ : DirichletCharacter ℂ d.p) :
    d.D u χ * d.D v χ * d.D w χ = ∑ t, tripleWeight d u v w t *
      χ (tripleUnit d t : ZMod d.p) := by
  rw [D_mul_D_pair, D, Finset.sum_mul_sum]
  symm
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ij _
  apply Finset.sum_congr rfl
  intro k _
  simp only [tripleWeight, tripleUnit, map_mul, Units.val_mul, intervalUnit_coe]
  ring

/-- Lemma 2.2, character expansion (2.4). -/
theorem trilinear_character_expansion (u v w : Weight d.L) :
    d.trilinearSum u v w = ∑ χ : DirichletCharacter ℂ d.p,
      d.charCoefficient χ * d.D u χ * d.D v χ * d.D w χ := by
  calc
    _ = ∑ t, tripleWeight d u v w t *
        d.expP (d.h * (tripleUnit d t : ZMod d.p)) := trilinearSum_eq_triple d u v w
    _ = ∑ χ : DirichletCharacter ℂ d.p, d.charCoefficient χ *
        ∑ t, tripleWeight d u v w t * χ (tripleUnit d t : ZMod d.p) :=
      (character_inversion d (tripleWeight d u v w) (tripleUnit d)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro χ _
      calc
        _ = d.charCoefficient χ * (d.D u χ * d.D v χ * d.D w χ) := by
          rw [D_mul_D_mul_D]
        _ = _ := by ring

lemma parseval_units_complex (f : (ZMod d.p)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ d.p,
      (∑ r, f r * χ (r : ZMod d.p)) *
        (starRingEnd ℂ) (∑ r, f r * χ (r : ZMod d.p))) =
      (d.N : ℂ) * ∑ r, f r * (starRingEnd ℂ) (f r) := by
  classical
  simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, map_mul]
  trans ∑ r : (ZMod d.p)ˣ, ∑ χ : DirichletCharacter ℂ d.p, ∑ s : (ZMod d.p)ˣ,
    f r * χ (r : ZMod d.p) *
      ((starRingEnd ℂ) (f s) * (starRingEnd ℂ) (χ (s : ZMod d.p)))
  · exact Finset.sum_comm
  trans ∑ r : (ZMod d.p)ˣ, ∑ s : (ZMod d.p)ˣ, ∑ χ : DirichletCharacter ℂ d.p,
    f r * χ (r : ZMod d.p) *
      ((starRingEnd ℂ) (f s) * (starRingEnd ℂ) (χ (s : ZMod d.p)))
  · apply Finset.sum_congr rfl
    intro r _
    exact Finset.sum_comm
  apply Finset.sum_congr rfl
  intro r _
  have hterm (s : (ZMod d.p)ˣ) :
      (∑ χ : DirichletCharacter ℂ d.p,
        f r * χ (r : ZMod d.p) *
          ((starRingEnd ℂ) (f s) * (starRingEnd ℂ) (χ (s : ZMod d.p)))) =
        (f r * (starRingEnd ℂ) (f s)) *
          (if (r : ZMod d.p) = (s : ZMod d.p) then (d.N : ℂ) else 0) := by
    calc
      _ = (f r * (starRingEnd ℂ) (f s)) *
          ∑ χ : DirichletCharacter ℂ d.p,
            χ (r : ZMod d.p) * (starRingEnd ℂ) (χ (s : ZMod d.p)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _
        ring
      _ = _ := by rw [sum_characters_mul_conj d r.isUnit s.isUnit]
  simp_rw [hterm, Units.val_inj]
  simp [mul_comm]

lemma parseval_units (f : (ZMod d.p)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ d.p, ‖∑ r, f r * χ (r : ZMod d.p)‖ ^ 2) =
      (d.N : ℝ) * ∑ r, ‖f r‖ ^ 2 := by
  let F : DirichletCharacter ℂ d.p → ℂ := fun χ ↦ ∑ r, f r * χ (r : ZMod d.p)
  change (∑ χ, ‖F χ‖ ^ 2) = _
  have h := congrArg Complex.re (parseval_units_complex d f)
  change (∑ χ, F χ * (starRingEnd ℂ) (F χ)).re = _ at h
  simpa [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow,
    map_sum, map_mul] using h

lemma expP_norm (x : ZMod d.p) : ‖d.expP x‖ = 1 := by
  rw [expP, ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

/-- Number of ordered interval triples with a prescribed nonzero product residue. -/
def productCount (r : (ZMod d.p)ˣ) : ℕ :=
  (Finset.univ.filter fun t : Triple d ↦ tripleUnit d t = r).card

lemma sum_productCount : (∑ r, productCount d r) = d.L ^ 3 := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Triple d))) (t := (Finset.univ : Finset (ZMod d.p)ˣ))
    (f := tripleUnit d) (by intro; simp)
  simpa [productCount, pow_succ, mul_assoc] using h.symm

lemma sum_triple_fiber (F : (ZMod d.p)ˣ → ℂ) :
    (∑ t, F (tripleUnit d t)) = ∑ r, (productCount d r : ℂ) * F r := by
  classical
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Triple d)) (tripleUnit d)
    (fun t ↦ F (tripleUnit d t))]
  apply Finset.sum_congr rfl
  intro r _
  calc
    _ = ∑ i ∈ Finset.univ with tripleUnit d i = r, F r := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = _ := by simp [productCount, nsmul_eq_mul]

lemma common_character_trilinear (χ : DirichletCharacter ℂ d.p) :
    d.trilinearSum (characterWeight d χ) (characterWeight d χ) (characterWeight d χ) =
      ∑ r, ((productCount d r : ℂ) * d.expP (d.h * (r : ZMod d.p))) *
        χ (r : ZMod d.p) := by
  calc
    _ = ∑ t, χ (tripleUnit d t : ZMod d.p) *
        d.expP (d.h * (tripleUnit d t : ZMod d.p)) := by
      rw [trilinearSum_eq_triple]
      apply Finset.sum_congr rfl
      intro t _
      simp only [tripleWeight, characterWeight_apply, tripleUnit_coe, map_mul]
    _ = ∑ r, (productCount d r : ℂ) *
        (χ (r : ZMod d.p) * d.expP (d.h * (r : ZMod d.p))) :=
      sum_triple_fiber d (fun r ↦ χ (r : ZMod d.p) * d.expP (d.h * (r : ZMod d.p)))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      ring

lemma common_character_parseval :
    (∑ χ : DirichletCharacter ℂ d.p,
      ‖d.trilinearSum (characterWeight d χ) (characterWeight d χ)
        (characterWeight d χ)‖ ^ 2) =
      (d.N : ℝ) * ∑ r, (productCount d r : ℝ) ^ 2 := by
  let f : (ZMod d.p)ˣ → ℂ := fun r ↦
    (productCount d r : ℂ) * d.expP (d.h * (r : ZMod d.p))
  calc
    _ = ∑ χ : DirichletCharacter ℂ d.p, ‖∑ r, f r * χ (r : ZMod d.p)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [common_character_trilinear]
    _ = (d.N : ℝ) * ∑ r, ‖f r‖ ^ 2 := parseval_units d f
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      simp [f, norm_mul, expP_norm]

lemma productCount_cauchy :
    (d.L : ℝ) ^ 6 ≤ (d.N : ℝ) * ∑ r, (productCount d r : ℝ) ^ 2 := by
  classical
  have hsumNat := sum_productCount d
  have hsum : (∑ r, (productCount d r : ℝ)) = (d.L : ℝ) ^ 3 := by
    exact_mod_cast hsumNat
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod d.p)ˣ)
    (fun _ ↦ (1 : ℝ)) (fun r ↦ (productCount d r : ℝ))
  calc
    (d.L : ℝ) ^ 6 = ((d.L : ℝ) ^ 3) ^ 2 := by ring
    _ = (∑ r, (productCount d r : ℝ)) ^ 2 := by rw [hsum]
    _ ≤ (d.N : ℝ) * ∑ r, (productCount d r : ℝ) ^ 2 := by
      simpa [Fintype.card_units, ZMod.card, N, mul_comm] using hcs

lemma sum_common_character_norm_sq_lower :
    (d.L : ℝ) ^ 6 ≤ ∑ χ : DirichletCharacter ℂ d.p,
      ‖d.trilinearSum (characterWeight d χ) (characterWeight d χ)
        (characterWeight d χ)‖ ^ 2 := by
  rw [common_character_parseval]
  exact productCount_cauchy d

lemma card_dirichletCharacters : Fintype.card (DirichletCharacter ℂ d.p) = d.N := by
  rw [← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, ← N_eq_totient]

/-- The finite common-character witness behind Proposition 1.3. -/
theorem common_character_witness :
    ∃ χ : DirichletCharacter ℂ d.p, (d.L : ℝ) ^ 6 ≤
      (d.N : ℝ) * ‖d.trilinearSum (characterWeight d χ) (characterWeight d χ)
        (characterWeight d χ)‖ ^ 2 := by
  classical
  letI : Nonempty (DirichletCharacter ℂ d.p) := ⟨1⟩
  have hscaled : (∑ _χ : DirichletCharacter ℂ d.p, (d.L : ℝ) ^ 6) ≤
      ∑ χ : DirichletCharacter ℂ d.p, (d.N : ℝ) *
        ‖d.trilinearSum (characterWeight d χ) (characterWeight d χ)
          (characterWeight d χ)‖ ^ 2 := by
    calc
      _ = (d.N : ℝ) * (d.L : ℝ) ^ 6 := by simp [card_dirichletCharacters]
      _ ≤ (d.N : ℝ) * ∑ χ : DirichletCharacter ℂ d.p,
          ‖d.trilinearSum (characterWeight d χ) (characterWeight d χ)
            (characterWeight d χ)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_common_character_norm_sq_lower d)
          (Nat.cast_nonneg _)
      _ = _ := by rw [Finset.mul_sum]
  obtain ⟨χ, _, hχ⟩ := Finset.exists_le_of_sum_le
    (s := (Finset.univ : Finset (DirichletCharacter ℂ d.p)))
    (f := fun _ ↦ (d.L : ℝ) ^ 6)
    (g := fun χ ↦ (d.N : ℝ) *
      ‖d.trilinearSum (characterWeight d χ) (characterWeight d χ)
        (characterWeight d χ)‖ ^ 2)
    Finset.univ_nonempty hscaled
  exact ⟨χ, hχ⟩

lemma Q0_nonneg : 0 ≤ d.Q0 := by
  exact div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg _)

lemma Q0_sq : d.Q0 ^ 2 = (d.L : ℝ) ^ 6 / (d.N : ℝ) := by
  rw [Q0, div_pow, Real.sq_sqrt (by exact_mod_cast (N_pos d).le)]
  ring

theorem common_character_Q0_witness :
    ∃ χ : DirichletCharacter ℂ d.p, d.Q0 ≤
      ‖d.trilinearSum (characterWeight d χ) (characterWeight d χ)
        (characterWeight d χ)‖ := by
  obtain ⟨χ, hχ⟩ := common_character_witness d
  refine ⟨χ, (sq_le_sq₀ (Q0_nonneg d) (norm_nonneg _)).mp ?_⟩
  rw [Q0_sq]
  have hN : (0 : ℝ) < d.N := by exact_mod_cast N_pos d
  apply (div_le_iff₀ hN).mpr
  simpa [mul_comm] using hχ

/-- Proposition 1.3, the exact finite lower bound for the compact maximum. -/
theorem Q_lower_bound : d.Q0 ≤ d.Q := by
  obtain ⟨χ, hχ⟩ := common_character_Q0_witness d
  exact hχ.trans (norm_trilinearSum_le_Q d _ _ _)

lemma norm_sub_circle_conj_sq (z w : ℂ) (ζ : Circle) (hw : ‖w‖ = 1) :
    ‖z - (ζ : ℂ) * (starRingEnd ℂ) w‖ ^ 2 =
      ‖z‖ ^ 2 + 1 - 2 * ((starRingEnd ℂ) (ζ : ℂ) * (z * w)).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  have hnorm : Complex.normSq ((ζ : ℂ) * (starRingEnd ℂ) w) = 1 := by
    simp [Complex.normSq_eq_norm_sq, norm_mul, hw]
  rw [hnorm, Complex.normSq_eq_norm_sq]
  congr 2
  simp only [map_mul, map_star, starRingEnd_apply, star_star]
  ring

lemma phaseDistance_eq (a : Weight d.L) (χ : DirichletCharacter ℂ d.p) (ζ : Circle) :
    d.phaseDistance a χ ζ =
      (d.L : ℝ)⁻¹ * (∑ i, ‖(a i : ℂ)‖ ^ 2) + 1 -
        2 * ((starRingEnd ℂ) (ζ : ℂ) * d.x a χ).re := by
  rw [phaseDistance]
  simp_rw [norm_sub_circle_conj_sq _ _ _ (character_interval_norm d χ _)]
  have hcross :
      (∑ i, ((starRingEnd ℂ) (ζ : ℂ) *
        ((a i : ℂ) * χ (d.intervalResidue i))).re) =
        ((starRingEnd ℂ) (ζ : ℂ) * d.D a χ).re := by
    rw [D, Finset.mul_sum, Complex.re_sum]
  have hcross2 :
      (∑ i, 2 * ((starRingEnd ℂ) (ζ : ℂ) *
        ((a i : ℂ) * χ (d.intervalResidue i))).re) =
        2 * ((starRingEnd ℂ) (ζ : ℂ) * d.D a χ).re := by
    rw [← Finset.mul_sum, hcross]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hcross2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    smul_eq_mul, mul_one]
  rw [x]
  have hL : (d.L : ℂ) ≠ 0 := by exact_mod_cast d.hL.ne'
  have hLr : (d.L : ℝ) ≠ 0 := by exact_mod_cast d.hL.ne'
  have hdiv : (starRingEnd ℂ) (ζ : ℂ) * (d.D a χ / (d.L : ℂ)) =
      ((starRingEnd ℂ) (ζ : ℂ) * d.D a χ) / (d.L : ℂ) := by ring
  rw [hdiv, Complex.div_re]
  -- Clear the real and complex normalisations separately, then ring.
  simp only [Complex.normSq_natCast, Complex.natCast_re, Complex.natCast_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  field_simp
  ring

lemma circle_conj_mul_re_le_norm (ζ : Circle) (z : ℂ) :
    ((starRingEnd ℂ) (ζ : ℂ) * z).re ≤ ‖z‖ := by
  calc
    _ ≤ ‖(starRingEnd ℂ) (ζ : ℂ) * z‖ := Complex.re_le_norm _
    _ = ‖z‖ := by simp

lemma optimalPhase_spec (z : ℂ) :
    (starRingEnd ℂ) ((Circle.exp z.arg : Circle) : ℂ) * z = (‖z‖ : ℂ) := by
  let ζ : Circle := Circle.exp z.arg
  have hz : (‖z‖ : ℂ) * (ζ : ℂ) = z := by
    dsimp [ζ]
    exact Complex.norm_mul_exp_arg_mul_I z
  have hζ : (starRingEnd ℂ) (ζ : ℂ) * (ζ : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    norm_num
  change (starRingEnd ℂ) (ζ : ℂ) * z = (‖z‖ : ℂ)
  calc
    _ = (starRingEnd ℂ) (ζ : ℂ) * ((‖z‖ : ℂ) * (ζ : ℂ)) := by rw [hz]
    _ = (‖z‖ : ℂ) * ((starRingEnd ℂ) (ζ : ℂ) * (ζ : ℂ)) := by ring
    _ = _ := by rw [hζ, mul_one]

/-- Equation (3.13): the exact minimum over the independent unit phase. -/
theorem phaseMin_eq (a : Weight d.L) (χ : DirichletCharacter ℂ d.p) :
    d.phaseMin a χ =
      (d.L : ℝ)⁻¹ * (∑ i, ‖(a i : ℂ)‖ ^ 2) + 1 - 2 * ‖d.x a χ‖ := by
  rw [phaseMin]
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨Circle.exp (d.x a χ).arg, ?_⟩
    rw [phaseDistance_eq, optimalPhase_spec]
    simp
  · rintro y ⟨ζ, rfl⟩
    rw [phaseDistance_eq]
    have h := circle_conj_mul_re_le_norm ζ (d.x a χ)
    linarith

theorem phaseMin_attained (a : Weight d.L) (χ : DirichletCharacter ℂ d.p) :
    ∃ ζ : Circle, d.phaseDistance a χ ζ = d.phaseMin a χ := by
  refine ⟨Circle.exp (d.x a χ).arg, ?_⟩
  rw [phaseDistance_eq, phaseMin_eq, optimalPhase_spec]
  simp

theorem phaseMin_of_x_eq_zero (a : Weight d.L) (χ : DirichletCharacter ℂ d.p)
    (hx : d.x a χ = 0) :
    d.phaseMin a χ = (d.L : ℝ)⁻¹ * (∑ i, ‖(a i : ℂ)‖ ^ 2) + 1 := by
  rw [phaseMin_eq, hx, norm_zero]
  ring

/-- The three legs have separately attained phases; no common phase is imposed. -/
theorem phaseMin_attained_triple (u v w : Weight d.L) (χ : DirichletCharacter ℂ d.p) :
    ∃ ζu ζv ζw : Circle,
      d.phaseDistance u χ ζu = d.phaseMin u χ ∧
      d.phaseDistance v χ ζv = d.phaseMin v χ ∧
      d.phaseDistance w χ ζw = d.phaseMin w χ := by
  obtain ⟨ζu, hu⟩ := phaseMin_attained d u χ
  obtain ⟨ζv, hv⟩ := phaseMin_attained d v χ
  obtain ⟨ζw, hw⟩ := phaseMin_attained d w χ
  exact ⟨ζu, ζv, ζw, hu, hv, hw⟩

end Character

lemma Q0_pos (d : Data) : 0 < d.Q0 := by
  have hN : (0 : ℝ) < d.N := by exact_mod_cast Character.N_pos d
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  dsimp [Q0]
  positivity

end Data
end
end SATG
