import ParityTunneling.ComponentSizes
import ParityTunneling.TubeCounts
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Closed forms for both counts and the relative imbalance of the two actual
five-fold quotient components. -/
namespace ParityTunneling.FiveFoldQuotient
open Tait.Nanotube Tait.Nanotube.Connectivity
open ParityTunneling.TubeCounts

noncomputable def sectorTotal (k : Nat) (h : 2≤k) : Nat :=
  Nat.card (SectorAt k h (lowResidue k)) + Nat.card (SectorAt k h (highResidue k))

theorem total_labels (k : Nat) (hk : 5≤k) :
    closed 5 (k-1) FiveFold.majorityRed = 2*(sectorTotal k (by omega) : Int) := by
  let a := lowResidue k
  let b := highResidue k
  have ne : a ≠ b := by intro e; have := congrArg Fin.val e; change k%2=k%2+2 at this; omega
  have split (xs : List Code) (each : ∀ x ∈ xs, residue x=a ∨ residue x=b) :
      xs.length = (xs.filter (fun x => residue x == a)).length +
        (xs.filter (fun x => residue x == b)).length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have tail := ih (fun y hy => each y (by simp [hy]))
      rcases each x (by simp) with h|h <;> simp [h,ne,Ne.symm ne] <;> omega
  let xs := closedCodes 5 (k-1) FiveFold.majorityRed
  have eq := split xs (fun x hx => alternatives k hk
    (Quotient.mk (orbitSetoid _) ⟨x,(end_spec.mp hx).1⟩))
  change xs.length = FiveFold.labelledResidueCount (k-1) a + FiveFold.labelledResidueCount (k-1) b at eq
  rw [two_labels_per_orbit (k:=k) (by omega),two_labels_per_orbit (k:=k) (by omega)] at eq
  unfold sectorTotal
  rw [sector_card,sector_card]
  change (xs.length : Int) = _
  dsimp only [a,b] at eq
  omega

private noncomputable def f := Real.sqrt 5
noncomputable def unsignedRate := 14+6*f
noncomputable def differenceRate := 6+2*f

private theorem sqf : f^2=5 := Real.sq_sqrt (by norm_num)
private theorem f_bounds : 2 < f ∧ f < 5/2 := by
  have zero : 0≤f := Real.sqrt_nonneg _
  constructor <;> nlinarith [sqf]

private theorem roots_formula (u : Nat → ℝ) (h j r s A B : ℝ)
    (hr : r^2=h*r+j) (hs : s^2=h*s+j)
    (zero : u 0=A+B) (one : u 1=A*r+B*s)
    (rec : ∀ n, u (n+2) = h*u (n+1)+j*u n) (n : Nat) :
    u n=A*r^n+B*s^n := by
  suffices both : ∀ m, u m=A*r^m+B*s^m ∧ u (m+1)=A*r^(m+1)+B*s^(m+1) from (both n).1
  intro m
  induction m with
  | zero => simpa using And.intro zero one
  | succ m ih =>
    refine ⟨ih.2,?_⟩
    rw [rec,ih.2,ih.1,pow_add r m 2,pow_add s m 2,hr,hs,pow_succ,pow_succ s]
    ring

private def tubeIndex (odd : Bool) (t : Nat) := (if odd then 3 else 2) + 2*t
private noncomputable def a (odd : Bool) : ℝ := if odd then 40+16*f else 10+2*f
private noncomputable def b (odd : Bool) : ℝ := if odd then 40-16*f else 10-2*f
private noncomputable def c (odd : Bool) : ℝ := if odd then -20-8*f else 5+3*f
private noncomputable def d (odd : Bool) : ℝ := if odd then -20+8*f else 5-3*f

private theorem actual_unsigned (odd : Bool) (t : Nat) :
    (closed 5 (tubeIndex odd t-1) FiveFold.majorityRed : ℝ) =
      a odd * unsignedRate^t + b odd * (14-6*f)^t := by
  let u (n : Nat) : ℝ := (closed 5 (tubeIndex odd n-1) FiveFold.majorityRed : ℝ)
  apply roots_formula u 28 (-16) unsignedRate (14-6*f)
  · unfold unsignedRate; nlinarith [sqf]
  · nlinarith [sqf]
  · obtain ⟨e,h⟩ := Prod.mk.inj five_initial
    obtain ⟨o,_⟩ := Prod.mk.inj h
    cases odd <;> simp [u,tubeIndex,a,b,e,o] <;> ring
  · obtain ⟨_,h⟩ := Prod.mk.inj five_initial
    obtain ⟨_,h⟩ := Prod.mk.inj h
    obtain ⟨e,o⟩ := Prod.mk.inj h
    cases odd
    · change (closed 5 3 FiveFold.majorityRed : ℝ) = (10+2*f)*(14+6*f)+(10-2*f)*(14-6*f)
      rw [e]
      push_cast
      nlinarith only [sqf]
    · change (closed 5 4 FiveFold.majorityRed : ℝ) = (40+16*f)*(14+6*f)+(40-16*f)*(14-6*f)
      rw [o]
      push_cast
      nlinarith only [sqf]
  · intro n
    have ex : tubeIndex odd (n+2)-1 = tubeIndex odd n-1+4 := by cases odd <;> simp [tubeIndex] <;> omega
    have ey : tubeIndex odd (n+1)-1 = tubeIndex odd n-1+2 := by cases odd <;> simp [tubeIndex] <;> omega
    simp only [u,ex,ey]
    have h := congrArg (Int.cast (R:=ℝ)) (five_recurrence (tubeIndex odd n-1))
    push_cast at h
    linarith only [h]

private theorem actual_signed (odd : Bool) (t : Nat) :
    (FiveFold.closedDifference (tubeIndex odd t) : ℝ) =
      c odd * (-differenceRate)^t + d odd * (-6+2*f)^t := by
  let u (n : Nat) : ℝ := (FiveFold.closedDifference (tubeIndex odd n) : ℝ)
  apply roots_formula u (-12) (-16) (-differenceRate) (-6+2*f)
  · unfold differenceRate; nlinarith [sqf]
  · nlinarith [sqf]
  · obtain ⟨e,h⟩ := Prod.mk.inj FiveFold.difference_bases
    obtain ⟨o,_⟩ := Prod.mk.inj h
    cases odd <;> simp [u,tubeIndex,c,d,e,o] <;> ring
  · obtain ⟨_,h⟩ := Prod.mk.inj FiveFold.difference_bases
    obtain ⟨_,h⟩ := Prod.mk.inj h
    obtain ⟨e,o⟩ := Prod.mk.inj h
    cases odd <;> simp [u,tubeIndex,differenceRate,c,d,e,o] <;> nlinarith [sqf]
  · intro n
    have ex : tubeIndex odd (n+2) = tubeIndex odd n+4 := by cases odd <;> simp [tubeIndex] <;> omega
    have ey : tubeIndex odd (n+1) = tubeIndex odd n+2 := by cases odd <;> simp [tubeIndex] <;> omega
    have hk : 2≤tubeIndex odd n := by cases odd <;> simp [tubeIndex] <;> omega
    simp only [u,ex,ey]
    have h := congrArg (Int.cast (R:=ℝ)) (FiveFold.difference_recurrence hk)
    push_cast at h
    linarith only [h]

theorem rate_separation : 0<differenceRate ∧ differenceRate<unsignedRate := by
  unfold differenceRate unsignedRate
  constructor <;> linarith [f_bounds.1]

theorem population_lower (k : Nat) (hk : 5≤k) :
    5*unsignedRate^((k-2)/2) ≤ (sectorTotal k (by omega) : ℝ) := by
  let odd := k%2==1
  let t := (k-2)/2
  have key : tubeIndex odd t=k := by
    dsimp [tubeIndex,odd,t]; split <;> rename_i h <;> simp_all <;> omega
  have hr := rate_separation.1.trans rate_separation.2
  have hs : 0≤14-6*f := by nlinarith [sqf,f_bounds.1]
  have ua : 10≤a odd := by cases odd <;> simp [a] <;> linarith [f_bounds.1]
  have ub : 0≤b odd := by cases odd <;> simp [b] <;> linarith [f_bounds.2]
  have en := actual_unsigned odd t
  have total : (closed 5 (k-1) FiveFold.majorityRed : ℝ)=2*(sectorTotal k (by omega) : ℝ) := by
    exact_mod_cast total_labels k hk
  rw [key,total] at en
  change 5*unsignedRate^t ≤ _
  linarith [mul_le_mul_of_nonneg_right ua (pow_nonneg hr.le t),mul_nonneg ub (pow_nonneg hs t)]

theorem largest_population_lower (k : Nat) (hk : 5≤k) :
    (5/2:ℝ)*unsignedRate^((k-2)/2) ≤
      (max (Nat.card (SectorAt k (by omega) (lowResidue k)))
        (Nat.card (SectorAt k (by omega) (highResidue k))) : Nat) := by
  have h := population_lower k hk
  unfold sectorTotal at h
  rw [Nat.cast_add] at h
  rw [Nat.cast_max]
  linarith [le_max_left (Nat.card (SectorAt k (by omega) (lowResidue k)) : ℝ)
    (Nat.card (SectorAt k (by omega) (highResidue k)) : ℝ),le_max_right
    (Nat.card (SectorAt k (by omega) (lowResidue k)) : ℝ) (Nat.card (SectorAt k (by omega) (highResidue k)) : ℝ)]

/-- An explicit bound at the exact exponential rate of Theorem 4.2,
where the exponent counts two-belt additions beyond the initial caps. -/
theorem relative_equipartition (k : Nat) (hk : 5≤k) :
    |(FiveFold.closedDifference k : ℝ)| / (sectorTotal k (by omega) : ℝ) ≤
      20*(differenceRate/unsignedRate)^((k-2)/2) := by
  let odd := k%2==1
  let t := (k-2)/2
  have key : tubeIndex odd t = k := by
    dsimp [tubeIndex,odd,t]
    split <;> rename_i h <;> simp_all <;> omega
  have hq := rate_separation.1
  have hr := hq.trans rate_separation.2
  have lower := population_lower k hk
  have pos : 0 < (sectorTotal k (by omega) : ℝ) :=
    lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos hr t)) lower
  have absS : |(-6+2*f)| ≤ differenceRate := by
    rw [abs_le]; unfold differenceRate; constructor <;> linarith [f_bounds.1]
  have coeff : |c odd|+|d odd| ≤ 100 := by
    cases odd
    · change |5+3*f|+|5-3*f| ≤ 100
      rw [abs_of_nonneg (by linarith [f_bounds.1] : 0≤5+3*f),
        abs_of_nonpos (by linarith [f_bounds.1] : 5-3*f≤0)]
      linarith [f_bounds.2]
    · change |(-20-8*f)|+|(-20+8*f)| ≤ 100
      rw [abs_of_nonpos (by linarith [f_bounds.1] : -20-8*f≤0),
        abs_of_nonpos (by linarith [f_bounds.2] : -20+8*f≤0)]
      linarith
  have h := actual_signed odd t
  rw [key] at h
  have upper : |(FiveFold.closedDifference k : ℝ)| ≤ 100*differenceRate^t := by
    rw [h]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_neg,abs_of_pos hq]
    have low := pow_le_pow_left₀ (abs_nonneg _) absS t
    nlinarith only [mul_le_mul_of_nonneg_left low (abs_nonneg (d odd)),
      mul_le_mul_of_nonneg_right coeff (pow_nonneg hq.le t)]
  change _ ≤ 20*(differenceRate/unsignedRate)^t
  rw [div_pow,mul_div_assoc',div_le_div_iff₀ pos (pow_pos hr t)]
  nlinarith only [mul_le_mul_of_nonneg_right upper (pow_nonneg hr.le t),
    mul_le_mul_of_nonneg_left lower (mul_nonneg (by norm_num : (0:ℝ)≤20) (pow_nonneg hq.le t))]

end ParityTunneling.FiveFoldQuotient
