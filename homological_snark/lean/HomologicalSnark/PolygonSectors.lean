import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Logic.Equiv.Fin.Rotate

/-! A quotient description of a disk by a cyclic family of sectors.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open Set Topology
open scoped Real unitInterval
noncomputable section
namespace HomologicalSnark.Singular.PolygonSectors

abbrev disk := Metric.closedBall (0 : ℂ) 1
abbrev interiorDisk := Metric.ball (0 : ℂ) 1

variable {n : ℕ}

private def angle (i : Fin n) (t : I) := π - ((i.val : ℝ) + t) / n * (2 * π)

def point (i : Fin n) (r t : I) : ℂ := (r : ℝ) • ((Circle.exp (angle i t)) : ℂ)

theorem norm_point (i : Fin n) (r t : I) : ‖point i r t‖ = r := by
  simp [point, abs_of_nonneg r.property.1]

theorem continuous_point (i : Fin n) : Continuous fun p : I × I => point i p.1 p.2 := by
  unfold point angle
  fun_prop

theorem point_next (i : Fin n) (r : I) :
    point i r 1 = point (finRotate n i) r 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨i,h⟩ := i
    by_cases lt : i < n
    · rw [finRotate_of_lt lt]
      simp [point,angle]
    · have eq : i = n := by omega
      subst i
      rw [finRotate_last']
      have ang : angle (Fin.last n) 1 = angle (0 : Fin (n+1)) 0 - 2 * π := by
        simp [angle]
        positivity
      change point (Fin.last n) r 1 = point (0 : Fin (n+1)) r 0
      rw [point,point,ang,Circle.exp_sub_two_pi]

def sector (i : Fin n) (r t : I) : disk :=
  ⟨point i r t, by simpa [Metric.mem_closedBall,norm_point] using r.property.2⟩

theorem continuous_sector (i : Fin n) : Continuous fun p : I × I => sector i p.1 p.2 :=
  (continuous_point i).subtype_mk _

theorem sector_surj (hn : 0 < n) (z : disk) : ∃ (i : Fin n) (r t : I), sector i r t = z := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let x := (π - z.val.arg) / (2 * π) * n
  have h : 0 ≤ x := mul_nonneg
    (div_nonneg (sub_nonneg.mpr (Complex.arg_le_pi _)) Real.two_pi_pos.le) hn'.le
  have lt : x < (n : ℝ) := by
    apply mul_lt_of_lt_one_left hn'
    rw [div_lt_one Real.two_pi_pos]
    linarith [Complex.neg_pi_lt_arg z.val]
  let i : Fin n := ⟨⌊x⌋₊,Nat.floor_lt h |>.mpr lt⟩
  let t : I := ⟨x - i.val,sub_nonneg.mpr (Nat.floor_le h),
    (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one x)).le⟩
  let r : I := ⟨‖z.val‖,norm_nonneg _, by simpa only [Metric.mem_closedBall,dist_zero_right] using z.property⟩
  have ang : angle i t = z.val.arg := by
    unfold angle
    rw [show ((i.val : ℝ) + t) = x by change _ + (x - _) = _; ring]
    unfold x
    rw [mul_div_cancel_right₀ _ hn'.ne',div_mul_cancel₀ _ Real.two_pi_pos.ne']
    ring
  refine ⟨i,r,t,Subtype.ext ?_⟩
  change point i r t = z.val
  rw [point,ang,Complex.real_smul]
  exact Complex.norm_mul_exp_arg_mul_I _

private theorem angle_range (i : Fin n) {t : I} (ht : (t : ℝ) < 1) :
    angle i t ∈ Ioc (-π) π := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast i.pos
  have h : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have lo : 0 ≤ (i.val : ℝ) + t := add_nonneg (Nat.cast_nonneg _) t.property.1
  have hi := (div_lt_one hn).mpr (show (i.val : ℝ) + t < n by linarith)
  unfold angle
  exact ⟨by linarith [mul_lt_of_lt_one_left Real.two_pi_pos hi],
    sub_le_self _ (mul_nonneg (div_nonneg lo hn.le) Real.two_pi_pos.le)⟩

private theorem unique {i j : Fin n} {r t u : I} (hr : r ≠ 0)
    (ht : (t : ℝ) < 1) (hu : (u : ℝ) < 1) (eq : point i r t = point j r u) :
    i = j ∧ t = u := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  have e : Circle.exp (angle i t) = Circle.exp (angle j u) :=
    Circle.coe_injective (smul_right_injective ℂ (unitInterval.coe_ne_zero.mpr hr) eq)
  have a := Circle.exp_injOn_Ioc (show π - -π ≤ 2 * π by linarith)
    (angle_range i ht) (angle_range j hu) e
  have b : (i.val : ℝ) + t = j.val + u :=
    (div_left_inj₀ hn).mp (mul_right_cancel₀ Real.two_pi_pos.ne' (sub_right_injective a))
  have fl (k : Fin n) (s : I) (hs : (s : ℝ) < 1) :
      ⌊(k.val : ℝ) + s⌋₊ = k.val :=
    (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) s.property.1)).mpr
      ⟨le_add_of_nonneg_right s.property.1,add_lt_add_right hs _⟩
  have ij := Fin.ext ((fl i t ht).symm.trans ((congrArg Nat.floor b).trans (fl j u hu)))
  subst j
  exact ⟨rfl,Subtype.ext (add_left_cancel b)⟩

variable {Y : Type} [TopologicalSpace Y]

/-- Continuous sector maps determine a map on the closed disk, even when the
outer boundary of the disk is not mapped injectively. -/
theorem descend (hn : 0 < n) (f : Fin n → I → I → Y)
    (cont : ∀ i, Continuous fun p : I × I => f i p.1 p.2)
    (center : ∀ i t, f i 0 t = f i 0 0)
    (seam : ∀ i r, f i r 1 = f (finRotate n i) r 0) :
    ∃ g : C(disk,Y), ∀ i r t, g (sector i r t) = f i r t := by
  let p : C(Fin n × I × I,disk) :=
    ⟨fun z => sector z.1 z.2.1 z.2.2,continuous_prod_of_discrete_left.mpr continuous_sector⟩
  have q : IsQuotientMap p := p.continuous.isClosedMap.isQuotientMap p.continuous fun z => by
    obtain ⟨i,r,t,h⟩ := sector_surj hn z
    exact ⟨(i,r,t),h⟩
  let h : C(Fin n × I × I,Y) :=
    ⟨fun z => f z.1 z.2.1 z.2.2,continuous_prod_of_discrete_left.mpr cont⟩
  have zero (i j : Fin n) : f i 0 0 = f j 0 0 := by
    cases n with
    | zero => exact i.elim0
    | succ n =>
      have at0 (k : Fin (n+1)) : f k 0 0 = f 0 0 0 := by
        induction k using Fin.induction with
        | zero => rfl
        | succ k ih =>
          have rot : finRotate (n+1) k.castSucc = k.succ := finRotate_of_lt k.isLt
          rw [← rot,← seam,center,ih]
      exact (at0 i).trans (at0 j).symm
  have norm (i : Fin n) (r t : I) :
      ∃ (j : Fin n) (u : I), (u : ℝ) < 1 ∧ point i r t = point j r u ∧ f i r t = f j r u := by
    rcases t.property.2.eq_or_lt with ht|ht
    · have eq : t = 1 := Subtype.ext ht
      subst t
      exact ⟨_,0,zero_lt_one,point_next i r,seam i r⟩
    · exact ⟨i,t,ht,rfl,rfl⟩
  have fac : Function.FactorsThrough h p := by
    rintro ⟨i,r,t⟩ ⟨j,s,u⟩ eq
    change f i r t = f j s u
    have e : point i r t = point j s u := congrArg Subtype.val eq
    have rs : r = s := Subtype.ext (by simpa only [norm_point] using congrArg Norm.norm e)
    subst s
    by_cases hr : r = 0
    · subst r
      rw [center,center j,zero i j]
    obtain ⟨k,v,hv,ek,fk⟩ := norm i r t
    obtain ⟨l,w,hw,el,fl⟩ := norm j r u
    obtain ⟨rfl,rfl⟩ := unique hr hv hw (ek.symm.trans (e.trans el))
    exact fk.trans fl.symm
  exact ⟨q.lift h fac, fun i r t => ContinuousMap.congr_fun (q.lift_comp h fac) (i,r,t)⟩

end HomologicalSnark.Singular.PolygonSectors
