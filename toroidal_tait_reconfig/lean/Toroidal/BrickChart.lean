import Toroidal.PhysicalTiles
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace Toroidal.BrickChart
open Set Metric FlatHexagons PhysicalTiles Topology
noncomputable section
private def evens : Set ℝ := range (fun i : ℤ => 2*(i:ℝ))
private theorem occupied : evens.Nonempty := ⟨_,⟨0,rfl⟩⟩

private def wave (x : ℝ) := 1-2*infDist x evens

private theorem wave_at (x : ℝ) (i : ℤ) (h : |x-2*i|≤1) : wave x = 1-2*|x-2*i| := by
  unfold wave
  congr 2
  apply le_antisymm
  · simpa [Real.dist_eq] using (infDist_le_dist_of_mem (x:=x) (show 2*(i:ℝ)∈evens from ⟨i,rfl⟩))
  · apply (le_infDist occupied).2
    rintro _ ⟨j,rfl⟩
    rw [Real.dist_eq]
    rcases lt_trichotomy j i with lt|rfl|gt
    · have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
      rw [abs_le] at h
      exact (show |x-2*i|≤1 by rw [abs_le]; exact h).trans (by linarith [le_abs_self (x-2*j)])
    · rfl
    · have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
      have := abs_le.mp h
      exact h.trans (by linarith [neg_le_abs (x-2*j)])

private theorem nearest (x : ℝ) : ∃ i : ℤ, |x-2*i|≤1 := by
  refine ⟨⌊(x+1)/2⌋,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith [Int.floor_le ((x+1)/2),Int.lt_floor_add_one ((x+1)/2)]

private theorem bound (x : ℝ) : |wave x|≤1 := by
  obtain ⟨i,hi⟩ := nearest x
  rw [wave_at x i hi,abs_le]; constructor <;> linarith [abs_nonneg (x-2*i)]

private theorem lip (x y : ℝ) : |wave x-wave y|≤2*|x-y| := by
  have e := (lipschitz_infDist_pt evens).dist_le_mul x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at e
  rw [abs_le] at e ⊢
  dsimp [wave]; constructor <;> linarith

private theorem wave_period (x : ℝ) (k : ℤ) : wave (x+2*k)=wave x := by
  obtain ⟨i,hi⟩ := nearest x
  have e : x+2*k-2*((i+k:ℤ):ℝ)=x-2*i := by push_cast; ring
  rw [wave_at x i hi,wave_at _ (i+k) (e ▸ hi),e]

private theorem wave_one (x : ℝ) : wave (x+1)= -wave x := by
  obtain ⟨i,hi⟩ := nearest x
  rw [wave_at x i hi]
  by_cases h : x≤2*i
  · have b := abs_le.mp hi
    have n : 0≤x+1-2*i := by linarith
    rw [wave_at _ i (abs_le.mpr ⟨by linarith,by linarith⟩),abs_of_nonneg n,abs_of_nonpos (by linarith : x-2*i≤0)]
    ring
  · have b := abs_le.mp hi
    have eq : x+1-2*((i+1:ℤ):ℝ)=x-2*i-1 := by push_cast; ring
    rw [wave_at _ (i+1) (by rw [eq,abs_le]; constructor <;> linarith),eq,
      abs_of_nonpos (by linarith : x-2*i-1≤0),abs_of_nonneg (by linarith : 0≤x-2*i)]
    ring

private theorem wave_int (x : ℝ) (j : ℤ) : wave x*wave (j:ℝ)=wave (x+j) := by
  have zero : wave 0=1 := by rw [wave_at 0 0 (by norm_num)]; norm_num
  obtain ⟨k,rfl|rfl⟩ := Int.even_or_odd' j
  · push_cast; rw [wave_period,← zero_add (2*(k:ℝ)),wave_period,zero,mul_one]
  · push_cast; rw [wave_one,← add_assoc,wave_one,wave_period]
    rw [← zero_add (2*(k:ℝ)),wave_period,zero]; ring

private def level (u y : ℝ) := y+wave u*wave (y-1/2)/6
private theorem cont_wave : Continuous wave := continuous_const.sub (continuous_const.mul (continuous_infDist_pt _))
private theorem cont_level : Continuous (fun p : Plane => level p.1 p.2) := by
  exact continuous_snd.add (((cont_wave.comp continuous_fst).mul (cont_wave.comp (continuous_snd.sub continuous_const))).div_const 6)

private theorem increasing (u : ℝ) : StrictMono (level u) := by
  intro s t h
  have ab : |wave u*(wave (s-1/2)-wave (t-1/2))|≤ 2*(t-s) := by
    rw [abs_mul]
    have diff := lip (s-1/2) (t-1/2)
    rw [sub_sub_sub_cancel_right,abs_of_nonpos (sub_nonpos.mpr h.le)] at diff
    calc _ ≤ 1*|wave (s-1/2)-wave (t-1/2)| := mul_le_mul_of_nonneg_right (bound _) (abs_nonneg _)
         _ ≤ 2*(t-s) := by linarith
  unfold level
  linarith [le_abs_self (wave u*(wave (s-1/2)-wave (t-1/2)))]

private def bend (p : Plane) : Plane := (p.1,level p.1 p.2)

private theorem small (u v : ℝ) : |wave u*wave (v-1/2)| ≤ 1 := by
  rw [abs_mul]
  calc _ ≤ 1*(1:ℝ) := mul_le_mul (bound u) (bound _) (abs_nonneg _) zero_le_one
       _ = 1 := one_mul _

private theorem brackets (u y : ℝ) : y∈Icc (level u (y-1)) (level u (y+1)) := by
  have a := (abs_le.mp (small u (y-1))).2
  have b := (abs_le.mp (small u (y+1))).1
  constructor <;> unfold level <;> linarith only [a,b]

private theorem level_onto (u y : ℝ) : ∃ x, level u x=y := by
  have cont : Continuous (level u) := by
    unfold level
    exact continuous_id.add (((continuous_const (y := wave u)).mul
      (cont_wave.comp (continuous_id.sub (continuous_const (y := (1/2:ℝ)))))).div_const 6)
  have mem : y ∈ (level u) '' Icc (y-1) (y+1) :=
    intermediate_value_Icc (f := level u) (by linarith) cont.continuousOn (brackets u y)
  obtain ⟨x,_,hx⟩ := mem
  exact ⟨x,hx⟩

private theorem onto : Function.Surjective bend := by
  rintro ⟨u,y⟩
  obtain ⟨x,hx⟩ := level_onto u y
  exact ⟨(u,x),Prod.ext rfl hx⟩

private theorem anti : AntilipschitzWith 3 bend := by
  apply AntilipschitzWith.of_le_mul_dist
  rintro ⟨u,s⟩ ⟨v,t⟩
  let m := max |u-v| |level u s-level v t|
  have h₁ : |u-v|≤m := le_max_left _ _
  have h₂ : |level u s-level v t|≤m := le_max_right _ _
  have nonneg : 0≤m := (abs_nonneg _).trans h₁
  have diff : |wave u*wave (s-1/2)-wave v*wave (t-1/2)| ≤ 2*|u-v|+2*|s-t| := by
    rw [show wave u*wave (s-1/2)-wave v*wave (t-1/2) =
      (wave u-wave v)*wave (s-1/2)+wave v*(wave (s-1/2)-wave (t-1/2)) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    have a := mul_le_mul (lip u v) (bound (s-1/2)) (abs_nonneg _) (by positivity)
    have b := mul_le_mul (bound v) (lip (s-1/2) (t-1/2)) (abs_nonneg _) (by norm_num)
    rw [sub_sub_sub_cancel_right] at b
    linarith
  have abs' : |s-t| ≤ m + |wave u*wave (s-1/2)-wave v*wave (t-1/2)| / 6 := by
    apply (abs_le.mpr ?_)
    have lohi := abs_le.mp h₂
    unfold level at lohi
    constructor <;> linarith [le_abs_self (wave u*wave (s-1/2)-wave v*wave (t-1/2)),
      neg_le_abs (wave u*wave (s-1/2)-wave v*wave (t-1/2))]
  change max |u-v| |s-t| ≤ (3:ℝ)*m
  rw [max_le_iff]; constructor <;> linarith

/-- A single plane homeomorphism takes the brick-wall rectangles back to the
original honeycomb hexagons. -/
def unbrick : Plane ≃ₜ Plane :=
  (anti.isEmbedding (continuous_fst.prodMk cont_level)).toHomeomorphOfSurjective onto |>.trans
    { toFun := fun p => ((p.1+p.2)/2,p.2)
      invFun := fun p => (2*p.1-p.2,p.2)
      left_inv := fun p => by ext <;> dsimp <;> ring
      right_inv := fun p => by ext <;> dsimp <;> ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

def brick (z : Grid) : Set Plane := {p | |p.1-(2*z.1-z.2)|≤1 ∧ |p.2-z.2|≤1/2}

theorem maps_brick (z : Grid) (p : Plane) : unbrick p ∈ hex z ↔ p∈brick z := by
  let u := p.1
  let j : ℝ := z.2
  let x := u-(2*z.1-j)
  have formula : unbrick p = ((u+level u p.2)/2,level u p.2) := rfl
  rw [formula]
  have coords (v : ℝ) : ((u+v)/2,v) ∈ hex z ↔ |x|≤1 ∧
      (j-(2-|x|)/3 ≤ v ∧ v ≤ j+(2-|x|)/3) := by
    simp only [hex,Set.mem_ofPred_eq,abs_le]
    dsimp only [x,j]
    rcases le_total 0 (u-(2*z.1-z.2)) with pos|neg
    · rw [abs_of_nonneg pos]; constructor <;> intro hh <;> repeat' apply And.intro
      all_goals linarith
    · rw [abs_of_nonpos neg]; constructor <;> intro hh <;> repeat' apply And.intro
      all_goals linarith
  change _ ↔ |x|≤1 ∧ |p.2-j|≤1/2
  rw [coords]
  by_cases h : |x|≤1
  · have h₀ : wave (u+j)=1-2*|x| := by
      have e : u+j-2*z.1=x := by dsimp only [x]; ring
      rw [wave_at _ z.1 (by rw [e]; exact h),e]
    have high : level u (j+1/2)=j+(2-|x|)/3 := by
      unfold level; rw [add_sub_cancel_right,wave_int u z.2,h₀]; ring
    have low : level u (j-1/2)=j-(2-|x|)/3 := by
      have eq : j-1/2-1/2=j-1 := by ring
      have neg : wave (j-1) = -wave j := by
        have w := wave_one (j-1); rw [sub_add_cancel] at w; linarith
      unfold level; rw [eq,neg,mul_neg,wave_int u z.2,h₀]; ring
    rw [← low,← high,(increasing _).le_iff_le,(increasing _).le_iff_le]
    simp only [abs_le]
    constructor <;> rintro ⟨s,h₁,h₂⟩ <;> exact ⟨s,by linarith,by linarith⟩
  · simp [h]

end
end Toroidal.BrickChart
