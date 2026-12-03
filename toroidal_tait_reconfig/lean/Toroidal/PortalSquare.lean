import Toroidal.BrickChart
import Mathlib.Topology.Homotopy.Basic

/-! A square chart with a prescribed top interval. The lower edge keeps its
affine parameter. The left and right edges absorb any shoulders on the top
edge, including when either shoulder has length zero. -/
namespace Toroidal.PortalSquare
open Set Topology
noncomputable section
abbrev I := unitInterval
abbrev Square := I × I

def Inside (p : Square) : Prop := 0<p.1.val ∧ p.1.val<1 ∧ 0<p.2.val ∧ p.2.val<1

private def ramp (y : ℝ) := max 0 (2*y-1)
private def lo (a y : ℝ) := a*ramp y
private def hi (b y : ℝ) := 1-(1-b)*ramp y
def mix (l r x : ℝ) := l+(r-l)*x

private theorem ramp_bounds (y : I) : 0≤ramp y ∧ ramp y≤1 :=
  ⟨le_max_left _ _,max_le zero_le_one (by linarith [y.property.2])⟩

private def limit (length x : ℝ) := if 0<length then min 1 (x/length) else 1
private theorem limit_bounds (s : I) {x : ℝ} (hx : 0≤x) : 0≤limit s x ∧ limit s x≤1 := by
  unfold limit; split_ifs with h
  · exact ⟨le_min zero_le_one (div_nonneg hx h.le),min_le_left _ _⟩
  · exact ⟨zero_le_one,le_rfl⟩

private theorem le_limit {s : I} {x d : ℝ} (hx : 0≤x) (hd : d≤1) :
    d≤limit s x ↔ s.val*d≤x := by
  unfold limit; split_ifs with h
  · simp [le_min_iff,hd,le_div_iff₀ h,mul_comm]
  · have z : s.val=0 := le_antisymm (le_of_not_gt h) s.property.1
    simp [z,hd,hx]

private def flip (b : I) : I := ⟨1-b.val,by constructor <;> linarith [b.property.1,b.property.2]⟩
private def roof (a b : I) (x : ℝ) := (1+min (limit a x) (limit (flip b) (1-x)))/2
private theorem roof_bounds (a b x : I) : 0<roof a b x ∧ roof a b x≤1 := by
  obtain ⟨ha,ha'⟩ := limit_bounds a x.property.1
  obtain ⟨hb,_⟩ := limit_bounds (flip b) (sub_nonneg.mpr x.property.2)
  have low := le_min ha hb
  have high := (min_le_left (limit a x.val) (limit (flip b) (1-x.val))).trans ha'
  unfold roof; constructor <;> linarith

/-- The sloping shoulders and the horizontal portal bound exactly the same slices. -/
private theorem slice (a b x y : I) :
    y.val≤roof a b x ↔ lo a y≤x.val ∧ x.val≤hi b y := by
  have hl := limit_bounds a x.property.1
  have hr := limit_bounds (flip b) (sub_nonneg.mpr x.property.2)
  have test : ramp y≤min (limit a x) (limit (flip b) (1-x.val)) ↔ lo a y≤x.val ∧ x.val≤hi b y := by
    rw [le_min_iff,le_limit x.property.1 (ramp_bounds y).2,le_limit (sub_nonneg.mpr x.property.2) (ramp_bounds y).2]
    unfold lo hi flip; dsimp only; constructor <;> rintro ⟨h,k⟩ <;> exact ⟨h,by linarith⟩
  rw [←test,roof,ramp,max_le_iff]
  constructor
  · intro h; exact ⟨le_min hl.1 hr.1,by linarith⟩
  · rintro ⟨_,h⟩; linarith

private theorem span {a b : I} (ab : a<b) (y : I) : 0≤lo a y ∧ lo a y<hi b y ∧ hi b y≤1 := by
  obtain ⟨l,h⟩ := ramp_bounds y
  have l₁ := mul_le_mul_of_nonneg_left h a.property.1
  have l₂ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr b.property.2)
  have lt : a.val<b.val := ab
  unfold lo hi; refine ⟨mul_nonneg a.property.1 l,by linarith,?_⟩
  linarith [mul_nonneg (sub_nonneg.mpr b.property.2) l]

private def xpos (a b : I) (ab : a<b) (x y : I) : I :=
  let l := lo a y
  let r := hi b y
  have h := span ab y
  have pos : 0≤r-l := sub_nonneg.mpr h.2.1.le
  ⟨mix l r x,by
    have low := mul_nonneg pos x.property.1
    have high := mul_le_mul_of_nonneg_left x.property.2 pos
    change 0≤l+(r-l)*x.val ∧ l+(r-l)*x.val≤1
    dsimp only [l,r] at *; constructor <;> linarith [h.1,h.2.2]⟩

theorem mix_strict {l r : ℝ} (w : l<r) (x : I) (h₀ : 0<x.val) (h₁ : x.val<1) :
    l<mix l r x ∧ mix l r x<r := by
  have lo := mul_pos (sub_pos.mpr w) h₀
  have hi := mul_lt_mul_of_pos_left h₁ (sub_pos.mpr w)
  unfold mix; constructor <;> linarith

private def stretch (a b : I) (ab : a<b) (p : Square) : Square :=
  let x := xpos a b ab p.1 p.2
  have h := span ab p.2
  have bounds : lo a p.2≤x.val ∧ x.val≤hi b p.2 := by
    dsimp [x,xpos,mix]
    have pos := sub_nonneg.mpr h.2.1.le
    constructor <;> linarith [mul_nonneg pos p.1.property.1,mul_le_mul_of_nonneg_left p.1.property.2 pos]
  have ok := (slice a b x p.2).2 bounds
  ⟨x,⟨p.2.val/roof a b x,div_nonneg p.2.property.1 (roof_bounds a b x).1.le,
    (div_le_one (roof_bounds a b x).1).2 ok⟩⟩

private theorem continuous_limit (s : I) : Continuous (limit s) := by
  change Continuous (fun x => if 0<s.val then min 1 (x/s.val) else 1)
  by_cases h : 0<s.val <;> simp only [h,ite_true,ite_false] <;> fun_prop
private theorem continuous_roof (a b : I) : Continuous (roof a b) := by
  exact (continuous_const.add ((continuous_limit a).min
    ((continuous_limit (flip b)).comp (continuous_const.sub continuous_id)))).div_const 2

private theorem continuous_stretch (a b : I) (ab : a<b) : Continuous (stretch a b ab) := by
  have cx : Continuous (fun p : Square => xpos a b ab p.1 p.2) := by
    apply Continuous.subtype_mk
    unfold mix lo hi ramp; fun_prop
  apply Continuous.prodMk cx
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_snd).div
    ((continuous_roof a b).comp (continuous_subtype_val.comp cx)) (fun p => (roof_bounds a b _).1.ne')

private theorem bijective {a b : I} (ab : a<b) : Function.Bijective (stretch a b ab) := by
  constructor
  · rintro ⟨s,y⟩ ⟨t,z⟩ h
    have hx := congrArg (fun q : Square => q.1.val) h
    have hy := congrArg (fun q : Square => q.2.val) h
    change y.val/roof a b (xpos a b ab s y)=z.val/roof a b (xpos a b ab t z) at hy
    change (xpos a b ab s y).val=(xpos a b ab t z).val at hx
    rw [hx] at hy
    have yz : y=z := Subtype.ext ((div_left_inj₀ (roof_bounds a b _).1.ne').mp hy)
    subst z
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    change lo a y+(hi b y-lo a y)*s.val=lo a y+(hi b y-lo a y)*t.val at hx
    exact mul_left_cancel₀ (sub_pos.mpr (span ab y).2.1).ne' (add_left_cancel hx)
  · rintro ⟨x,w⟩
    let h := roof a b x
    have hb := roof_bounds a b x
    let y : I := ⟨w.val*h,mul_nonneg w.property.1 hb.1.le,
      (mul_le_mul_of_nonneg_right w.property.2 hb.1.le).trans (by simpa [h] using hb.2)⟩
    have below : y.val≤roof a b x := by
      change w.val*h≤h; simpa using mul_le_mul_of_nonneg_right w.property.2 hb.1.le
    obtain ⟨l,r⟩ := (slice a b x y).1 below
    have wid := sub_pos.mpr (span ab y).2.1
    let t : I := ⟨(x.val-lo a y)/(hi b y-lo a y),div_nonneg (sub_nonneg.mpr l) wid.le,
      (div_le_one wid).2 (by linarith)⟩
    have xt : xpos a b ab t y=x := by
      apply Subtype.ext
      change lo a y+(hi b y-lo a y)*((x.val-lo a y)/(hi b y-lo a y))=x.val
      field_simp; ring
    refine ⟨(t,y),Prod.ext xt (Subtype.ext ?_)⟩
    change y.val/roof a b (xpos a b ab t y)=w.val
    rw [xt]; exact mul_div_cancel_right₀ _ hb.1.ne'

/-- Reparametrize the whole closed square with the specified top portal. -/
def chart (a b : I) (ab : a<b) : Square ≃ₜ Square :=
  (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨continuous_stretch a b ab,(continuous_stretch a b ab).isClosedMap,bijective ab⟩).homeomorph _

theorem bottom (a b : I) (ab : a<b) (s : I) : chart a b ab (s,0)=(s,0) := by
  apply Prod.ext <;> apply Subtype.ext
  · change mix (lo a 0) (hi b 0) s=s.val; simp [mix,lo,hi,ramp]
  · change 0/_=(0:ℝ); simp

theorem top (a b : I) (ab : a<b) (s : I) :
    (chart a b ab (s,1)).1.val=mix a b s ∧ (chart a b ab (s,1)).2=1 := by
  have l : lo a 1=a.val := by norm_num [lo,ramp]
  have r : hi b 1=b.val := by norm_num [hi,ramp]
  let x := xpos a b ab s 1
  have ex : x.val=mix a b s := by change mix (lo a 1) (hi b 1) s=mix a b s; rw [l,r]
  have width : 0≤b.val-a.val := sub_nonneg.mpr ab.le
  have left : a.val≤x.val := by rw [ex]; unfold mix; linarith [mul_nonneg width s.property.1]
  have right : x.val≤b.val := by rw [ex]; unfold mix; linarith [mul_le_mul_of_nonneg_left s.property.2 width]
  have full := (slice a b x 1).2 (by change lo a 1≤x.val ∧ x.val≤hi b 1; rw [l,r]; exact ⟨left,right⟩)
  have one : roof a b x=1 := le_antisymm (roof_bounds a b x).2 full
  refine ⟨ex,Subtype.ext ?_⟩; change (1:ℝ)/roof a b x=1; rw [one,div_one]

/-- The portal reparametrization takes an interior point to an interior
point, including when a portal endpoint coincides with a corner. -/
theorem chart_inside (a b : I) (ab : a<b) (p : Square) (hp : Inside p) : Inside (chart a b ab p) := by
  obtain ⟨x,y⟩ := p
  obtain ⟨xz,xo,yz,yo⟩ := hp
  let X := xpos a b ab x y
  have bounds := span ab y
  have strict : lo a y<X.val ∧ X.val<hi b y := mix_strict bounds.2.1 x xz xo
  let d := 2*y.val-1
  have dlt : d<1 := by dsimp [d]; linarith
  have dr : d≤ramp y := le_max_right _ _
  have l (s : I) (z : ℝ) (less : s.val*ramp y<z) : d<limit s z := by
    unfold limit; split_ifs with pos
    · exact lt_min dlt ((lt_div_iff₀ pos).2 ((mul_le_mul_of_nonneg_right dr s.property.1).trans_lt (by simpa [mul_comm] using less)))
    · exact dlt
  have left := l a X.val strict.1
  have right := l (flip b) (1-X.val) (by
    change (1-b.val)*ramp y<1-X.val
    have h : X.val<1-(1-b.val)*ramp y := strict.2
    linarith)
  have small : y.val<roof a b X := by
    have z := lt_min left right; change 2*y.val-1<_ at z; unfold roof; linarith
  change 0<X.val ∧ X.val<1 ∧ 0<y.val/roof a b X ∧ y.val/roof a b X<1
  exact ⟨bounds.1.trans_lt strict.1,strict.2.trans_le bounds.2.2,div_pos yz (roof_bounds a b X).1,
    (div_lt_one (roof_bounds a b X).1).2 small⟩

end
end Toroidal.PortalSquare
