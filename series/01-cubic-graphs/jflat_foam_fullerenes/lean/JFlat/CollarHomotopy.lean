/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RetainedDisk

/-! Compress the product collar vertically. The homotopy preserves
each closed two-color surface, even at the final time. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Body
noncomputable section
open Set Topology Rays Radial Roots
variable {w : Web} {V : View w} (D : Body V)

def squeeze (t : ℝ) (x : XYZ) :=
  PL.atLevel (PL.xy x) ((1-t) * PL.up x + t * min (PL.up x) D.height)

theorem continuous_squeeze : Continuous (fun p : ℝ × XYZ => D.squeeze p.1 p.2) := by
  unfold squeeze PL.atLevel PL.xy PL.up
  fun_prop

theorem squeeze_zero (x : XYZ) : D.squeeze 0 x = x := by
  simp [squeeze,PL.xy,PL.up,PL.atLevel]

theorem stationary (t : ℝ) {x : XYZ} (h : PL.up x ≤ D.height) : D.squeeze t x = x := by
  unfold squeeze
  rw [min_eq_left h,show (1-t) * PL.up x + t * PL.up x = PL.up x by ring]
  rfl

theorem end_map {x : XYZ} (h : x ∈ D.support) :
    D.squeeze 1 x = PL.axis D.height 1 (Crush.squash D.height x) := by
  change _ = PL.atLevel (PL.xy x) (D.height + 1 * Crush.level D.height (PL.up x))
  rcases le_total (PL.up x) D.height with m|m
  · rw [D.stationary _ m,Crush.low m,one_mul,add_sub_cancel]
    rfl
  · rw [Crush.mid m (by linarith [(D.limits _ h).2]),squeeze,min_eq_right m]
    simp

variable (a : D.Collared) {t : ℝ} {c : Paint} (f : D.Color c) (k : ℕ)
include a

theorem regular_squeeze (lo : 0 ≤ t) (hi : t < 1) {x : XYZ} (hx : x ∈ D.regular) :
    ∃ m : D.squeeze t x ∈ D.regular, atom hx = atom m := by
  rcases le_or_gt (PL.up x) D.height with u|u
  · rw [D.stationary _ u]
    exact ⟨hx,rfl⟩
  have bot : D.height < PL.up (D.squeeze t x) := by
    change D.height < (1-t) * PL.up x + t * min (PL.up x) D.height
    rw [min_eq_right u.le]
    nlinarith
  have top : PL.up (D.squeeze t x) ≤ D.height + 1 := by
    change (1-t) * PL.up x + t * min (PL.up x) D.height ≤ D.height + 1
    rw [min_eq_right u.le]
    nlinarith [(D.limits _ (D.subset hx)).2]
  have p := (a (PL.xy x) _ u (D.limits _ (D.subset hx)).2).mp hx
  have v : D.squeeze t x ∈ D.regular := (a (PL.xy x) _ bot top).mpr p
  obtain ⟨_,e⟩ := D.vertical a hx u
  obtain ⟨_,q⟩ := D.vertical a v bot
  exact ⟨v,e.trans q.symm⟩

theorem preserves (lo : 0 ≤ t) (hi : t < 1) :
    MapsTo (D.squeeze t) (D.retained f k) (D.retained f k) := by
  let _ := D.finite
  have co : Continuous (D.squeeze t) := D.continuous_squeeze.comp
    (continuous_const.prodMk continuous_id)
  rw [retained,← closure_chosen]
  refine closure_minimal ?_ (isClosed_closure.preimage co)
  rintro x ⟨m,n⟩
  obtain ⟨v,e⟩ := D.regular_squeeze a lo hi m
  exact subset_closure (show D.squeeze t x ∈ chosen f.val k from ⟨v,by rwa [← e]⟩)

theorem preserves_closed (ht : t ∈ Icc (0:ℝ) 1) :
    MapsTo (D.squeeze t) (D.retained f k) (D.retained f k) := by
  intro x m
  have co : Continuous (fun r => D.squeeze r x) :=
    D.continuous_squeeze.comp (continuous_id.prodMk continuous_const)
  have s : Ico (0:ℝ) 1 ⊆ (fun r => D.squeeze r x) ⁻¹' D.retained f k :=
    fun _ h => D.preserves a f k h.1 h.2 m
  rw [← closure_Ico zero_ne_one] at ht
  exact closure_minimal s ((D.retained_closed f k).preimage co) ht

theorem retract :
    D.squeeze 1 '' D.retained f k = D.retained f k ∩ {x | PL.up x ≤ D.height} := by
  apply Subset.antisymm
  · rintro _ ⟨x,m,rfl⟩
    exact ⟨D.preserves_closed a f k ⟨zero_le_one,le_rfl⟩ m,by
      simp [squeeze,PL.atLevel,PL.up]⟩
  · rintro x ⟨m,h⟩
    exact ⟨x,m,D.stationary _ h⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Body
