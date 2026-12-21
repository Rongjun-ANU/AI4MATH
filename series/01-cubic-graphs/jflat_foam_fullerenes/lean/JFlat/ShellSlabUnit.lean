/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellSlabHeight

/-! A product cylinder acts as a unit at a collared boundary. Distance is
measured from the chosen end, so one argument handles both ends. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
noncomputable section
open Set Topology
open JFlat.PL (Space Plane atLevel xy)
open JFlat.Disk.Spherical.Fixed (Components atom transfer transfer_at)
open JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
open Sweep
open scoped Classical
variable {S Z T U : Set Space} {P : Prescribed.Diagram} {W : Set Plane}
  {A B : Representative P W} {K : Type} [Field K]


namespace Scene
variable {x : Space} {b : Bool} {r : ℝ} {L : Set Plane}

def depth (b : Bool) (x : Space) := if b then 1 - PL.up x else PL.up x

def near (b : Bool) := half (if b then 1 else 0)
def far (b : Bool) := near (!b)

theorem between (b : Bool) (x : Space) : x ∈ slab ↔ depth b x ∈ Icc (0:ℝ) 1 := by
  change PL.up x ∈ Icc (0:ℝ) 1 ↔ _
  cases b <;> simp [depth]
  constructor <;> rintro ⟨a,d⟩ <;> constructor <;> linarith

theorem near_depth (b : Bool) (x : Space) :
    depth b (near b x) = depth b x / 2 := by
  cases b <;> simp [depth,near,high]
  ring

theorem far_depth (b : Bool) (x : Space) :
    depth b (far b x) = (1 + depth b x) / 2 := by
  cases b <;> simp [depth,near,far,high]
  ring

theorem near_xy (b : Bool) (x : Space) : xy (near b x) = xy x := rfl
theorem far_xy (b : Bool) (x : Space) : xy (far b x) = xy x := rfl

def bandAt (L : Set Plane) := {x ∈ slab | xy x ∈ L}

def Collar (b : Bool) (r : ℝ) (S : Set Space) (L : Set Plane) :=
  ∀ x ∈ slab, depth b x ≤ r → (x ∈ S ↔ xy x ∈ L)

def joinAt (b : Bool) (S T : Set Space) := near b '' S ∪ far b '' T

theorem join_hi (s : S ⊆ slab) (k : 1/2 < depth b x) :
    x ∈ joinAt b S T ↔ (far b).symm x ∈ T := by
  have e : x ∉ near b '' S := by
    rintro ⟨y,p,rfl⟩
    rw [near_depth] at k
    linarith [((between b y).mp (s p)).2]
  simp only [joinAt,mem_union,e,false_or]
  constructor
  · rintro ⟨y,g,rfl⟩
    rwa [Homeomorph.symm_apply_apply]
  · exact fun v => ⟨_,v,(far b).apply_symm_apply _⟩

theorem Collar.expand (c : Collar b r S L) (s : S ⊆ slab) :
    Collar b ((1+r)/2) (joinAt b (bandAt L) S) L := by
  intro x m k
  have e := (between b _).mp m
  constructor
  · rintro (⟨y,p,rfl⟩|⟨y,p,rfl⟩)
    · exact p.2
    rw [far_depth] at k
    exact (c y (s p) (by linarith)).mp p
  · intro h
    rcases le_total (depth b x) (1/2) with i|i
    · have u := near_depth b ((near b).symm x)
      rw [Homeomorph.apply_symm_apply] at u
      refine .inl ⟨(near b).symm x,⟨(between b _).mpr ⟨by linarith [e.1],by linarith⟩,?_⟩,
        (near b).apply_symm_apply _⟩
      rwa [← near_xy b,Homeomorph.apply_symm_apply]
    · have u := far_depth b ((far b).symm x)
      rw [Homeomorph.apply_symm_apply] at u
      refine .inr ⟨(far b).symm x,(c _ ((between b _).mpr
        ⟨by linarith,by linarith [e.2]⟩) (by linarith)).mpr ?_,(far b).apply_symm_apply _⟩
      rwa [← far_xy b,Homeomorph.apply_symm_apply]

def expand (a : 0 < r) (d : r ≤ 1) : Height where
  f h := min ((1+r)*h/(2*r)) ((1+h)/2)
  cont := by fun_prop
  inc := by
    intro x y h
    dsimp
    apply lt_min
    · exact lt_of_le_of_lt (min_le_left _ _)
        (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h (by linarith)) (by linarith))
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  lo := by simp
  hi := by
    rw [min_eq_right]
    · norm_num
    rw [le_div_iff₀ (by linarith)]
    nlinarith

def mirror (h : Height) : Height where
  f x := 1 - h.f (1-x)
  cont := continuous_const.sub (h.cont.comp (continuous_const.sub continuous_id))
  inc := fun _ _ k => sub_lt_sub_left (h.inc (sub_lt_sub_left k 1)) 1
  lo := by simp [h.hi]
  hi := by simp [h.lo]

def grow (b : Bool) (a : 0 < r) (d : r ≤ 1) : Height :=
  if b then mirror (expand a d) else expand a d

theorem far_end (a : 0 < r) (d : r ≤ 1) (h : r ≤ depth b x) :
    (expand a d).f (depth b x) = (1+depth b x)/2 := by
  dsimp [expand]
  rw [min_eq_right]
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem grow_depth (b : Bool) (a : 0 < r) (d : r ≤ 1) (m : x ∈ slab) :
    depth b ((grow b a d).motion.lift 1 x) = (expand a d).f (depth b x) := by
  rw [Height.end_at _ m]
  cases b <;> simp [depth,grow,mirror,PL.up,atLevel]

theorem grow_xy (b : Bool) (a : 0 < r) (d : r ≤ 1) (m : x ∈ slab) :
    xy ((grow b a d).motion.lift 1 x) = xy x := by rw [Height.end_at _ m]; rfl

theorem grow_at (a : 0 < r) (d : r ≤ 1) (m : x ∈ slab) (h : r ≤ depth b x) :
    (grow b a d).motion.lift 1 x = far b x := by
  have u := (grow_depth b a d m).trans ((far_end a d h).trans (far_depth b x).symm)
  have eq : PL.up ((grow b a d).motion.lift 1 x) = PL.up (far b x) := by
    cases b <;> simpa [depth] using u
  have l := (grow_xy b a d m).trans (far_xy b x).symm
  exact Prod.ext (congrArg (fun p : Plane => p.1) l) (Prod.ext (congrArg (fun p : Plane => p.2) l) eq)

theorem Collar.unit (c : Collar b r S L) (s : S ⊆ slab) (a : 0 < r) (d : r ≤ 1) :
    (grow b a d).motion.lift 1 '' S = joinAt b (bandAt L) S := by
  let f := (grow b a d).motion.lift 1
  have t : joinAt b (bandAt L) S ⊆ slab := by
    have e : bandAt L ⊆ slab := fun _ m => m.1
    cases b
    · exact paste_slab e s
    · rw [joinAt,union_comm]
      exact paste_slab s e
  ext y
  obtain ⟨x,rfl⟩ := f.surjective y
  change f x ∈ f '' S ↔ _
  rw [f.injective.mem_set_image]
  by_cases m : x ∈ slab
  · rcases le_or_gt (depth b x) r with p|p
    · have u : f x ∈ slab := (grow b a d).motion.lift_slab 1 ▸ mem_image_of_mem f m
      have h : depth b (f x) ≤ (1+r)/2 := by
        rw [show depth b (f x) = _ from grow_depth b a d m]
        exact (min_le_right _ _).trans (by linarith)
      rw [c _ m p,c.expand s _ u h,grow_xy b a d m]
    · change x ∈ S ↔ (grow b a d).motion.lift 1 x ∈ _
      rw [grow_at a d m p.le]
      have h : 1/2 < depth b (far b x) := by rw [far_depth]; linarith
      rw [join_hi (S:=bandAt L) (fun _ e => e.1) h,Homeomorph.symm_apply_apply]
  · refine iff_of_false (fun e => m (s e)) (fun e => m ?_)
    have u := t e
    rwa [show f x = x from (grow b a d).motion.lift_out _ m] at u

end Scene

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
