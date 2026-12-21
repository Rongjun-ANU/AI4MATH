/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellSlabTop

/-! An increasing change of height fixing both ends is isotopic to the
identity. Compactness of the square gives continuity of all inverses. -/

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

structure Height where
  f : ℝ → ℝ
  cont : Continuous f
  inc : StrictMono f
  lo : f 0 = 0
  hi : f 1 = 1

namespace Height
variable (g : Height)

def line (t : Time) (x : ℝ) := (1-t.val)*x + t.val*g.f x

theorem ends (t : Time) : g.line t 0 = 0 ∧ g.line t 1 = 1 := by
  simp [line,g.lo,g.hi]

theorem rises (t : Time) : StrictMono (g.line t) := by
  intro x y k
  unfold line
  rcases eq_or_lt_of_le t.property.1 with e|e
  · simp [← e,k]
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left k.le (sub_nonneg.mpr t.property.2))
    (mul_lt_mul_of_pos_left (g.inc k) e)

def level (t x : Time) : Time :=
  ⟨g.line t x.val,(g.ends t).1.symm.le.trans ((g.rises t).monotone x.2.1),
    ((g.rises t).monotone x.2.2).trans (g.ends t).2.le⟩

theorem onto (t : Time) : Function.Surjective (g.level t) := by
  intro x
  have c : Continuous (g.line t) := by
    unfold line
    exact (continuous_const.mul continuous_id).add (continuous_const.mul g.cont)
  obtain ⟨y,m,k⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 from zero_le_one)
    c.continuousOn (show x.val ∈ Icc (g.line t 0) (g.line t 1) by rw [(g.ends t).1,(g.ends t).2]; exact x.2)
  exact ⟨⟨y,m⟩,Subtype.ext k⟩

def square : Time × Time ≃ₜ Time × Time := by
  let f : Time × Time → Time × Time := fun p => (p.1,g.level p.1 p.2)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩ h
      obtain rfl : a = c := congrArg Prod.fst h
      have r : g.level a b = g.level a d := congrArg Prod.snd h
      exact Prod.ext rfl (Subtype.ext ((g.rises a).injective (congrArg Subtype.val r)))
    · rintro ⟨a,b⟩
      obtain ⟨x,rfl⟩ := g.onto a b
      exact ⟨(a,x),rfl⟩
  apply Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
  change Continuous f
  have h := g.cont
  unfold f level line
  fun_prop

def back (t x : Time) := (g.square.symm (t,x)).2

theorem undo (t x : Time) : g.back t (g.level t x) = x :=
  congrArg Prod.snd (g.square.symm_apply_apply (t,x))

theorem redo (t x : Time) : g.level t (g.back t x) = x := by
  obtain ⟨y,rfl⟩ := g.onto t x
  rw [g.undo]

def replace (f : Time → Time) (x : slab) : slab :=
  ⟨atLevel (xy x.val) (f ⟨PL.up x.val,x.2⟩).val,(f ⟨PL.up x.val,x.2⟩).2⟩

theorem rev (f k : Time → Time) (h : Function.LeftInverse k f) :
    Function.LeftInverse (replace k) (replace f) := by
  intro x
  apply Subtype.ext
  change atLevel (xy x.val) (k (f ⟨PL.up x.val,x.2⟩)).val = x.val
  rw [h _]
  rfl

theorem joint {f : Time → Time → Time} (a : Continuous (fun p : Time × Time => f p.1 p.2)) :
    Continuous (fun p : Time × slab => replace (f p.1) p.2) := by
  have l : Continuous (fun p : Time × slab => (p.1, (⟨PL.up p.2.val,p.2.2⟩ : Time))) := by
    unfold PL.up; fun_prop
  have k := continuous_subtype_val.comp (a.comp l)
  have b : Continuous (fun p : Time × slab => (f p.1 ⟨PL.up p.2.val,p.2.2⟩).val) := k
  unfold replace atLevel xy
  fun_prop

def motion : Isotopy where
  stage t := ⟨⟨replace (g.level t),replace (g.back t),rev _ _ (g.undo t),rev _ _ (g.redo t)⟩,
    (joint (f:=g.level) (continuous_snd.comp g.square.continuous)).comp (continuous_const.prodMk continuous_id),
    (joint (f:=g.back) (continuous_snd.comp g.square.symm.continuous)).comp (continuous_const.prodMk continuous_id)⟩
  direct := joint (f:=g.level) (continuous_snd.comp g.square.continuous)
  inverse := joint (f:=g.back) (continuous_snd.comp g.square.symm.continuous)
  start x := by
    apply Subtype.ext
    change atLevel (xy x.val) (g.line (clip 0) (PL.up x.val)) = x.val
    rw [line,clip_eq ⟨le_rfl,zero_le_one⟩]
    simp [atLevel,xy,PL.up]
  fixed t x h := by
    apply Subtype.ext
    change atLevel (xy x.val) (g.line t (PL.up x.val)) = x.val
    have e : g.line t (PL.up x.val) = PL.up x.val := by
      rcases h with h|h
      · rw [h]; exact (g.ends t).1
      · rw [h]; exact (g.ends t).2
    rw [e]
    rfl

theorem end_at {x : Space} (m : x ∈ slab) :
    g.motion.lift 1 x = atLevel (xy x) (g.f (PL.up x)) := by
  rw [g.motion.lift_in 1 m]
  change atLevel (xy x) (g.line (clip 1) (PL.up x)) = _
  simp [line,clip_eq (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)]

end Height

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab

/-! Associativity by moving the two internal planes. The new planes occur
at heights one half and three quarters. -/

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

theorem exact_move {a b : Scene} (D : Isotopy)
    (s : D.lift 1 '' a.body = b.body) (z : D.lift 1 '' a.seam = b.seam)
    (d : a.dots.map (D.lift 1) = b.dots) : Related a b := by
  refine ⟨D,s,z,b.dots,List.Perm.refl _,?_⟩
  have t := b.valid
  rw [← d] at t ⊢
  generalize a.dots = L at t ⊢
  induction L with
  | nil => exact .nil
  | cons x L ih =>
    rw [List.map_cons] at t ⊢
    exact .cons (Slide.refl (t _ (List.mem_cons_self ..)))
      (ih (fun _ m => t _ (List.mem_cons_of_mem _ m)))

def regroup : Height where
  f x := min (2*x) (min (x+1/4) ((x+1)/2))
  cont := by fun_prop
  inc := by
    intro x y h
    dsimp
    apply lt_min
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    apply lt_min
    · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
    · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  lo := by norm_num
  hi := by norm_num

theorem first {x : Space} (p : x ∈ slab) :
    regroup.motion.lift 1 (half 0 (half 0 x)) = half 0 x := by
  rw [regroup.end_at (half_in ⟨le_rfl,zero_le_one⟩ (half_in ⟨le_rfl,zero_le_one⟩ p))]
  change 0 ≤ PL.up x ∧ PL.up x ≤ 1 at p
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change regroup.f (PL.up (half 0 (half 0 x))) = PL.up (half 0 x)
  rw [high,high]
  dsimp [regroup]
  rw [min_eq_left (le_min (by linarith) (by linarith))]
  ring

theorem center {x : Space} (p : x ∈ slab) :
    regroup.motion.lift 1 (half 0 (half 1 x)) = half 1 (half 0 x) := by
  rw [regroup.end_at (half_in ⟨le_rfl,zero_le_one⟩ (half_in ⟨zero_le_one,le_rfl⟩ p))]
  change 0 ≤ PL.up x ∧ PL.up x ≤ 1 at p
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change regroup.f (PL.up (half 0 (half 1 x))) = PL.up (half 1 (half 0 x))
  simp only [regroup,high]
  rw [min_eq_left (a:=_+1/4) (by linarith),min_eq_right (by linarith)]
  ring

theorem third {x : Space} (p : x ∈ slab) :
    regroup.motion.lift 1 (half 1 x) = half 1 (half 1 x) := by
  rw [regroup.end_at (half_in ⟨zero_le_one,le_rfl⟩ p)]
  change 0 ≤ PL.up x ∧ PL.up x ≤ 1 at p
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change regroup.f (PL.up (half 1 x)) = PL.up (half 1 (half 1 x))
  simp only [regroup,high]
  rw [min_eq_right (a:=_+1/4) (by linarith),min_eq_right (by linarith)]
  ring

theorem three (s : S ⊆ slab) (t : T ⊆ slab) (u : U ⊆ slab) :
    regroup.motion.lift 1 '' paste (paste S T) U = paste S (paste T U) := by
  have a : EqOn (regroup.motion.lift 1 ∘ (half 0 ∘ half 0)) (half 0) S := fun _ m => first (s m)
  have b : EqOn (regroup.motion.lift 1 ∘ (half 0 ∘ half 1)) (half 1 ∘ half 0) T := fun _ m => center (t m)
  have c : EqOn (regroup.motion.lift 1 ∘ half 1) (half 1 ∘ half 1) U := fun _ m => third (u m)
  simp only [paste,image_union,image_image,union_assoc]
  exact congrArg₂ (· ∪ ·) a.image_eq (congrArg₂ (· ∪ ·) b.image_eq c.image_eq)

theorem rebracket (a b c : Scene) : Related ((a.stack b).stack c) (a.stack (b.stack c)) := by
  refine exact_move regroup.motion (three a.inside b.inside c.inside)
    (three a.graph b.graph c.graph) ?_
  simp only [stack,List.map_append,List.map_map,List.append_assoc]
  exact congrArg₂ (· ++ ·) (List.map_congr_left fun x m => first (a.dot_slab _ m))
    (congrArg₂ (· ++ ·) (List.map_congr_left fun x m => center (b.dot_slab _ m))
      (List.map_congr_left fun x m => third (c.dot_slab _ m)))

theorem assoc (x y z : Classes) : compose (compose x y) z = compose x (compose y z) := by
  induction x using Quot.inductionOn with
  | _ a =>
    induction y using Quot.inductionOn with
    | _ b =>
      induction z using Quot.inductionOn with
      | _ c => exact Quot.sound (rebracket a b c)

end Scene

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
