/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellClass

/-! Restriction to the slab and extension by the identity for ambient
isotopies fixing the two boundary planes pointwise. -/
namespace JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
noncomputable section
open Set Topology Filter
open JFlat.PL (Space Plane atLevel xy)
open JFlat.Disk.Spherical.Fixed (Components atom transfer transfer_at)
open JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
open Sweep
open scoped Classical
variable {S Z U : Set Space} {P : Prescribed.Diagram} {W : Set Plane}
  {A B : Representative P W} {K : Type} [Field K]

abbrev Time := ↥(Icc (0:ℝ) 1)
def clip (t : ℝ) : Time := ⟨max 0 (min 1 t),le_max_left _ _,
  max_le zero_le_one (min_le_left _ _)⟩

theorem clip_eq {t : ℝ} (m : t ∈ Icc (0:ℝ) 1) : (clip t).val = t := by
  rw [clip]
  dsimp
  rw [min_eq_right m.2,max_eq_right m.1]

theorem clip_cont : Continuous clip :=
  Continuous.subtype_mk (by fun_prop) _

def cut (x : Space) : slab := ⟨atLevel (xy x) (clip (PL.up x)).val,(clip _).2⟩

theorem cut_cont : Continuous cut := by
  have a : Continuous PL.up := by unfold PL.up; fun_prop
  exact Continuous.subtype_mk (continuous_fst.prodMk
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (clip_cont.comp a)))) _

theorem inside {x : Space} (m : x ∈ slab) : (cut x).val = x := by
  change atLevel (xy x) (clip (PL.up x)).val = _
  rw [clip_eq m]
  rfl

def Boundary (x : Space) := PL.up x = 0 ∨ PL.up x = 1

theorem outside {x : Space} (m : x ∉ slab) : Boundary (cut x).val := by
  change PL.up x ∉ Icc (0:ℝ) 1 at m
  change max 0 (min 1 (PL.up x)) = 0 ∨ max 0 (min 1 (PL.up x)) = 1
  rcases lt_or_ge (PL.up x) 0 with l|l
  · exact Or.inl (max_eq_left ((min_le_right _ _).trans l.le))
  · rw [min_eq_left (le_of_not_ge (fun h => m ⟨l,h⟩)),max_eq_right zero_le_one]
    exact Or.inr rfl

structure Isotopy where
  stage : Time → slab ≃ₜ slab
  direct : Continuous (fun p : Time × slab => stage p.1 p.2)
  inverse : Continuous (fun p : Time × slab => (stage p.1).symm p.2)
  start : ∀ x, stage (clip 0) x = x
  fixed : ∀ t x, Boundary x.val → stage t x = x

namespace Isotopy
variable (D : Isotopy)

def act (f : slab ≃ₜ slab) (x : Space) : Space := (f (cut x)).val + (x - (cut x).val)

theorem act_in (f : slab ≃ₜ slab) {x : Space} (m : x ∈ slab) :
    act f x = (f ⟨x,m⟩).val := by
  have e : cut x = ⟨x,m⟩ := Subtype.ext (inside m)
  simp [act,e]

theorem act_out {f : slab ≃ₜ slab} (a : ∀ x, Boundary x.val → f x = x)
    {x : Space} (m : x ∉ slab) : act f x = x := by
  rw [act,a _ (outside m),add_sub_cancel]

theorem both {f : slab ≃ₜ slab} (a : ∀ x, Boundary x.val → f x = x) :
    ∀ x, Boundary x.val → f.symm x = x :=
  fun x h => f.symm_apply_eq.mpr (a x h).symm

theorem undo {f : slab ≃ₜ slab} (a : ∀ x, Boundary x.val → f x = x) (x : Space) :
    act f.symm (act f x) = x := by
  by_cases m : x ∈ slab
  · rw [act_in f m,act_in f.symm (f ⟨x,m⟩).2]
    exact congrArg Subtype.val (f.symm_apply_apply _)
  · rw [act_out a m,act_out (both a) m]

theorem act_cont (f : slab ≃ₜ slab) : Continuous (act f) :=
  (continuous_subtype_val.comp (f.continuous.comp cut_cont)).add
    (continuous_id.sub (continuous_subtype_val.comp cut_cont))

def lift (t : ℝ) : Space ≃ₜ Space where
  toFun := act (D.stage (clip t))
  invFun := act (D.stage (clip t)).symm
  left_inv := undo (D.fixed _)
  right_inv := undo (both (D.fixed _))
  continuous_toFun := act_cont _
  continuous_invFun := act_cont _

theorem continuous_family {f : Time → slab ≃ₜ slab}
    (h : Continuous (fun p : Time × slab => f p.1 p.2)) :
    Continuous (fun p : ℝ × Space => act (f (clip p.1)) p.2) :=
  (continuous_subtype_val.comp (h.comp ((clip_cont.comp continuous_fst).prodMk
    (cut_cont.comp continuous_snd)))).add
    (continuous_snd.sub (continuous_subtype_val.comp (cut_cont.comp continuous_snd)))

theorem lift_out (t : ℝ) {x : Space} (m : x ∉ slab) : D.lift t x = x :=
  act_out (D.fixed _) m

theorem lift_in (t : ℝ) {x : Space} (m : x ∈ slab) :
    D.lift t x = (D.stage (clip t) ⟨x,m⟩).val := act_in _ m

theorem lift_zero (x : Space) : D.lift 0 x = x := by
  by_cases m : x ∈ slab
  · rw [D.lift_in 0 m,D.start]
  exact D.lift_out _ m

theorem lift_fixed (t : ℝ) {x : Space} (h : Boundary x) : D.lift t x = x := by
  by_cases m : x ∈ slab
  · rw [D.lift_in t m,D.fixed _ _ h]
  exact D.lift_out _ m

theorem lift_slab (t : ℝ) : D.lift t '' slab = slab := by
  ext x
  constructor
  · rintro ⟨y,m,rfl⟩
    rw [D.lift_in t m]
    exact (D.stage (clip t) ⟨y,m⟩).2
  · intro m
    obtain ⟨y,e⟩ := (D.stage (clip t)).surjective ⟨x,m⟩
    exact ⟨y.val,y.2,(D.lift_in t y.2).trans (congrArg Subtype.val e)⟩

def ambient (h : Transport A B) (e : D.lift 1 = h.map) : RelativeMotion h where
  stage := D.lift
  direct := (continuous_family D.direct).continuousOn
  inverse := (continuous_family (f:=fun t => (D.stage t).symm) D.inverse).continuousOn
  start := D.lift_zero
  finish := e
  slab_eq t _ := D.lift_slab t
  fixed t _ _ h := D.lift_fixed t h

end Isotopy
theorem support_inside (A : Representative P W) : A.support ⊆ slab := by
  obtain ⟨_,_,h⟩ := A.extension
  rw [← h.body]
  exact inter_subset_right

theorem seams_inside (A : Representative P W) : A.seams ⊆ slab := by
  obtain ⟨_,_,h⟩ := A.extension
  rw [← h.cut]
  exact inter_subset_right

namespace Restrict
variable {h : Transport A B} (D : RelativeMotion h)

theorem mem (t : Time) (x : Space) : x ∈ slab ↔ D.stage t.val x ∈ slab := by
  conv => rhs; rw [← D.slab_eq _ t.2]
  exact (D.stage _).injective.mem_set_image.symm

def stage (t : Time) : slab ≃ₜ slab :=
  (D.stage t.val).subtype (p := fun x => x ∈ slab) (q := fun x => x ∈ slab) (mem D t)

theorem direct : Continuous (fun p : Time × slab => stage D p.1 p.2) := by
  let f := fun p : Time × slab => (p.1.val,p.2.val)
  have c : Continuous f := by unfold f; fun_prop
  exact (D.direct.comp_continuous c (fun p => ⟨p.1.2,trivial⟩)).subtype_mk _

theorem inverse : Continuous (fun p : Time × slab => (stage D p.1).symm p.2) := by
  let f := fun p : Time × slab => (p.1.val,p.2.val)
  have c : Continuous f := by unfold f; fun_prop
  exact (D.inverse.comp_continuous c (fun p => ⟨p.1.2,trivial⟩)).subtype_mk _

def motion : Isotopy where
  stage := stage D
  direct := direct D
  inverse := inverse D
  start x := by
    apply Subtype.ext
    change D.stage (clip 0).val x.val = x.val
    rw [clip_eq (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)]
    exact D.start _
  fixed t x a := Subtype.ext (D.fixed _ t.2 _ a)

end Restrict

def Isotopy.finish (D : Isotopy) (x : Space) := (D.stage (clip 1) (cut x)).val

theorem Isotopy.lift_finish (D : Isotopy) : EqOn (D.lift 1) D.finish slab := by
  intro x m
  have e : cut x = ⟨x,m⟩ := Subtype.ext (inside m)
  rw [D.lift_in 1 m,Isotopy.finish,e]

theorem Restrict.finish {h : Transport A B} (D : RelativeMotion h) :
    EqOn (motion D).finish h.map slab := by
  intro x m
  change D.stage (clip 1).val (cut x).val = _
  rw [inside m,clip_eq (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩),D.finish]

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
