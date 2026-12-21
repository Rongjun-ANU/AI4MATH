/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellClosedCut
import JFlat.ShellMotionWebTube

/-! Generic intersections of a closed, marked polyhedral foam with the
two boundary planes. Charts preserve the cut plane setwise and are
piecewise affine on compact subsets, with piecewise affine inverse.
The product condition holds on both sides of the cut. -/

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
open Straighten
variable {b : Bool} {F G : WebEnd} {a : Scene} {B : Set Space} {L : Set Plane}

def LocallyPL (f : Space → Space) (U : Set Space) :=
  ∀ K ⊆ U, IsCompact K → Piecewise f K

theorem identityPL (U : Set Space) : LocallyPL id U := by
  intro K _ _
  refine ⟨{univ},finite_singleton _,fun x _ => mem_sUnion.mpr ⟨univ,rfl,trivial⟩,?_⟩
  rintro T (rfl : T = univ)
  exact ⟨isClosed_univ,fun _ _ _ _ _ _ => trivial,fun _ _ _ _ _ _ => rfl⟩

structure GenericPlane (b : Bool) (B Z : Set Space) (F : WebEnd) where
  e : OpenPartialHomeomorph Space Space
  domain : Straighten.plane b ⊆ e.source
  base : e '' Straighten.plane b = Straighten.plane b
  sections : ∀ x ∈ Straighten.plane b, (x ∈ B ↔ xy x ∈ F.1) ∧ (x ∈ Z ↔ xy x ∈ F.2)
  body : ∀ x ∈ e.source, e x ∈ B ↔ e (point b x 0) ∈ B
  seam : ∀ x ∈ e.source, e x ∈ Z ↔ e (point b x 0) ∈ Z
  forward : LocallyPL e e.source
  backward : LocallyPL e.symm e.target

def ClosedCut (a : Scene) (F G : WebEnd) :=
  ∃ B Z, ClosedOn B Z a.dots ∧ B ∩ slab = a.body ∧ Z ∩ slab = a.seam ∧
    Nonempty (GenericPlane false B Z F) ∧ Nonempty (GenericPlane true B Z G)

def FlatAt (b : Bool) (B : Set Space) (L : Set Plane) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x, |depth b x| < ε → (x ∈ B ↔ xy x ∈ L)

theorem Slices.flat {M : Set Plane} (p : Slices B T L M) (b : Bool) :
    FlatAt b B (if b then M else L) := by
  cases b
  · obtain ⟨r,h,u⟩ := p.bottom
    exact ⟨r,h,fun x m => u _ (abs_lt.mp m)⟩
  obtain ⟨r,h,u⟩ := p.top
  refine ⟨r,h,fun x m => u _ ?_⟩
  change |1-PL.up x| < r at m
  obtain ⟨v,w⟩ := abs_lt.mp m
  constructor <;> linarith

theorem straight_plane (p : FlatAt b B F.1) (q : FlatAt b Z F.2) :
    Nonempty (GenericPlane b B Z F) := by
  obtain ⟨r,h,u⟩ := p
  obtain ⟨t,k,v⟩ := q
  let V := {x | |depth b x| < min r t}
  have o : IsOpen V := isOpen_lt (depth_cont b).abs continuous_const
  let e := reframe (Homeomorph.refl Space).toOpenPartialHomeomorph
    (Homeomorph.refl _) V o (fun _ _ => trivial)
  have m : Straighten.plane b ⊆ V := fun x d => by
    change |depth b x| < min r t
    rw [show depth b x = 0 from d,abs_zero]; exact lt_min h k
  have n : ∀ x, point b x 0 ∈ V := fun x => m (point_depth b x 0)
  have i (x : Space) (g : x ∈ V) := u x (lt_of_lt_of_le g (min_le_left _ _))
  have j (x : Space) (g : x ∈ V) := v x (lt_of_lt_of_le g (min_le_right _ _))
  exact ⟨⟨e,m,show id '' Straighten.plane b = Straighten.plane b from image_id _,
    fun x d => ⟨i x (m d),j x (m d)⟩,
    fun x d => (i x d).trans (i _ (n x)).symm,
    fun x d => (j x d).trans (j _ (n x)).symm,identityPL _,identityPL _⟩⟩

theorem StraightCut.closed (s : StraightCut a F G) : ClosedCut a F G := by
  obtain ⟨B,Z,p,u,v⟩ := s
  exact ⟨B,Z,p,u.cut,v.cut,straight_plane (u.flat false) (v.flat false),
    straight_plane (u.flat true) (v.flat true)⟩

theorem GenericPlane.genericAt (p : GenericPlane b B Z F)
    (h : B ∩ slab = a.body) (i : Z ∩ slab = a.seam) : GenericAt b a F := by
  have l (x : Space) (m : x ∈ slab) : x ∈ a.body ↔ x ∈ B := by rw [← h,mem_inter_iff,and_iff_left m]
  have k (x : Space) (m : x ∈ slab) : x ∈ a.seam ↔ x ∈ Z := by rw [← i,mem_inter_iff,and_iff_left m]
  have d (x : Space) : p.e (point b x 0) ∈ slab :=
    zero_mem (b:=b) (show p.e (point b x 0) ∈ Straighten.plane b from
      p.base ▸ mem_image_of_mem p.e (show point b x 0 ∈ Straighten.plane b from point_depth b x 0))
  apply pairChart_iff.mp
  exact ⟨⟨p.e,p.domain,p.base,
    fun x m => ⟨(l _ (zero_mem (b:=b) m)).trans (p.sections x m).1,
      (k _ (zero_mem (b:=b) m)).trans (p.sections x m).2⟩,
    fun x m v => (l _ v).trans ((p.body x m).trans (l _ (d x)).symm),
    fun x m v => (k _ v).trans ((p.seam x m).trans (k _ (d x)).symm)⟩⟩

theorem ClosedCut.charts (p : ClosedCut a F G) : GenericAt false a F ∧ GenericAt true a G := by
  obtain ⟨_,_,_,h,i,⟨s⟩,⟨t⟩⟩ := p
  exact ⟨s.genericAt h i,t.genericAt h i⟩

theorem ClosedCut.foam (p : ClosedCut a F G) (f : PL.Polyhedral a.body) (w : Wires a.seam) :
    Foam a := by
  obtain ⟨B,Z,k,h,i,_⟩ := p
  refine ⟨f,w,by rw [← h,← i]; exact inter_subset_inter_left _ k.singular,?_,k.distinct⟩
  intro x m v
  rw [← h] at m
  refine carry (k.neighborhoods _ m.1) (Homeomorph.refl _) ?_ ?_
  · filter_upwards [in_slab v] with y j
    rw [← h,Homeomorph.refl_apply,id_eq,mem_inter_iff,and_iff_left j]
  · rw [← i,Homeomorph.refl_apply,id_eq,mem_inter_iff,and_iff_left m.2]

end Scene

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
