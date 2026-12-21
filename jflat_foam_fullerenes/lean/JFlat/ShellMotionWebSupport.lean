/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellPairCut
import JFlat.ShellMotionWebSeam
import JFlat.ShellMotion

/-! It suffices to test the product geometry of the support.
The seam of an ordinary foam and the vertex locus of each boundary
web are intrinsic, as are the regular loci for the moving dots. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene
noncomputable section
open Set Topology Filter
open PL (Space Plane xy atLevel)
open scoped Classical
open Straighten (point)
variable {b : Bool} {B Z : Set Space} {F G : WebEnd} {a c : Scene} {D : List Space}

/-- The ambient PL chart preserves the cutting plane setwise.
Only the support is tested in product coordinates. -/
structure SupportPlane (b : Bool) (B : Set Space) (F : WebEnd) where
  e : OpenPartialHomeomorph Space Space
  domain : Straighten.plane b ⊆ e.source
  base : e '' Straighten.plane b = Straighten.plane b
  section_eq : ∀ x ∈ Straighten.plane b, x ∈ B ↔ xy x ∈ F.1
  body : ∀ x ∈ e.source, e x ∈ B ↔ e (point b x 0) ∈ B
  forward : LocallyPL e e.source
  backward : LocallyPL e.symm e.target

def GenericPlane.support (u : GenericPlane b B Z F) : SupportPlane b B F :=
  ⟨u.e,u.domain,u.base,fun _ h => (u.sections _ h).1,u.body,u.forward,u.backward⟩

def SupportPlane.generic (u : SupportPlane b B F) (p : ClosedOn B Z D)
    (g : Foam (cylinder F)) : GenericPlane b B Z F := by
  have s := Seam.product_setwise g p.singular p.neighborhoods
    u.e u.domain u.base u.section_eq u.body
  exact ⟨u.e,u.domain,u.base,fun x h => ⟨u.section_eq x h,s.1 x h⟩,u.body,s.2,
    u.forward,u.backward⟩

/-- The closed foam is cut along two planes generic for its support. -/
def SupportCut (a : Scene) (F G : WebEnd) :=
  ∃ B Z, ClosedOn B Z a.dots ∧ B ∩ slab = a.body ∧ Z ∩ slab = a.seam ∧
    Nonempty (SupportPlane false B F) ∧ Nonempty (SupportPlane true B G)

theorem ClosedCut.support (u : ClosedCut a F G) : SupportCut a F G := by
  obtain ⟨B,Z,p,h,k,⟨l⟩,⟨r⟩⟩ := u
  exact ⟨B,Z,p,h,k,⟨l.support⟩,⟨r.support⟩⟩

theorem SupportCut.closed (u : SupportCut a F G) (f : Foam (cylinder F))
    (g : Foam (cylinder G)) : ClosedCut a F G := by
  obtain ⟨B,Z,p,h,k,⟨l⟩,⟨r⟩⟩ := u
  exact ⟨B,Z,p,h,k,⟨l.generic p f⟩,⟨r.generic p g⟩⟩

theorem supportCut_iff (f : Foam (cylinder F)) (g : Foam (cylinder G)) :
    SupportCut a F G ↔ ClosedCut a F G :=
  ⟨fun u => u.closed f g,ClosedCut.support⟩

theorem ClosedCut.internal (p : ClosedCut a F G) : a.seam ⊆ a.body := by
  obtain ⟨B,Z,k,h,i,_⟩ := p
  rw [← h,← i]
  exact inter_subset_inter_left _ k.singular

theorem ClosedCut.nodup (p : ClosedCut a F G) : a.dots.Nodup := by
  obtain ⟨_,_,k,_⟩ := p
  exact k.distinct

theorem ClosedCut.inside (p : ClosedCut a F G) (x : Space) (m : x ∈ a.body)
    (v : PL.up x ∈ Ioo (0:ℝ) 1) : Local.Ordinary a.body a.seam x := by
  obtain ⟨B,Z,k,h,i,_⟩ := p
  rw [← h] at m
  refine carry (k.neighborhoods _ m.1) (Homeomorph.refl _) ?_ ?_
  · filter_upwards [in_slab v] with y j
    rw [← h,Homeomorph.refl_apply,id_eq,mem_inter_iff,and_iff_left j]
  rw [← i,Homeomorph.refl_apply,id_eq,mem_inter_iff,and_iff_left m.2]

theorem ClosedCut.boundary (p : ClosedCut a F G) {x : Space} (m : Boundary x) :
    x ∈ a.seam ↔ xy x ∈ (if PL.up x = 0 then F.2 else G.2) := by
  obtain ⟨B,Z,_,_,i,⟨l⟩,⟨r⟩⟩ := p
  have u : x ∈ slab := by
    change PL.up x ∈ Icc (0:ℝ) 1
    rcases m with h|h <;> rw [h] <;> norm_num
  rw [← i,mem_inter_iff,and_iff_left u]
  rcases m with h|h
  · rw [ite_eq_left h]
    exact (l.sections x h).2
  rw [ite_eq_right (show PL.up x ≠ 0 by rw [h]; norm_num)]
  exact (r.sections x (by change 1-PL.up x = 0; rw [h,sub_self])).2

theorem ClosedCut.moving_seam (p : ClosedCut a F G) (I : Isotopy) (t : ℝ)
    {x : Space} (m : x ∈ I.lift t '' a.body) (v : PL.up x ∈ Ioo (0:ℝ) 1) :
    x ∈ I.lift t '' a.seam ↔ ¬Winding.Planar (I.lift t '' a.body) x := by
  obtain ⟨y,h,rfl⟩ := m
  have j : PL.up y ∈ Ioo (0:ℝ) 1 := by
    simpa only [I.reverse_lift,Homeomorph.symm_apply_apply] using I.reverse.open_slab t v
  apply Seam.singular
  apply carry (p.inside y h j) (I.lift t)
  · exact Eventually.of_forall fun z => (I.lift t).injective.mem_set_image.symm
  exact (I.lift t).injective.mem_set_image.symm

theorem ClosedCut.seams (p : ClosedCut a F G) (q : ClosedCut c F G)
    (I : Isotopy) (h : I.lift 1 '' a.body = c.body) :
    I.lift 1 '' a.seam = c.seam := by
  ext x
  by_cases m : x ∈ c.body
  · by_cases u : Boundary x
    · have t : x ∈ I.lift 1 '' a.seam ↔ x ∈ a.seam := by
        have e := (I.lift 1).injective.mem_set_image (s:=a.seam) (a:=x)
        rwa [I.lift_fixed 1 u] at e
      exact t.trans ((p.boundary u).trans (q.boundary u).symm)
    have v : PL.up x ∈ Ioo (0:ℝ) 1 :=
      ⟨lt_of_le_of_ne (c.inside m).1 (fun e => u (.inl e.symm)),
        lt_of_le_of_ne (c.inside m).2 (fun e => u (.inr e))⟩
    have e := p.moving_seam I 1 (h.symm ▸ m) v
    rw [h] at e
    exact e.trans (Seam.singular (q.inside _ m v)).symm
  exact iff_of_false (fun z => m (h ▸ image_mono p.internal z)) (fun z => m (q.internal z))

/-- A definition of the regular open-slab locus using only the
embedded support. -/
def openRegular (B : Set Space) :=
  {x ∈ B | PL.up x ∈ Ioo (0:ℝ) 1 ∧ Winding.Planar B x}

theorem ClosedCut.open_regular (p : ClosedCut a F G) (I : Isotopy) (t : ℝ) :
    interiorPart (I.lift t '' a.body) (I.lift t '' a.seam) =
    openRegular (I.lift t '' a.body) := by
  ext x
  constructor
  · rintro ⟨⟨m,u⟩,v⟩
    exact ⟨m,v,not_not.mp (mt (p.moving_seam I t m v).mpr u)⟩
  rintro ⟨m,v,k⟩
  exact ⟨⟨m,fun u => (p.moving_seam I t m v).mp u k⟩,v⟩

/-- Ambient isotopy of the supports and simultaneous motion of the
dots. Neither a seam test nor a chosen presentation of the seam
appears in the definition. -/
def SupportMotion (a c : Scene) :=
  ∃ I : Isotopy, I.lift 1 '' a.body = c.body ∧
    ∃ M : ℝ → Space → Space,
      (∀ x ∈ a.dots, Continuous fun r => M r x) ∧
      (∀ x ∈ a.dots, M 0 x = x) ∧ (a.dots.map (M 1)).Perm c.dots ∧
      (∀ r ∈ Icc (0:ℝ) 1, ∀ x ∈ a.dots, M r x ∈ openRegular (I.lift r '' a.body)) ∧
      ∀ r ∈ Icc (0:ℝ) 1, (a.dots.map (M r)).Nodup

theorem ClosedCut.motion (p : ClosedCut a F G) (q : ClosedCut c F G) :
    Simultaneous a c ↔ SupportMotion a c := by
  unfold Simultaneous Isotopy.Tracks
  simp only [p.open_regular]
  constructor
  · rintro ⟨I,h,_,w⟩
    exact ⟨I,h,w⟩
  rintro ⟨I,h,w⟩
  exact ⟨I,h,p.seams q I h,w⟩

theorem SupportCut.related (p : SupportCut a F G) (q : SupportCut c F G)
    (f : Foam (cylinder F)) (g : Foam (cylinder G)) :
    Related a c ↔ SupportMotion a c := by
  have u := p.closed f g
  have v := q.closed f g
  exact (related_iff_simultaneous u.nodup v.nodup).trans (u.motion v)

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene
