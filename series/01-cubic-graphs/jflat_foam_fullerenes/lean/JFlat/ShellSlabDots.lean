/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellSlabCharts

/-! Dot motion through the regular locus. Near the top boundary one
can lower a path slightly in the actual product collar. This permits
independent motions entirely in the open slab. -/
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

open JFlat.PL.Cone (ray)
variable {x y z : Space}

/-- An actual parametrized motion of one dot. -/
def Slide (S : Set Space) (x y : Space) :=
  ∃ f : ℝ → Space, Continuous f ∧ f 0 = x ∧ f 1 = y ∧ MapsTo f (Icc 0 1) S

namespace Slide

theorem refl (m : x ∈ S) : Slide S x x :=
  ⟨fun _ => x,continuous_const,rfl,rfl,fun _ _ => m⟩

theorem symm (a : Slide S x y) : Slide S y x := by
  obtain ⟨f,h,r,s,m⟩ := a
  exact ⟨fun t => f (1-t),by fun_prop,by simpa using s,by simpa using r,
    fun t u => m ⟨sub_nonneg.mpr u.2,sub_le_self _ u.1⟩⟩

theorem trans (a : Slide S x y) (b : Slide S y z) : Slide S x z := by
  obtain ⟨f,h,r,s,m⟩ := a
  obtain ⟨g,k,i,j,n⟩ := b
  refine ⟨fun t => if t ≤ 1/2 then f (2*t) else g (2*t-1),?_,?_,?_,?_⟩
  · apply continuous_if_le continuous_id continuous_const
    · exact (show Continuous (fun t => f (2*t)) by fun_prop).continuousOn
    · exact (show Continuous (fun t => g (2*t-1)) by fun_prop).continuousOn
    intro t e
    change t = 1/2 at e
    rw [e]
    norm_num [s,i]
  · norm_num [r]
  · norm_num [j]
  · rintro t ⟨l,u⟩
    dsimp
    split
    · exact m ⟨by linarith,by linarith⟩
    · exact n ⟨by linarith,by linarith⟩

theorem move (a : Slide S x y) {g : Space → Space} (c : Continuous g) (m : MapsTo g S U) :
    Slide U (g x) (g y) := by
  obtain ⟨f,h,r,s,k⟩ := a
  exact ⟨g ∘ f,c.comp h,congrArg g r,congrArg g s,m.comp k⟩

theorem in_component (a : Slide S x y) : y ∈ connectedComponentIn S x := by
  obtain ⟨f,h,r,s,k⟩ := a
  exact (isPreconnected_Icc.image f h.continuousOn).subset_connectedComponentIn
    ⟨0,⟨le_rfl,zero_le_one⟩,r⟩ k.image_subset ⟨1,⟨zero_le_one,le_rfl⟩,s⟩

end Slide

theorem short (m : x ∈ A.regular) :
    ∀ᶠ y in 𝓝 x, y ∈ A.regular → Slide A.regular x y := by
  obtain ⟨_,_,p⟩ := A.extension
  have u := p.regular.symm.subset m
  filter_upwards [(PL.Cone.uniform p.shape x).2,PL.Cone.stable p.axes.poly x] with y a b
  intro n
  have v := p.regular.symm.subset n
  refine ⟨ray x y,by unfold ray; fun_prop,by simp [ray],by simp [ray],?_⟩
  rintro t ⟨l,h⟩
  rcases l.eq_or_lt with e|e
  · simpa [← e,ray] using m
  exact p.regular.subset ⟨a v.1 t ⟨l,by linarith⟩,fun k => v.2 ((b _ ⟨e,h⟩).mp k)⟩

theorem reach (m : x ∈ A.regular) (n : y ∈ A.regular) (e : atom m = atom n) :
    Slide A.regular x y := by
  let J := fun z => Slide A.regular x z
  let G := _root_.interior {z | z ∈ A.regular → J z}
  let H := _root_.interior {z | z ∈ A.regular → ¬ J z}
  have g (z) (k : z ∈ A.regular) (p : J z) : z ∈ G := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [short k] with w t
    exact fun a => Slide.trans p (t a)
  have h (z) (k : z ∈ A.regular) (p : ¬ J z) : z ∈ H := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [short k] with w t
    exact fun a j => p (Slide.trans j (t a).symm)
  have all : connectedComponentIn A.regular x ⊆ G ∪ H := by
    intro z u
    have k := connectedComponentIn_subset _ _ u
    exact (em (J z)).elim (fun p => Or.inl (g z k p)) (fun p => Or.inr (h z k p))
  have r : y ∈ connectedComponentIn A.regular x := by
    change y ∈ (atom m).val
    rw [e]
    exact mem_connectedComponentIn n
  by_contra l
  obtain ⟨z,u,v,w⟩ := isPreconnected_connectedComponentIn G H isOpen_interior isOpen_interior
    all ⟨x,mem_connectedComponentIn m,g x m (Slide.refl m)⟩ ⟨y,r,h y n l⟩
  have k := connectedComponentIn_subset _ _ u
  exact (interior_subset w) k ((interior_subset v) k)

def middle (A : Representative P W) := A.regular ∩ {x | PL.up x ∈ Ioo (0:ℝ) 1}

theorem lower_path (m : x ∈ middle A) (n : y ∈ middle A) (q : Slide A.regular x y) :
    Slide (middle A) x y := by
  let b := max (3/4) (max (PL.up x) (PL.up y))
  obtain ⟨t,l,u⟩ := exists_between (show b < 1 from
    max_lt (by norm_num) (max_lt m.2.2 n.2.2))
  have t₀ := (le_max_left _ _).trans_lt l
  have hx := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt l
  have hy := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt l
  obtain ⟨F,G,p⟩ := A.extension
  let f := fun z => atLevel (xy z) (min (PL.up z) t)
  have c : Continuous f := by unfold f PL.atLevel PL.xy PL.up; fun_prop
  have stay : MapsTo f A.regular (middle A) := by
    intro z a
    obtain ⟨r,s⟩ := p.regular.symm.subset a
    have i : z ∈ F ∩ slab := p.body.symm.subset r
    have j : z ∉ G := fun h => s (p.cut.subset ⟨h,i.2⟩)
    have z₀ : 0 ≤ PL.up z := i.2.1
    have z₁ : PL.up z ≤ 1 := i.2.2
    rcases le_total (PL.up z) t with v|v
    · have z' : 0 < PL.up z := by
        by_contra! b'
        exact p.bottom z ⟨by linarith,by linarith⟩ i.1
      unfold f
      rw [min_eq_left v]
      exact ⟨a,z',v.trans_lt u⟩
    · have z' : PL.up z ∈ Ioo (3/4:ℝ) (5/4) := ⟨by linarith,by linarith⟩
      have k : PL.up (atLevel (xy z) t) ∈ Ioo (3/4:ℝ) (5/4) :=
        ⟨t₀,show t < 5/4 by linarith⟩
      have r' : atLevel (xy z) t ∈ slab := ⟨show 0 ≤ t by linarith,u.le⟩
      unfold f
      rw [min_eq_right v]
      refine ⟨p.regular.subset ⟨p.body.subset ⟨(p.upper _ k).mpr ((p.upper _ z').mp i.1),r'⟩,
        fun a' => j ((p.ends _ z').mpr ((p.ends _ k).mp (p.cut.symm.subset a').1))⟩,
        show 0 < t by linarith,u⟩
  have h := q.move c stay
  unfold f at h
  rw [min_eq_left hx.le,min_eq_left hy.le] at h
  exact h

theorem freely (m : x ∈ middle A) (n : y ∈ middle A) :
    Slide (middle A) x y ↔ atom m.1 = atom n.1 := by
  constructor
  · intro h
    have k : Slide A.regular x y := by
      obtain ⟨f,c,a,b,d⟩ := h
      exact ⟨f,c,a,b,fun t m => (d m).1⟩
    exact Subtype.ext (connectedComponentIn_eq k.in_component)
  · exact fun j => lower_path m n (reach _ _ j)
end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
