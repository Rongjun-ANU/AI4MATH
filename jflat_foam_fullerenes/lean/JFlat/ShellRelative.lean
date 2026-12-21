/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellStandard

/-! Representatives from the empty web to a prescribed web in the
closed unit slab. Transport uses the actual components of the regular
locus. No choice of subdivision enters the quotient. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Standard
noncomputable section
open Set Topology
open JFlat.PL (Space Plane atLevel xy)
open JFlat.Disk.Spherical.Fixed (Components atom transfer transfer_at)
open JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
open Sweep
open JFlat.Disk.Unbounded.Shell.Boundary
open Prescribed (Plan view)
open scoped Classical
variable {S Z U F G V : Set Space} {P : Prescribed.Diagram} {W : Set Plane}
  {w : Web} {p : Path} {c : Paint} {b : Bool} {R : Sketch}

open Spherical.Fixed (band_inside closure_chosen)
variable {K : Type} [Field K]

structure Representative (P : Prescribed.Diagram) (W : Set Plane) where
  support : Set Space
  seams : Set Space
  regular : Set Space
  extension : ∃ F G, Extension P W support seams regular F G
  marks : List regular
  distinct : marks.Nodup
  middle : ∀ x ∈ marks, PL.up x.val ∈ Ioo (0:ℝ) 1

namespace Representative
variable (A : Representative P W)

theorem parts : A.support \ A.seams = A.regular := by
  obtain ⟨_,_,e⟩ := A.extension
  exact e.regular

theorem compact : IsCompact A.support := by
  obtain ⟨_,_,e⟩ := A.extension
  exact (PL.Cone.uniform e.shape 0).1

theorem finite : Finite (Components A.regular) := by
  obtain ⟨_,_,e⟩ := A.extension
  rw [← e.regular]
  exact Sweep.facets (Sweep.away e.shape e.axes)

theorem retained (f : Components A.regular → ℕ) (k : ℕ) :
    Covered (Spherical.Fixed.band f (· ≠ k)) := by
  obtain ⟨_,_,e⟩ := A.extension
  revert f
  rw [← e.regular]
  exact fun f => Sweep.retained e.shape e.axes f k

theorem inside : A.regular ⊆ A.support := by rw [← A.parts]; exact sdiff_subset

abbrev Painting (w : Web) (c : Paint) := {g // Color w P A.regular A.seams c g}

@[instance_reducible] def enumeration (w : Web) (c : Paint) : Fintype (A.Painting w c) := by
  let _ := A.finite
  let label : A.Painting w c → Components A.regular → Fin 3 :=
    fun f i => ⟨f.val i,f.property.1 i⟩
  have inj : Function.Injective label :=
    fun _ _ e => Subtype.ext (funext fun i => congrArg Fin.val (congrFun e i))
  let _ := Finite.of_injective _ inj
  exact Fintype.ofFinite _

def value (w : Web) (c : Paint) (s : Specialization K) : K :=
  let _ := A.enumeration w c
  ∑ g : A.Painting w c, Shell.Boundary.value s A.marks g.val

theorem formula (w : Web) (c : Paint) (s : Specialization K) [i : Fintype (A.Painting w c)] :
    A.value w c s = ∑ g : A.Painting w c, Shell.Boundary.value s A.marks g.val := by
  unfold value
  rw [Subsingleton.elim (A.enumeration w c) i]

end Representative

/-- It suffices that the endpoint be piecewise affine on a cover of
the source. In particular there is no need to preserve a triangulation. -/
structure Transport (A B : Representative P W) where
  map : Space ≃ₜ Space
  charts : Charts map A.support
  support : map '' A.support = B.support
  seams : map '' A.seams = B.seams
  top : ∀ u, map (atLevel u 1) = atLevel u 1

namespace Transport
variable {A B : Representative P W} (h : Transport A B)

theorem regular : h.map '' A.regular = B.regular := by
  rw [← A.parts,← B.parts,image_sdiff h.map.injective,h.support,h.seams]

def parts := transfer h.map.isEmbedding h.regular

def marked := (A.marks.map fun x => h.parts (atom x.property)).Perm
  (B.marks.map fun y => atom y.property)

def pull (f : Components B.regular → ℕ) := f ∘ h.parts

theorem at_point {x : Space} (r : x ∈ A.regular) (q : h.map x ∈ B.regular)
    (f : Components B.regular → ℕ) : h.pull f (atom r) = f (atom q) :=
  congrArg f (transfer_at h.map.isEmbedding h.regular r q)

theorem mem {x : Space} : h.map x ∈ B.regular ↔ x ∈ A.regular := by
  rw [← h.regular,h.map.injective.mem_set_image]

theorem near (f : Components B.regular → ℕ) (k : ℕ) :
    h.map '' nearColor (h.pull f) k = nearColor f k := by
  rw [nearColor,nearColor,h.map.image_closure]
  apply congrArg closure
  ext y
  constructor
  · rintro ⟨x,⟨r,l⟩,rfl⟩
    exact ⟨h.mem.mpr r,by rwa [← h.at_point r (h.mem.mpr r) f]⟩
  · rintro ⟨q,l⟩
    obtain ⟨x,rfl⟩ := h.map.surjective y
    exact ⟨x,⟨h.mem.mp q,by rwa [h.at_point _ q]⟩,rfl⟩

theorem retained (f : Components B.regular → ℕ) (k : ℕ) :
    h.map '' Spherical.Fixed.band (h.pull f) (· ≠ k) = Spherical.Fixed.band f (· ≠ k) := by
  let _ := A.finite
  let _ := B.finite
  rw [← closure_chosen,← closure_chosen,h.map.image_closure]
  apply congrArg closure
  ext y
  constructor
  · rintro ⟨x,⟨r,l⟩,rfl⟩
    exact ⟨h.mem.mpr r,by rwa [← h.at_point r (h.mem.mpr r) f]⟩
  · rintro ⟨q,l⟩
    obtain ⟨x,rfl⟩ := h.map.surjective y
    exact ⟨x,⟨h.mem.mp q,by rwa [h.at_point _ q]⟩,rfl⟩

theorem euler (f : Components B.regular → ℕ) (k : ℕ) :
    Sweep.euler (Spherical.Fixed.band f (· ≠ k)) =
      Sweep.euler (Spherical.Fixed.band (h.pull f) (· ≠ k)) := by
  let _ := A.finite
  have m := band_inside (h.pull f) k A.inside A.compact.isClosed
  rw [← h.retained]
  exact h.charts.invariant (A.retained _ _) m

theorem paint (w : Web) (c : Paint) (f : Components B.regular → ℕ) :
    Color w P B.regular B.seams c f ↔ Color w P A.regular A.seams c (h.pull f) := by
  constructor
  · rintro ⟨l,s,d⟩
    refine ⟨fun _ => l _,fun x m k u => ?_,?_⟩
    · have t := s _ (h.seams ▸ mem_image_of_mem h.map m) k u
      rwa [← h.near,h.map.injective.mem_set_image] at t
    · intro i u a v
      have r := h.mem.mpr v
      rw [h.at_point v r]
      have t : atLevel u 1 ∈ B.regular := h.top u ▸ r
      refine Eq.trans (congrArg f ?_) (d i u a t)
      apply Subtype.ext
      simp only [atom]
      rw [h.top]
  · rintro ⟨l,s,d⟩
    refine ⟨?_,?_,?_⟩
    · intro i
      obtain ⟨j,rfl⟩ := h.parts.surjective i
      exact l j
    · intro x m k u
      rw [← h.seams] at m
      obtain ⟨y,v,rfl⟩ := m
      rw [← h.near]
      exact mem_image_of_mem _ (s y v k u)
    · intro i u a v
      have r : h.map (atLevel u 1) ∈ B.regular := by rwa [h.top]
      have q := d i u a (h.mem.mp r)
      rw [h.at_point _ r] at q
      exact (congrArg f (by apply Subtype.ext; simp only [atom]; rw [h.top])).trans q

def paints (w : Web) (c : Paint) : B.Painting w c ≃ A.Painting w c :=
  (Equiv.arrowCongr h.parts.symm (Equiv.refl ℕ)).subtypeEquiv (h.paint w c)

theorem weight (d : h.marked) (f : Components B.regular → ℕ) (s : Specialization K) :
    Shell.Boundary.value s B.marks f = Shell.Boundary.value s A.marks (h.pull f) := by
  have e := ((d.symm.map f).map s.x).prod_eq
  simp only [List.map_map,Function.comp_def] at e
  unfold Shell.Boundary.value
  rw [funext (h.euler f)]
  simp only [List.map_map,Function.comp_def,pull]
  exact congrArg (fun z => s.surface (fun k => Sweep.euler (Spherical.Fixed.band (h.pull f) (· ≠ k))) * z) e

theorem invariant (d : h.marked) (w : Web) (c : Paint) (s : Specialization K) :
    A.value w c s = B.value w c s := by
  let _ := A.enumeration w c
  let _ := B.enumeration w c
  rw [A.formula,B.formula]
  exact (Fintype.sum_equiv (h.paints w c) _ _ (fun f => h.weight d f.val s)).symm

end Transport

/-- Ambient isotopies are continuous in both directions, keep the
slab invariant and fix both bounding planes pointwise throughout.
The marking condition allows the dots to slide on their own facets. -/
structure RelativeMotion {A B : Representative P W} (h : Transport A B) where
  stage : ℝ → Space ≃ₜ Space
  direct : ContinuousOn (fun p : ℝ × Space => stage p.1 p.2) (Icc 0 1 ×ˢ univ)
  inverse : ContinuousOn (fun p : ℝ × Space => (stage p.1).symm p.2) (Icc 0 1 ×ˢ univ)
  start : ∀ x, stage 0 x = x
  finish : stage 1 = h.map
  slab_eq : ∀ t ∈ Icc (0:ℝ) 1, stage t '' slab = slab
  fixed : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, PL.up x = 0 ∨ PL.up x = 1 → stage t x = x

def related (A B : Representative P W) :=
  ∃ h : Transport A B, h.marked ∧ Nonempty (RelativeMotion h)

abbrev DottedClass (P : Prescribed.Diagram) (W : Set Plane) := Quot (@related P W)

theorem motion_eq {A B : Representative P W} (h : Transport A B) (d : h.marked)
    (t : RelativeMotion h) : Quot.mk related A = Quot.mk related B :=
  Quot.sound ⟨h,d,⟨t⟩⟩

def coordinate (w : Web) (c : Paint) (s : Specialization K) : DottedClass P W → K :=
  Quot.lift (fun A => A.value w c s) (by
    rintro A B ⟨h,d,_⟩
    exact h.invariant d w c s)

theorem on_class (A : Representative P W) (w : Web) (c : Paint) (s : Specialization K) :
    coordinate w c s (Quot.mk related A) = A.value w c s := rfl

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard
