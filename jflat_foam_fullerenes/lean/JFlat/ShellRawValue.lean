/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellEulerTop

/-! Compute the coordinate directly on an arbitrary generic cut, before
introducing product collars. Raw data retain the actual regular set and
the actual locations of all marks. The transport argument follows
ShellSlabTop with the extension condition removed. -/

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

open Spherical.Fixed (band_inside closure_chosen)

structure Raw where
  support : Set Space
  seams : Set Space
  regular : Set Space
  parts : support \ seams = regular
  flat : PL.Polyhedral support
  wires : Wires seams
  marks : List regular

namespace Raw
variable {A B : Raw} {a b : Scene}

def dots (A : Raw) : List Space := A.marks.map Subtype.val

def read (A : Representative P W) : Raw :=
  ⟨A.support,A.seams,A.regular,A.parts,(Scene.actual A).flat,(Scene.actual A).wires,A.marks⟩

def onScene (f : Scene.Foam a) : Raw :=
  ⟨a.body,a.seam,a.body \ a.seam,rfl,f.flat,f.wires,
    a.dots.attach.map (fun x => ⟨x.val,(a.valid _ x.property).1⟩)⟩

theorem onScene_dots (f : Scene.Foam a) : (onScene f).dots = a.dots := by
  unfold onScene dots
  dsimp only
  rw [List.map_map]
  exact List.attach_map_subtype_val a.dots

theorem finite (A : Raw) : Finite (Components A.regular) := by
  rw [← A.parts]
  exact Sweep.facets (Sweep.away A.flat A.wires)

theorem covered_band (A : Raw) (f : Components A.regular → ℕ) (k : ℕ) :
    Covered (Spherical.Fixed.band f (· ≠ k)) := by
  revert f
  rw [← A.parts]
  exact fun f => Sweep.retained A.flat A.wires f k

section
variable (A : Raw) (P : Prescribed.Diagram)
abbrev Painting (w : Web) (c : Paint) := {g // Color w P A.regular A.seams c g}

@[instance_reducible] def enumeration (w : Web) (c : Paint) : Fintype (A.Painting P w c) := by
  let _ := A.finite
  let label : A.Painting P w c → Components A.regular → Fin 3 :=
    fun f i => ⟨f.val i,f.property.1 i⟩
  have inj : Function.Injective label :=
    fun _ _ e => Subtype.ext (funext fun i => congrArg Fin.val (congrFun e i))
  let _ := Finite.of_injective _ inj
  exact Fintype.ofFinite _

def value (w : Web) (c : Paint) (s : Specialization K) : K :=
  let _ := A.enumeration P w c
  ∑ g : A.Painting P w c, Shell.Boundary.value s A.marks g.val

theorem formula (w : Web) (c : Paint) (s : Specialization K) [i : Fintype (A.Painting P w c)] :
    A.value P w c s = ∑ g : A.Painting P w c, Shell.Boundary.value s A.marks g.val := by
  unfold value
  rw [Subsingleton.elim (A.enumeration P w c) i]

end

structure Link (A B : Raw) where
  map : Space ≃ₜ Space
  support : map '' A.support = B.support
  seams : map '' A.seams = B.seams
  top : ∀ u, map (atLevel u 1) = atLevel u 1

namespace Link
variable (h : Link A B)

theorem regular : h.map '' A.regular = B.regular := by
  rw [← A.parts,← B.parts,image_sdiff h.map.injective,h.support,h.seams]

def parts := transfer h.map.isEmbedding h.regular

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

def paints (P : Prescribed.Diagram) (w : Web) (c : Paint) : B.Painting P w c ≃ A.Painting P w c :=
  (Equiv.arrowCongr h.parts.symm (Equiv.refl ℕ)).subtypeEquiv (h.paint w c)

theorem count (f : Components B.regular → ℕ) (k : ℕ) :
    Sweep.euler (Spherical.Fixed.band f (· ≠ k)) =
      Sweep.euler (Spherical.Fixed.band (h.pull f) (· ≠ k)) := by
  refine (homeoEuler _ _ (A.covered_band _ _) (B.covered_band _ _) ?_).symm
  exact h.map.subtype (fun x => by rw [← h.retained,h.map.injective.mem_set_image])

end Link

def colorAt (A : Raw) (f : Components A.regular → ℕ) (x : Space) :=
  if m : x ∈ A.regular then f (atom m) else 0

theorem dot_lemma (A : Raw) (f : Components A.regular → ℕ) :
    A.dots.map (colorAt A f) = A.marks.map (fun x => f (atom x.property)) := by
  simp [dots,List.map_map,Function.comp_def,colorAt]

theorem along {x y : Space} (f : Components B.regular → ℕ)
    (k : Slide (interiorPart B.support B.seams) x y) :
    colorAt B f x = colorAt B f y := by
  obtain ⟨g,p,r,t,m⟩ := k
  have v : Slide B.regular x y := by
    rw [← B.parts]
    exact ⟨g,p,r,t,fun _ h => (m h).1⟩
  have i : x ∈ B.regular := B.parts ▸ (r ▸ (m (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)).1)
  have j : y ∈ B.regular := B.parts ▸ (t ▸ (m (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)).1)
  have u : atom i = atom j := Subtype.ext (connectedComponentIn_eq v.in_component)
  simp only [colorAt,dite_eq_left i,dite_eq_left j,u]

theorem Link.point_value (h : Link A B) (f : Components B.regular → ℕ) (x : Space) :
    colorAt A (h.pull f) x = colorAt B f (h.map x) := by
  by_cases r : x ∈ A.regular
  · simp only [colorAt,dite_eq_left r,dite_eq_left (h.mem.mpr r)]
    exact h.at_point r (h.mem.mpr r) f
  · simp [colorAt,r,h.mem]

theorem Link.dots (h : Link A B) {l m : List Space} (f : Components B.regular → ℕ)
    (d : List.Forall₂ (fun x y =>
      Slide (interiorPart B.support B.seams) (h.map x) y) l m) :
    l.map (colorAt A (h.pull f)) = m.map (colorAt B f) := by
  induction d with
  | nil => rfl
  | cons e _ ih =>
    rw [List.map_cons,List.map_cons,h.point_value,along f e,ih]

theorem Link.invariant (P : Prescribed.Diagram) (h : Link A B) {L : List Space}
    (p : L.Perm B.dots)
    (d : List.Forall₂ (fun x y =>
      Slide (interiorPart B.support B.seams) (h.map x) y) A.dots L)
    (w : Web) (c : Paint) (s : Specialization K) :
    A.value P w c s = B.value P w c s := by
  let _ := A.enumeration P w c
  let _ := B.enumeration P w c
  rw [A.formula,B.formula]
  symm
  apply Fintype.sum_equiv (h.paints P w c)
  intro f
  change Shell.Boundary.value s B.marks f.val =
    Shell.Boundary.value s A.marks (h.pull f.val)
  have y := p.map (colorAt B f.val)
  rw [← h.dots f.val d,dot_lemma,dot_lemma] at y
  have e := (y.symm.map s.x).prod_eq
  unfold Shell.Boundary.value
  rw [funext (h.count f.val)]
  simp only [List.map_map,Function.comp_def] at e ⊢
  rw [e]

theorem read_value (A : Representative P W) (w : Web) (c : Paint) (s : Specialization K) :
    (read A).value P w c s = A.value w c s := by
  let _ := A.enumeration w c
  let _ : Fintype ((read A).Painting P w c) := A.enumeration w c
  rw [Raw.formula,A.formula]
  rfl

theorem invariant (fa : Scene.Foam a) (fb : Scene.Foam b) (k : Scene.Related a b)
    (P : Prescribed.Diagram) (w : Web) (c : Paint) (s : Specialization K) :
    (onScene fa).value P w c s = (onScene fb).value P w c s := by
  obtain ⟨D,u,v,L,r,p⟩ := k
  let h : Link (onScene fa) (onScene fb) := ⟨D.lift 1,u,v,fun _ => D.lift_fixed 1 (.inr rfl)⟩
  apply h.invariant P (L:=L) _ _ w c s
  · rwa [onScene_dots]
  · rw [onScene_dots]
    exact p

theorem value_at (fa : Scene.Foam a) (A : Representative P W) (k : Scene.Related a (scene A))
    (w : Web) (c : Paint) (s : Specialization K) :
    (onScene fa).value P w c s = A.value w c s := by
  obtain ⟨D,u,v,L,r,p⟩ := k
  let h : Link (onScene fa) (read A) := ⟨D.lift 1,u,v,fun _ => D.lift_fixed 1 (.inr rfl)⟩
  rw [← read_value]
  apply h.invariant P (L:=L) r _ w c s
  rw [onScene_dots]
  exact p

end Raw

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
