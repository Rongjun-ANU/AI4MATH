/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellSlabPaste

/-! Continuous boundary-relative isotopies on the slab. No
affineness hypothesis is made on the endpoint. The external
Euler input only concerns homeomorphic compact convex unions. -/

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

def HomeoEuler := ∀ S T : Set Space, Covered S → Covered T → (S ≃ₜ T) →
  Sweep.euler S = Sweep.euler T

/-- This relation uses dot paths and the ambient slab isotopy
alone, without the endpoint condition of Motion. -/
def full (A B : Representative P W) := Scene.Related (scene A) (scene B)

abbrev FullClass (P : Prescribed.Diagram) (W : Set Plane) := Quot (@full P W)

def toFull : Classes P W → FullClass P W := Quot.lift (Quot.mk full)
  (fun _ _ e => Quot.sound (scene_map e))

def carrier : FullClass P W → Scene.Classes :=
  Quot.lift (fun A => Quot.mk Scene.Related (scene A)) (fun _ _ e => Quot.sound e)

theorem carrier_full (X : Classes P W) : carrier (toFull X) = forget X := by
  induction X using Quot.inductionOn
  rfl

structure Bridge (A B : Representative P W) where
  map : Space ≃ₜ Space
  support : map '' A.support = B.support
  seams : map '' A.seams = B.seams
  top : ∀ u, map (atLevel u 1) = atLevel u 1

namespace Bridge
variable (h : Bridge A B)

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

def paints (w : Web) (c : Paint) : B.Painting w c ≃ A.Painting w c :=
  (Equiv.arrowCongr h.parts.symm (Equiv.refl ℕ)).subtypeEquiv (h.paint w c)

theorem count (t : HomeoEuler) (f : Components B.regular → ℕ) (k : ℕ) :
    Sweep.euler (Spherical.Fixed.band f (· ≠ k)) =
      Sweep.euler (Spherical.Fixed.band (h.pull f) (· ≠ k)) := by
  refine (t _ _ (A.retained _ _) (B.retained _ _) ?_).symm
  exact h.map.subtype (fun x => by rw [← h.retained,h.map.injective.mem_set_image])

end Bridge

def colorAt (A : Representative P W) (f : Components A.regular → ℕ) (x : Space) :=
  if m : x ∈ A.regular then f (atom m) else 0

theorem dot_lemma (A : Representative P W) (f : Components A.regular → ℕ) :
    (scene A).dots.map (colorAt A f) = A.marks.map (fun x => f (atom x.property)) := by
  simp [scene,List.map_map,Function.comp_def,colorAt]

theorem along {x y : Space} (f : Components B.regular → ℕ)
    (k : Slide (interiorPart (scene B).body (scene B).seam) x y) :
    colorAt B f x = colorAt B f y := by
  have e : interiorPart (scene B).body (scene B).seam = middle B := by
    change (B.support \ B.seams) ∩ {x | PL.up x ∈ Ioo (0:ℝ) 1} = middle B
    rw [B.parts]
    rfl
  rw [e] at k
  obtain ⟨g,p,r,t,m⟩ := k
  have b : x ∈ middle B := r ▸ m (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  have c : y ∈ middle B := t ▸ m (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  have u := (freely b c).mp ⟨g,p,r,t,m⟩
  simp only [colorAt,dite_eq_left b.1,dite_eq_left c.1,u]

theorem Bridge.point_value (h : Bridge A B) (f : Components B.regular → ℕ) (x : Space) :
    colorAt A (h.pull f) x = colorAt B f (h.map x) := by
  by_cases r : x ∈ A.regular
  · simp only [colorAt,dite_eq_left r,dite_eq_left (h.mem.mpr r)]
    exact h.at_point r (h.mem.mpr r) f
  · simp [colorAt,r,h.mem]

theorem Bridge.dots (h : Bridge A B) {l m : List Space} (f : Components B.regular → ℕ)
    (d : List.Forall₂ (fun x y =>
      Slide (interiorPart (scene B).body (scene B).seam) (h.map x) y) l m) :
    l.map (colorAt A (h.pull f)) = m.map (colorAt B f) := by
  induction d with
  | nil => rfl
  | cons e _ ih =>
    rw [List.map_cons,List.map_cons,h.point_value,along f e,ih]

theorem Bridge.invariant (h : Bridge A B) (t : HomeoEuler) {L : List Space}
    (p : L.Perm (scene B).dots)
    (d : List.Forall₂ (fun x y =>
      Slide (interiorPart (scene B).body (scene B).seam) (h.map x) y) (scene A).dots L)
    (w : Web) (c : Paint) (s : Specialization K) :
    A.value w c s = B.value w c s := by
  let _ := A.enumeration w c
  let _ := B.enumeration w c
  rw [A.formula,B.formula]
  symm
  apply Fintype.sum_equiv (h.paints w c)
  intro f
  change Shell.Boundary.value s B.marks f.val =
    Shell.Boundary.value s A.marks (h.pull f.val)
  have y := p.map (colorAt B f.val)
  rw [← h.dots f.val d,dot_lemma,dot_lemma] at y
  have e := (y.symm.map s.x).prod_eq
  unfold Shell.Boundary.value
  rw [funext (h.count t f.val)]
  simp only [List.map_map,Function.comp_def] at e ⊢
  rw [e]

theorem full_invariant (t : HomeoEuler) (e : full A B)
    (w : Web) (c : Paint) (s : Specialization K) : A.value w c s = B.value w c s := by
  obtain ⟨D,r,m,L,p,g⟩ := e
  let h : Bridge A B := ⟨D.lift 1,r,m,fun _ => D.lift_fixed 1 (.inr rfl)⟩
  exact h.invariant t p g w c s

def fullValue (t : HomeoEuler) (w : Web) (c : Paint) (s : Specialization K) :
    FullClass P W → K :=
  Quot.lift (fun A => A.value w c s) (fun _ _ e => full_invariant t e w c s)

theorem factors (t : HomeoEuler) (w : Web) (c : Paint) (s : Specialization K) (X : Classes P W) :
    fullValue t w c s (toFull X) = coordinate w c s (classes X) := by
  induction X using Quot.inductionOn
  rfl

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab

/-! The relation on slab scenes is already an equivalence. In particular
the quotient on representatives embeds into the quotient on scenes. -/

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

namespace Isotopy
variable (D E : Isotopy)

def reverse : Isotopy where
  stage t := (D.stage t).symm
  direct := D.inverse
  inverse := D.direct
  start x := (D.stage (clip 0)).symm_apply_eq.mpr (D.start x).symm
  fixed t := both (D.fixed t)

theorem reverse_lift (t : ℝ) : D.reverse.lift t = (D.lift t).symm := by
  ext x : 1
  rfl

def follow : Isotopy where
  stage t := (D.stage t).trans (E.stage t)
  direct := E.direct.comp (continuous_fst.prodMk D.direct)
  inverse := D.inverse.comp (continuous_fst.prodMk E.inverse)
  start x := by simp [D.start,E.start]
  fixed t x h := by simp [D.fixed t x h,E.fixed t x h]

theorem follow_lift (t : ℝ) : (D.follow E).lift t = (D.lift t).trans (E.lift t) := by
  apply Homeomorph.ext
  intro x
  rw [Homeomorph.trans_apply]
  by_cases m : x ∈ slab
  · rw [(D.follow E).lift_in t m,D.lift_in t m,E.lift_in t (D.stage (clip t) ⟨x,m⟩).2]
    rfl
  · rw [(D.follow E).lift_out t m,D.lift_out t m,E.lift_out t m]

theorem inside_map (a : D.lift 1 '' S = T) (b : D.lift 1 '' Z = U) :
    MapsTo (D.lift 1) (interiorPart S Z) (interiorPart T U) := by
  rintro x ⟨⟨s,n⟩,m⟩
  change 0 < PL.up x ∧ PL.up x < 1 at m
  refine ⟨⟨a ▸ mem_image_of_mem _ s,by rwa [← b,(D.lift 1).injective.mem_set_image]⟩,?_⟩
  have t : D.lift 1 x ∈ slab := D.lift_slab 1 ▸ mem_image_of_mem (D.lift 1)
    (show x ∈ slab from ⟨m.1.le,m.2.le⟩)
  have ne : ¬Boundary (D.lift 1 x) := by
    intro r
    have k := (D.lift 1).injective (D.lift_fixed 1 r)
    rw [k] at r
    exact r.elim m.1.ne' m.2.ne
  exact ⟨lt_of_le_of_ne t.1 (fun h => ne (.inl h.symm)),
    lt_of_le_of_ne t.2 (fun h => ne (.inr h))⟩

end Isotopy

namespace Scene
variable {a b c : Scene}

theorem back {S T : Set Space} {g : Space ≃ₜ Space} (e : g '' S = T) :
    g.symm '' T = S := by
  rw [← e,image_image]
  simp

theorem Related.symm (h : Related a b) : Related b a := by
  obtain ⟨D,k,r,l,m,p⟩ := h
  have t : D.reverse.lift 1 '' b.body = a.body := by rw [D.reverse_lift]; exact back k
  have u : D.reverse.lift 1 '' b.seam = a.seam := by rw [D.reverse_lift]; exact back r
  have s : List.Forall₂ (fun x y =>
      Slide (interiorPart a.body a.seam) (D.reverse.lift 1 x) y) l a.dots := by
    clear m
    generalize a.dots = L at p ⊢
    induction p with
    | nil => exact .nil
    | cons e _ ih =>
      apply List.Forall₂.cons _ ih
      have j := e.symm.move (D.reverse.lift 1).continuous (D.reverse.inside_map t u)
      simpa [D.reverse_lift] using j
  obtain ⟨v,q,z⟩ := List.perm_comp_forall₂ m.symm s
  exact ⟨_,t,u,v,z,q⟩

theorem Related.trans (h : Related a b) (g : Related b c) : Related a c := by
  obtain ⟨D,k,r,l,m,p⟩ := h
  obtain ⟨E,t,u,j,z,n⟩ := g
  obtain ⟨v,y,i⟩ := List.perm_comp_forall₂ m n
  refine ⟨D.follow E,?_,?_,v,i.trans z,?_⟩
  · rw [D.follow_lift]
    change (E.lift 1 ∘ D.lift 1) '' a.body = c.body
    rw [Set.image_comp,k,t]
  · rw [D.follow_lift]
    change (E.lift 1 ∘ D.lift 1) '' a.seam = c.seam
    rw [Set.image_comp,r,u]
  rw [D.follow_lift]
  clear m i
  generalize a.dots = L at p ⊢
  induction p generalizing v with
  | nil => cases y; exact .nil
  | cons h _ ih =>
    cases y with
    | cons e q =>
      exact .cons ((h.move (E.lift 1).continuous (E.inside_map t u)).trans e) (ih _ q)

theorem equivalence : Equivalence Related := ⟨same,Related.symm,Related.trans⟩

theorem exact_iff : Quot.mk Related a = Quot.mk Related b ↔ Related a b := by
  let s : Setoid Scene := ⟨Related,equivalence⟩
  exact ⟨fun t => @Quotient.exact _ s _ _ t,Quot.sound⟩

end Scene

theorem carrier_inj : Function.Injective (@carrier P W) := by
  intro a b
  induction a using Quot.inductionOn with
  | _ A =>
    induction b using Quot.inductionOn with
    | _ B =>
      intro e
      exact Quot.sound ((Scene.exact_iff (a:=scene A) (b:=scene B)).mp e)

theorem same_scene (t : HomeoEuler)
    (h : Quot.mk Scene.Related (scene A) = Quot.mk Scene.Related (scene B))
    (w : Web) (c : Paint) (s : Specialization K) :
    A.value w c s = B.value w c s :=
  full_invariant t (Scene.exact_iff.mp h) w c s

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab

/-! The class of the constructed half-foam under continuous slab isotopies.
The same representative works for all boundary colorings. -/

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

open Exhaust Cells
open JFlat.Disk.Unbounded.Shell.Boundary
variable {w : Web} {p : Path}

def Formula (t : HomeoEuler) (P : Prescribed.Diagram) (w : Web) (p : Path) (W : Set Plane) :=
  ∀ ds ∈ dots (p.countP fun z => z.r.length == 2),
    ∃ A : Representative P W, A.marks.length = ds.sum ∧
      (∃ F G, Extension P W A.support A.seams A.regular F G ∧
        CellularModel P W A.support A.seams F G) ∧
      Nonempty (Unbounded.Piece w p ≃ Components A.regular) ∧
      ∀ f, Tait w f → ∃ c, (∀ i ∈ edges w, hue c i = f i) ∧
        (Passes p f ↔ ∃! g, Color w P A.regular A.seams c g) ∧
        (Passes p f → (Word.mk p ds).deg =
          2 * (A.marks.length : ℤ) - 2 * Sweep.euler A.support - Sweep.euler A.seams) ∧
        (∀ g, Color w P A.regular A.seams c g → ∀ k < 3,
          Sweep.euler (Spherical.Fixed.band g (· ≠ k)) = Disk.euler p c k) ∧
        ∀ {K : Type} [Field K] (s : Specialization K),
          let v := fullValue t w c s (Quot.mk full A)
          v = s.coordinate p c ds ∧
          (Passes p f → v = s.product c p ds) ∧ (¬Passes p f → v = 0)

theorem on_full (t : HomeoEuler) (r : ClassFormula P w p W) : Formula t P w p W := by
  intro ds u
  obtain ⟨A,a,b,d,h⟩ := r ds u
  refine ⟨A,a,b,d,?_⟩
  intro f g
  obtain ⟨c,i,j,k,l,m⟩ := h f g
  refine ⟨c,i,j,k,l,?_⟩
  intro K inst s
  exact m s

theorem framed (t : HomeoEuler) (d : Prescribed.PlaneDrawing P w W)
    {b : Bool} {h : ℝ} {R : Sketch} (m : Prescribed.Positioned h P R)
    (a : Framed w b p R (Prescribed.put h '' W)) : Formula t P w p W := by
  obtain ⟨A,Z,u,v⟩ := a.stack
  have r := Standard.realizes (m.half u v)
  rw [Prescribed.project m.pos (fun x i => m.fits x (d.subset i))] at r
  exact on_full t (on_quotient (r.cellular d.plan d.finite))

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
