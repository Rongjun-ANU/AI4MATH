/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellDouble
import JFlat.ShellWebObject

/-! Extending a collared cobordism to an actual closed polyhedral foam.
Use an incoming filling, attach a cylinder and reflect across its far end.
The two product planes cut out the original cobordism in the unit slab. -/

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
open Local (Ordinary)
variable {x : Space} {F G : WebEnd} {a c : Scene} {L M : Set Plane} {r t : ℝ}

def stretch : Space ≃ₜ Space where
  toFun := PL.axis (-1) 4
  invFun x := half 0 (half 1 x)
  left_inv x := by
    ext <;> simp [PL.axis,half,xy,atLevel,PL.up]
    ring
  right_inv x := by
    ext <;> simp [PL.axis,half,xy,atLevel,PL.up]
    ring
  continuous_toFun := by unfold PL.axis xy atLevel PL.up; fun_prop
  continuous_invFun := (half 0).continuous.comp (half 1).continuous

theorem stretch_wires (p : Wires S) : Wires (stretch '' S) := by
  induction p with
  | nil => rw [image_empty]; exact .nil
  | cons q _ ih =>
    obtain ⟨x,y,rfl⟩ := q
    have e : stretch '' Between x y = Between (stretch x) (stretch y) := by
      rw [Between,Between,image_image]
      apply EqOn.image_eq
      intro s _
      ext <;> simp [stretch,PL.axis,PL.Cone.ray,PL.up,xy,atLevel]
      ring
    rw [image_union,e]
    exact .cons ⟨_,_,rfl⟩ ih

def enclosure (S T : Set Space) (M : Set Plane) :=
  stretch '' doubleSet (paste (paste S T) (bandAt M))

theorem in_image (e : Space ≃ₜ Space) (S : Set Space) (x : Space) :
    x ∈ e '' S ↔ e.symm x ∈ S := by
  rw [← e.injective.mem_set_image (s:=S) (a:=e.symm x), e.apply_symm_apply]

theorem split_enclosure (s : S ⊆ slab) (t : T ⊆ slab) (M : Set Plane)
    (h : PL.up x ≤ 2) : x ∈ enclosure S T M ↔
      (slideBy 1 x ∈ S ∨ x ∈ T) ∨ (1 ≤ PL.up x ∧ xy x ∈ M) := by
  have sub : bandAt M ⊆ slab := fun _ e => e.1
  rw [enclosure,in_image]
  change half 0 (half 1 x) ∈ _ ↔ _
  rw [← low_part (paste_slab (paste_slab s t) sub) (by rw [high,high]; linarith)]
  have l : (half 0).symm (half 1 x) = slideBy 1 x := by
    ext <;> simp [half,slideBy,atLevel,xy,PL.up]
    ring
  simp only [paste,mem_union,in_image,Homeomorph.symm_apply_apply,l]
  have q : (half 1).symm (half 0 (half 1 x)) ∈ slab ↔ 1 ≤ PL.up x := by
    change PL.up _ ∈ Icc (0:ℝ) 1 ↔ _
    rw [low,high,high,mem_Icc]
    constructor <;> intro i
    · linarith [i.1]
    · constructor <;> linarith
  exact or_congr Iff.rfl (and_congr q Iff.rfl)

structure Slices (B T : Set Space) (L M : Set Plane) : Prop where
  cut : B ∩ slab = T
  bottom : ∃ ε : ℝ, 0 < ε ∧ ∀ x, PL.up x ∈ Ioo (-ε) ε → (x ∈ B ↔ xy x ∈ L)
  top : ∃ ε : ℝ, 0 < ε ∧ ∀ x, PL.up x ∈ Ioo (1-ε) (1+ε) → (x ∈ B ↔ xy x ∈ M)

theorem slices (s : S ⊆ slab) (t : T ⊆ slab) {u v : ℝ}
    (r₀ : 0 < r) (r₁ : r ≤ 1) (t₀ : 0 < u) (t₁ : u ≤ 1)
    (v₀ : 0 < v) (v₁ : v ≤ (1:ℝ)) (j : Collar true r S L)
    (b : Collar false u T L) (q : Collar true v T M) :
    Slices (enclosure S T M) T L M := by
  have aux : ∀ x, PL.up x ∈ Ioo (-r) u → (x ∈ enclosure S T M ↔ xy x ∈ L) := by
    intro x h
    have z := h.1
    have w := h.2
    have y : PL.up (slideBy 1 x) = PL.up x + 1 := rfl
    rw [split_enclosure s t M (by linarith),or_iff_left (show ¬(1 ≤ PL.up x ∧ xy x ∈ M) from fun l => by linarith [l.1])]
    rcases le_or_gt (PL.up x) 0 with d | d
    · have k : slideBy 1 x ∈ slab := by
        change PL.up _ ∈ Icc (0:ℝ) 1
        rw [y]; constructor <;> linarith
      rw [j _ k (by change 1 - PL.up _ ≤ r; linarith)]
      exact or_iff_left_iff_imp.mpr (fun a => (b _ (t a) (show PL.up x ≤ u by linarith)).mp a)
    · have k : x ∈ slab := ⟨d.le,w.le.trans t₁⟩
      have n : slideBy 1 x ∉ S := fun a => by linarith [show PL.up (slideBy 1 x) ≤ 1 from (s a).2]
      rw [or_iff_right n,b _ k (show PL.up x ≤ u by linarith)]
  have roof : ∀ x, PL.up x ∈ Ioo (1-v) (1+v) → (x ∈ enclosure S T M ↔ xy x ∈ M) := by
    intro x h
    have z := h.1
    have w := h.2
    have n : slideBy 1 x ∉ S := fun a => by linarith [show PL.up x + 1 ≤ 1 from (s a).2]
    rw [split_enclosure s t M (by linarith),or_iff_right n]
    rcases le_or_gt (PL.up x) 1 with d | d
    · have k : x ∈ slab := ⟨show 0 ≤ PL.up x by linarith,d⟩
      rw [q _ k (show 1-PL.up x ≤ v by linarith)]
      exact or_iff_left_iff_imp.mpr And.right
    · have a : x ∉ T := fun m => d.not_ge (t m).2
      rw [or_iff_right a,and_iff_right d.le]
  refine ⟨?_,⟨min r u,lt_min r₀ t₀,fun x h => aux _ ⟨lt_of_le_of_lt
    (neg_le_neg (min_le_left _ _)) h.1,h.2.trans_le (min_le_right _ _)⟩⟩,v,v₀,roof⟩
  ext x
  constructor
  · rintro ⟨h,m⟩
    have z : 0 ≤ PL.up x := m.1
    have w : PL.up x ≤ 1 := m.2
    rcases (split_enclosure s t M (by linarith)).mp h with (g|g)|g
    · have a : PL.up x + 1 ≤ 1 := (s g).2
      exact (b _ m (show PL.up x ≤ u by linarith)).mpr ((aux x ⟨by linarith,by linarith⟩).mp h)
    · exact g
    · exact (q _ m (show 1 - PL.up x ≤ v by linarith [g.1])).mpr g.2
  · intro h
    exact ⟨(split_enclosure s t M (by linarith [show PL.up x ≤ 1 from (t h).2])).mpr
      (.inl (.inr h)),t h⟩

structure ClosedOn (B Z : Set Space) (D : List Space) : Prop where
  full : PL.Polyhedral B
  compact : IsCompact B
  graph : Wires Z
  singular : Z ⊆ B
  neighborhoods : ∀ x ∈ B, Ordinary B Z x
  distinct : D.Nodup
  marks : ∀ x ∈ D, x ∈ B \ Z

def StraightCut (a : Scene) (F G : WebEnd) :=
  ∃ B Z, ClosedOn B Z a.dots ∧ Slices B a.body F.1 G.1 ∧ Slices Z a.seam F.2 G.2

theorem floor_pos (p : EdgeAt false c emptyEnd) {x : Space} (h : x ∈ c.body) :
    0 < PL.up x := by
  obtain ⟨r,u,_,g,_⟩ := p
  by_contra! k
  exact ((g x (c.inside h) (show PL.up x ≤ r from k.trans u.le)).mp h).elim

theorem stack_pos (p : ∀ x ∈ c.body, 0 < PL.up x) (a : Scene) {x : Space}
    (m : x ∈ (c.stack a).body) : 0 < PL.up x := by
  rcases m with ⟨y,k,rfl⟩|⟨y,k,rfl⟩
  · rw [high]; linarith [p y k]
  · rw [high]; linarith [show 0 ≤ PL.up y from (a.inside k).1]

theorem cap (fc : Foam c) (lo : EdgeAt false c emptyEnd) (hi : EdgeAt true c F)
    (fa : Foam a) (b : EdgeAt false a F) (q : EdgeAt true a G)
    (f : Foam (cylinder F)) (g : Foam (cylinder G)) : StraightCut a F G := by
  let d := (c.stack a).stack (cylinder G)
  have fd : Foam d := (fc.stack fa hi b f).stack g (q.top _) (tube _ _) g
  have pos : ∀ x ∈ d.body, 0 < PL.up x := fun _ h =>
    stack_pos (fun _ k => stack_pos (fun _ v => floor_pos lo v) a k) (cylinder G) h
  have roof : Collar true (1/4) d.body G.1 ∧ Collar true (1/4) d.seam G.2 := by
    have step : ∀ {S : Set Space} {L : Set Plane}, S ⊆ slab →
        Collar true (1/4) (paste S (bandAt L)) L := by
      intro S L m x v z
      change 1-PL.up x ≤ 1/4 at z
      have h : (half 1).symm x ∈ slab := by
        change PL.up _ ∈ Icc (0:ℝ) 1
        rw [low]
        exact ⟨by linarith,by linarith [show PL.up x ≤ 1 from v.2]⟩
      have e := upper (T:=bandAt L) m
        (show 0 < PL.up ((half 1).symm x) by rw [low]; linarith)
      rw [Homeomorph.apply_symm_apply] at e
      exact e.symm.trans (and_iff_right h)
    exact ⟨step (c.stack a).inside,step (c.stack a).graph⟩
  obtain ⟨r,r₀,r₁,j,k⟩ := hi
  obtain ⟨u,u₀,u₁,j',k'⟩ := b
  obtain ⟨v,v₀,v₁,j'',k''⟩ := q
  have body := slices c.inside a.inside r₀ r₁ u₀ u₁ v₀ v₁ j j' j''
  have seam := slices c.graph a.graph r₀ r₁ u₀ u₁ v₀ v₁ k k' k''
  have ph : PL.Polyhedral (doubleSet d.body) := .join fd.flat (fd.flat.axis_image 2 (-1))
  have pw : PL.Polyhedral (stretch '' doubleSet d.body) := ph.axis_image (-1) 4
  refine ⟨_,_,⟨pw,(PL.Cone.uniform pw 0).1,stretch_wires (double_wires fd.wires),
    image_mono (union_subset_union fd.internal (image_mono fd.internal)),?_,fa.distinct,?_⟩,
    body,seam⟩
  · rintro _ ⟨x,m,rfl⟩
    exact carry (double_ordinary fd g pos roof.1 roof.2 m) stretch
      (Filter.Eventually.of_forall fun y => stretch.injective.mem_set_image.symm)
      stretch.injective.mem_set_image.symm
  · intro x h
    have j := (a.valid _ h).1
    have l := a.inside j.1
    exact ⟨(show x ∈ enclosure c.body a.body G.1 ∩ slab by rw [body.cut]; exact j.1).1,
      fun e => j.2 (seam.cut ▸ (show x ∈ enclosure c.seam a.seam G.2 ∩ slab from ⟨e,l⟩))⟩

end Scene

namespace WebObject
variable {G H : Oriented} {a : Scene} {V : Arrow G H}

/-- The required filling is automatic when the source is empty. -/
theorem Arrow.closed (C : Arrow empty G) (m : Arrow.Represents a V) :
    Scene.StraightCut a G.forget.val H.forget.val := by
  obtain ⟨c,f,p,q,_⟩ := Arrow.represented C
  exact Scene.cap f p q m.1 m.2.1 m.2.2.1 G.forget.property H.forget.property

theorem Arrow.half_closed {X : Arrow empty H} (m : Arrow.Represents a X) :
    Scene.StraightCut a emptyEnd H.forget.val :=
  Arrow.closed (Arrow.identity empty) m

end WebObject

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
