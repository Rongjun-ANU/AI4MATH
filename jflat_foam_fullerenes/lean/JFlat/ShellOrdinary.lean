/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellNeighborhood
import JFlat.RadialBoundaryHomeo

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)

theorem Neighborhood.local_map {Y : Type} [TopologicalSpace Y] {L : Set Y} {a : Y}
    (n : Neighborhood S x L a) (e : Space ≃ₜ Space)
    (h : ∀ᶠ y in 𝓝 x, y ∈ S ↔ e y ∈ T) : Neighborhood T (e x) L a := by
  obtain ⟨X,t,p,i,j,b,c,r,k⟩ := n
  obtain ⟨A,g,d,q⟩ := mem_nhds_iff.mp h
  let U : Set S := Subtype.val ⁻¹' A
  let W : Set T := (e.symm ∘ Subtype.val) ⁻¹' A
  have o : IsOpen U := d.preimage continuous_subtype_val
  have l : IsOpen W := d.preimage (e.symm.continuous.comp continuous_subtype_val)
  let m : U ≃ₜ W := {
    toFun y := ⟨⟨e y.val.val,(g y.property).mp y.val.property⟩,by
      change e.symm (e _) ∈ A
      rw [e.symm_apply_apply]
      exact y.property⟩
    invFun z := ⟨⟨e.symm z.val.val,(g z.property).mpr (by
      rw [Function.comp_apply,e.apply_symm_apply]
      exact z.val.property)⟩,z.property⟩
    left_inv := fun y => Subtype.ext (Subtype.ext (e.symm_apply_apply _))
    right_inv := fun y => Subtype.ext (Subtype.ext (e.apply_symm_apply _))
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let F := i ⁻¹' U
  have w : IsOpen F := o.preimage b.continuous
  have u : MapsTo i F U := fun _ a => a
  have pf : p ∈ F := by
    change (i p).val ∈ A
    rwa [r]
  exact ⟨F,inferInstance,⟨p,pf⟩,_,_,
    l.isOpenEmbedding_subtypeVal.comp (m.isOpenEmbedding.comp (b.restrict u w)),
    c.comp w.isOpenEmbedding_subtypeVal,congrArg e r,k⟩

theorem StandardPoint.local_map (h : StandardPoint S Z x) (e : Space ≃ₜ Space)
    (m : ∀ᶠ y in 𝓝 x, y ∈ S ↔ e y ∈ T) (a : x ∈ Z ↔ e x ∈ V) :
    StandardPoint T V (e x) := by
  rcases h with ⟨u,v⟩|⟨s,b,c,g⟩
  · exact .inl ⟨mt a.mpr u,v.local_map e m⟩
  · exact .inr ⟨s,b,c.trans (not_congr a),g.local_map e m⟩

open JFlat.Disk.Unbounded.Shell.Boundary
theorem physical (D : StackProof w b₀ p R A V Z) (t : Charted A V Z)
    {L : Camera 1} (d : Clear L R) (y : Space)
    (m : y ∈ (L.along p).collared (region A all)) (h : PL.up y < 4) :
    StandardPoint ((L.along p).collared (region A all)) ((L.along p).collared Z) y := by
  let C := L.along p
  have b := d.ready D.toRealization
  have a := Camera.radius_pos p
  have g := (D.wires.part all).2
  have v : V ⊆ showAt all R := by
    intro x k
    obtain ⟨u,_,o⟩ := D.graph.vertices x k
    exact Shell.sub _ _ (o u.1 (by simp [labels]))
  have line : level V (radius p) = Z ∩ level (showAt all R) (radius p) := by
    apply Subset.antisymm
    · rintro _ ⟨x,i,rfl⟩
      exact ⟨(D.parts.rim x (g x (v i))).mpr i,_,v i,rfl⟩
    · rintro _ ⟨i,x,k,rfl⟩
      exact ⟨_,(D.parts.rim x (g x k)).mp i,rfl⟩
  let F := C.homeo a b g
  obtain ⟨x,j⟩ := F.surjective ⟨y,m⟩
  have ey : C.extend x.val = y := congrArg Subtype.val j
  have l := (C.extend_lt a b g x.property).mp (by rwa [ey])
  have u := Sectioned.longer t D.layers.full (D.graph.sphere D.wires)
  have e : Beam.height (A.levels all) = radius p := by
    simp [Beam.height,Tape.levels,arrange,D.layers.length,radius]
  have r : Beam.boundary (A.core all) (A.levels all) = showAt all R := D.layers.outer
  rw [e,r] at u
  have k := (u x.val x.property l).forward (V:=C.collared Z) F x.property
    (C.extend_mem a b g D.parts.inside v line x.property)
  exact (show (F x).val = y from ey) ▸ k

end Joint
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

/-- The product test applies to the support and to its seams. -/
structure Product (S : Set Space) (P : Set PL.Plane) : Prop where
  bound : ∀ y ∈ S, PL.up y ≤ 4
  fiber : ∀ y, 3 ≤ PL.up y → PL.up y ≤ 4 → (y ∈ S ↔ xy y ∈ P)

theorem products (D : StackProof w b₀ p R A V Z) (d : Clear L₁ R) :
    Product ((L₁.along p).collared (region A all)) (L₁.diagram (showAt all R)) ∧
    Product ((L₁.along p).collared Z) (L₁.diagram V) := by
  have H := d.ready D.toRealization
  have a (x) (m : x ∈ (L₁.along p).collared (region A all)) :=
    ((L₁.along p).positive_height H.inside m).2
  refine ⟨⟨a,?_⟩,⟨fun x m => a x ((L₁.along p).mono D.parts.inside m),?_⟩⟩
  · intro x l h
    rw [← L₁.common R p]
    exact H.product (u:=xy x) l h
  · intro x l h
    exact d.seams D (u:=xy x) l h

theorem west (h : Product T P₀) (l : PL.up x < 4) :
    x ∈ S ↔ x ∈ Shell.Boundary.joint S T := by
  refine ⟨Or.inl,?_⟩
  rintro (m|⟨y,k,rfl⟩)
  · exact m
  · change 8-PL.up y < 4 at l
    linarith [h.bound _ k]

theorem east (h : Product S P₀) (l : PL.up x < 4) :
    x ∈ T ↔ mirror x ∈ Shell.Boundary.joint S T := by
  refine ⟨fun k => Or.inr ⟨x,k,rfl⟩,?_⟩
  rintro (m|⟨y,k,e⟩)
  · have a := h.bound _ m
    change 8-PL.up x ≤ 4 at a
    linarith
  · exact mirror.injective e ▸ k

theorem middle (s : Product S P₀) (t : Product T P₀) (a : 3 ≤ PL.up x) (b : PL.up x ≤ 5) :
    x ∈ Shell.Boundary.joint S T ↔ xy x ∈ P₀ := by
  constructor
  · rintro (m|⟨y,k,rfl⟩)
    · exact (s.fiber _ a (s.bound _ m)).mp m
    · change 8 - PL.up y ≤ 5 at b
      exact (t.fiber _ (by linarith) (t.bound _ k)).mp k
  · intro m
    rcases le_total (PL.up x) 4 with h|h
    · exact .inl ((s.fiber _ a h).mpr m)
    · refine .inr ⟨mirror.symm x,?_,mirror.apply_symm_apply x⟩
      apply (t.fiber _ _ _).mpr
      · exact m
      · change 3 ≤ 8 - PL.up x; linarith
      · change 8 - PL.up x ≤ 4; linarith

theorem near_lower (h : PL.up x < 4) : ∀ᶠ y in 𝓝 x, PL.up y < 4 :=
  ((show Continuous PL.up by unfold PL.up; fun_prop).tendsto x).eventually (gt_mem_nhds h)

def shift : Space ≃ₜ Space := Homeomorph.addRight (0,0,(1:ℝ)/2)

theorem shift_up (x : Space) : PL.up (shift x) = PL.up x + 1/2 := rfl

theorem middle_model (s : Product S P₀) (t : Product T P₀)
    (z : Product Z P₁) (v : Product V P₁) (a : PL.up x = 4) (m : x ∈ Shell.Boundary.joint S T)
    (u : ∀ y ∈ S, PL.up y < 4 → StandardPoint S Z y) :
    StandardPoint (Shell.Boundary.joint S T) (Shell.Boundary.joint Z V) x := by
  let y := shift.symm x
  have r : shift y = x := shift.apply_symm_apply _
  have e := shift_up y
  rw [r,a] at e
  have d (p : Space) (l : 3 ≤ PL.up p) (h : PL.up p ≤ 4)
      {A B : Set Space} {P : Set PL.Plane} (i : Product A P) (j : Product B P) :
      p ∈ A ↔ shift p ∈ Shell.Boundary.joint A B := by
    rw [i.fiber _ l h,middle i j (by rw [shift_up]; linarith) (by rw [shift_up]; linarith)]
    change xy p ∈ P ↔ xy (p+(0,0,(1:ℝ)/2)) ∈ P
    simp [xy]
  have l : 3 < PL.up y := by linarith
  have h : PL.up y < 4 := by linarith
  have b := (d y l.le h.le s t).mpr (r.symm ▸ m)
  have c : Continuous PL.up := by unfold PL.up; fun_prop
  rw [← r]
  refine (u y b h).local_map shift ?_ (d y l.le h.le z v)
  filter_upwards [(c.tendsto y).eventually (lt_mem_nhds l),near_lower h] with p k o
  exact d p k.le o.le s t

theorem reflected (s : Product S P₀) (t : Product T P₀)
    (z : Product Z P₁) (v : Product V P₁)
    (u : ∀ y ∈ S, PL.up y < 4 → StandardPoint S Z y)
    (w : ∀ y ∈ T, PL.up y < 4 → StandardPoint T V y)
    (m : x ∈ Shell.Boundary.joint S T) :
    StandardPoint (Shell.Boundary.joint S T) (Shell.Boundary.joint Z V) x := by
  rcases lt_trichotomy (PL.up x) 4 with h|h|h
  · exact (u x ((west t h).mpr m) h).local_map (Homeomorph.refl _)
      ((near_lower h).mono fun _ j => west t j) (west v h)
  · exact middle_model s t z v h m u
  · let y := mirror.symm x
    have a : mirror y = x := mirror.apply_symm_apply _
    have k : PL.up y < 4 := by change 8-PL.up x < 4; linarith
    have g := (east s k).mpr (a.symm ▸ m)
    rw [← a]
    exact (w _ g k).local_map mirror ((near_lower k).mono fun _ j => east s j) (east z k)

end Joint
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

def half (L : Camera 1) (p : Path) (A : Tape) := (L.along p).collared (region A all)
def threads (L : Camera 1) (p : Path) (Z : Set Space) := (L.along p).collared Z

/-- The closed extension has an ordinary neighborhood at each of its
points, with the indicated singular and regular loci. -/
structure Classified (S Z : Set Space) : Prop where
  flat : PL.Polyhedral S
  compact : IsCompact S
  graph : Wires Z
  inside : Z ⊆ S
  charts : ∀ x ∈ S, StandardPoint S Z x

theorem mirror_wires (m : Wires S) : Wires (mirror '' S) := by
  induction m with
  | nil => rw [image_empty]; exact .nil
  | cons q _ ih =>
    obtain ⟨a,b,rfl⟩ := q
    have e : mirror '' Between a b = Between (mirror a) (mirror b) := by
      rw [Between,Between,image_image]
      congr 1
      funext t
      ext <;> simp [mirror,ray,PL.up,xy,atLevel]
      ring
    rw [image_union,e]
    exact .cons ⟨_,_,rfl⟩ ih

theorem close_pair (d : Clear L₁ R)
    (D : StackProof w b₀ p R A V Z) (c : Charted A V Z)
    (E : StackProof w b₁ q₀ R N V W) (k : Charted N V W) :
    Joined (half L₁ p A) (half L₁ q₀ N) (L₁.diagram (showAt all R)) ∧
    Classified (Shell.Boundary.joint (half L₁ p A) (half L₁ q₀ N))
      (Shell.Boundary.joint (threads L₁ p Z) (threads L₁ q₀ W)) ∧
    threads L₁ p Z ∩ mirror '' threads L₁ q₀ W = lid (L₁.diagram V) ∧
    (L₁.along p).collared (openPart A Z) ∩ mirror '' (L₁.along q₀).collared (openPart N W) =
      lid (L₁.diagram (showAt all R \ V)) := by
  have j := d.glue D.toRealization E.toRealization
  have f := j.first.join (mirror_poly j.second)
  obtain ⟨s,y⟩ := products D d
  obtain ⟨t,l⟩ := products E d
  refine ⟨j,⟨f,(PL.Cone.uniform f 0).1,?_,?_,?_⟩,d.seam_contact D E,d.regular_contact D E⟩
  · exact .join (Lift.wires D (d.ready D.toRealization))
      (mirror_wires (Lift.wires E (d.ready E.toRealization)))
  · exact union_subset_union ((L₁.along p).mono D.parts.inside)
      (image_mono ((L₁.along q₀).mono E.parts.inside))
  · exact fun x m => reflected s t y l (physical D c d) (physical E k d) m

/-- A single chart for every path on a common drawing. The dots, the
collared sum, the closed extension and its local models concern the
same uncolored support. The last quantifier also permits different
histories on the two sides. -/
theorem framed_result (d : Curves R) :
    ∃ L : Camera 1, Clear L R ∧ PL.Polygonal (L.diagram (showAt all R)) ∧
      ∀ w b p V, Framed w b p R V →
        ∃ A Z, StackProof w b p R A V Z ∧ Charted A V Z ∧ RealizedOn w b p R V L A Z ∧
          (∀ x ∈ half L p A, PL.up x < 4 → StandardPoint (half L p A) (threads L p Z) x) ∧
          (Joined (half L p A) (half L p A) (L.diagram (showAt all R)) ∧
            Classified (Shell.Boundary.joint (half L p A) (half L p A))
              (Shell.Boundary.joint (threads L p Z) (threads L p Z))) ∧
          ∀ b' q B W, StackProof w b' q R B V W → Charted B V W →
            Classified (Shell.Boundary.joint (half L p A) (half L q B))
              (Shell.Boundary.joint (threads L p Z) (threads L q W)) := by
  obtain ⟨L,h,f,_⟩ := planar_routes d
  refine ⟨L,h,f,?_⟩
  intro w b p V r
  obtain ⟨A,Z,D,t⟩ := r.stack
  obtain ⟨j,k,_⟩ := close_pair h D t D t
  exact ⟨A,Z,D,t,h.onTape D,physical D t h,⟨j,k⟩,
    fun _ _ _ _ E u => (close_pair h D t E u).2.1⟩

theorem diagram_result (d : Curves R) :
    ∃ L : Camera 1, Clear L R ∧ PL.Polygonal (L.diagram (showAt all R)) ∧
      ∀ w b p V, DiagramPath w b p R V → Realized w b p R V L := by
  obtain ⟨L,h,f,e⟩ := planar_routes d
  exact ⟨L,h,f,fun _ _ _ _ g => e _ _ _ _ g.route g.start.2.uses⟩

end Joint
end
end JFlat.Disk.Unbounded.Shell
