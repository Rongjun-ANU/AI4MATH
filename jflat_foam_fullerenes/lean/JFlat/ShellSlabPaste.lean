/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellSlabStack

/-! Concatenation on subsets of the slab with marked regular points.
Boundary-relative isotopies act on the two halves independently.
This argument allows arbitrary continuous ambient isotopies. -/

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

def interiorPart (S Z : Set Space) :=
  (S \ Z) ∩ {x | PL.up x ∈ Ioo (0:ℝ) 1}

theorem paste_slab (s : S ⊆ slab) (t : T ⊆ slab) : paste S T ⊆ slab := by
  rintro _ (⟨x,u,rfl⟩|⟨x,u,rfl⟩)
  · exact half_in ⟨le_rfl,zero_le_one⟩ (s u)
  · exact half_in ⟨zero_le_one,le_rfl⟩ (t u)

theorem left_part (t : U ⊆ slab) :
    MapsTo (half 0) (interiorPart S Z) (interiorPart (paste S T) (paste Z U)) := by
  rintro x ⟨⟨m,n⟩,p⟩
  change 0 < PL.up x ∧ PL.up x < 1 at p
  refine ⟨⟨.inl (mem_image_of_mem _ m),?_⟩,?_⟩
  · rintro (⟨y,j,e⟩|⟨y,j,e⟩)
    · exact n ((half 0).injective e ▸ j)
    · have g := congrArg PL.up e
      rw [high,high] at g
      linarith [show 0 ≤ PL.up y from (t j).1,p.2]
  · change 0 < PL.up (half 0 x) ∧ PL.up (half 0 x) < 1
    rw [high]
    constructor <;> linarith [p.1,p.2]

theorem right_part (s : Z ⊆ slab) :
    MapsTo (half 1) (interiorPart T U) (interiorPart (paste S T) (paste Z U)) := by
  rintro x ⟨⟨m,n⟩,p⟩
  change 0 < PL.up x ∧ PL.up x < 1 at p
  refine ⟨⟨.inr (mem_image_of_mem _ m),?_⟩,?_⟩
  · rintro (⟨y,j,e⟩|⟨y,j,e⟩)
    · have g := congrArg PL.up e
      rw [high,high] at g
      linarith [show PL.up y ≤ 1 from (s j).2,p.1]
    · exact n ((half 1).injective e ▸ j)
  · change 0 < PL.up (half 1 x) ∧ PL.up (half 1 x) < 1
    rw [high]
    constructor <;> linarith [p.1,p.2]

theorem paste_image (D E : Isotopy) (s : S ⊆ slab) (t : T ⊆ slab) :
    (D.stack E).lift 1 '' paste S T = paste (D.lift 1 '' S) (E.lift 1 '' T) := by
  simp only [paste,image_union,image_image]
  exact congrArg₂ (· ∪ ·)
    (Set.EqOn.image_eq (show EqOn ((D.stack E).lift 1 ∘ half 0) (half 0 ∘ D.lift 1) S
      from fun _ p => D.bottom E (s p)))
    (Set.EqOn.image_eq (show EqOn ((D.stack E).lift 1 ∘ half 1) (half 1 ∘ E.lift 1) T
      from fun _ p => D.top E (t p)))

structure Scene where
  body : Set Space
  seam : Set Space
  dots : List Space
  inside : body ⊆ slab
  graph : seam ⊆ slab
  valid : ∀ x ∈ dots, x ∈ interiorPart body seam

namespace Scene
variable {a b c d : Scene}

def stack (a b : Scene) : Scene where
  body := paste a.body b.body
  seam := paste a.seam b.seam
  dots := a.dots.map (half 0) ++ b.dots.map (half 1)
  inside := paste_slab a.inside b.inside
  graph := paste_slab a.graph b.graph
  valid := by
    intro x h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
      exact left_part b.graph (a.valid _ m)
    · obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
      exact right_part a.graph (b.valid _ m)

def Related (a b : Scene) :=
  ∃ D : Isotopy, D.lift 1 '' a.body = b.body ∧ D.lift 1 '' a.seam = b.seam ∧
    ∃ L : List Space, L.Perm b.dots ∧
      List.Forall₂ (fun x y => Slide (interiorPart b.body b.seam) (D.lift 1 x) y) a.dots L

theorem dot_slab (a : Scene) (x : Space) (h : x ∈ a.dots) : x ∈ slab :=
  a.inside (a.valid x h).1.1

theorem both {l k m n : List Space} {r : Space → Space → Prop}
    (u : List.Forall₂ r l k) (v : List.Forall₂ r m n) :
    List.Forall₂ r (l ++ m) (k ++ n) := by
  induction u with
  | nil => exact v
  | cons h _ ih => exact .cons h ih

theorem shift {x y : List Space} (D E : Isotopy)
    (f : Space ≃ₜ Space) (m : MapsTo f S T)
    (e : ∀ p ∈ slab, E.lift 1 (f p) = f (D.lift 1 p))
    (a : ∀ p ∈ x, p ∈ slab)
    (g : List.Forall₂ (fun u v => Slide S (D.lift 1 u) v) x y) :
    List.Forall₂ (fun u v => Slide T (E.lift 1 u) v) (x.map f) (y.map f) := by
  induction g with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.map_cons,List.map_cons]
    refine .cons ?_ (ih (fun _ p => a _ (List.mem_cons_of_mem _ p)))
    rw [e _ (a _ (List.mem_cons_self ..))]
    exact h.move f.continuous m

theorem Related.stack (u : Related a b) (v : Related c d) :
    Related (a.stack c) (b.stack d) := by
  obtain ⟨D,k,n,L,p,f⟩ := u
  obtain ⟨E,r,s,M,q,g⟩ := v
  refine ⟨D.stack E,?_,?_,_,(p.map (half 0)).append (q.map (half 1)),?_⟩
  · change (D.stack E).lift 1 '' paste _ _ = paste _ _
    rw [paste_image D E a.inside c.inside,k,r]
  · change (D.stack E).lift 1 '' paste _ _ = paste _ _
    rw [paste_image D E a.graph c.graph,n,s]
  · exact both (shift D (D.stack E) (half 0) (left_part d.graph)
      (fun _ h => D.bottom E h) a.dot_slab f)
      (shift E (D.stack E) (half 1) (right_part b.graph)
        (fun _ h => D.top E h) c.dot_slab g)

def still : Isotopy where
  stage _ := Homeomorph.refl _
  direct := continuous_snd
  inverse := continuous_snd
  start _ := rfl
  fixed _ _ _ := rfl

theorem same (a : Scene) : Related a a := by
  have u : ⇑(still.lift 1) = id := by
    funext x
    by_cases m : x ∈ slab
    · rw [still.lift_in 1 m]
      rfl
    · exact still.lift_out 1 m
  refine ⟨still,?_,?_,a.dots,List.Perm.refl _,?_⟩
  · rw [u,image_id]
  · rw [u,image_id]
  · rw [u]
    have h := a.valid
    generalize a.dots = l at h ⊢
    induction l with
    | nil => exact .nil
    | cons x l ih =>
      exact .cons (Slide.refl (h _ (List.mem_cons_self ..)))
        (ih (fun _ b => h _ (List.mem_cons_of_mem _ b)))

abbrev Classes := Quot Related

def compose : Classes → Classes → Classes :=
  Quot.lift (fun a => Quot.lift (fun b => Quot.mk Related (stack a b))
    (fun _ _ v => Quot.sound ((same a).stack v))) (by
      intro a a' u
      funext x
      induction x using Quot.inductionOn with
      | _ b => exact Quot.sound (u.stack (same b)))

theorem compose_mk (a b : Scene) :
    compose (Quot.mk Related a) (Quot.mk Related b) = Quot.mk Related (a.stack b) := rfl

end Scene

def scene (A : Representative P W) : Scene where
  body := A.support
  seam := A.seams
  dots := A.marks.map Subtype.val
  inside := support_inside A
  graph := seams_inside A
  valid := by
    intro x t
    obtain ⟨y,h,rfl⟩ := List.mem_map.mp t
    exact ⟨A.parts.symm.subset y.property,A.middle _ h⟩

theorem scene_map {A B : Representative P W} (e : equivalent A B) :
    Scene.Related (scene A) (scene B) := by
  obtain ⟨D,L,p,t⟩ := e
  refine ⟨D.toIsotopy,D.transport.support,D.transport.seams,
    L.map Subtype.val,p.map _,?_⟩
  change List.Forall₂ _ (A.marks.map Subtype.val) (L.map Subtype.val)
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  have e : interiorPart (scene B).body (scene B).seam = middle B := by
    change (B.support \ B.seams) ∩ {x | PL.up x ∈ Ioo (0:ℝ) 1} = middle B
    rw [B.parts]
    rfl
  rw [e]
  have f := fun (x : A.regular) => D.lift_finish (support_inside A (A.inside x.property))
  exact t.imp (fun x y h => by rw [f x]; exact h)

def forget : Classes P W → Scene.Classes :=
  Quot.lift (fun A => Quot.mk Scene.Related (scene A))
    (fun _ _ h => Quot.sound (scene_map h))

theorem forget_mk (A : Representative P W) :
    forget (Quot.mk equivalent A) = Quot.mk Scene.Related (scene A) := rfl
end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
