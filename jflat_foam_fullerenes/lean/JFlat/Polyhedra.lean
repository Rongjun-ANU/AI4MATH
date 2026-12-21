/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Reflection

/-! The image of a collared stack as a finite union of affine faces.
The core of a move is a local input. Exterior rectangles, the terminal
triangles, translations and the reflected cap are handled here. -/
namespace JFlat.PL
noncomputable section
open Set

def line (p v : Plane) (s : ℝ) : Plane := (p.1+s*v.1,p.2+s*v.2)
def interval (p v : Plane) : Set Plane := {x | ∃ s, unit s ∧ line p v s = x}

inductive Polygonal : Set Plane → Prop
  | empty : Polygonal ∅
  | segment (p v : Plane) : Polygonal (interval p v)
  | join {s t : Set Plane} : Polygonal s → Polygonal t → Polygonal (s ∪ t)

def affinePoint (p v w : Space) (s t : ℝ) : Space :=
  (p.1 + s*v.1 + t*w.1,p.2.1 + s*v.2.1 + t*w.2.1,p.2.2 + s*v.2.2 + t*w.2.2)

def face (p v w : Space) (triangle : Bool) : Set Space :=
  {x | ∃ s t, unit s ∧ unit t ∧ (triangle = true → t ≤ s) ∧ affinePoint p v w s t = x}

inductive Polyhedral : Set Space → Prop
  | empty : Polyhedral ∅
  | page (p v w : Space) (b : Bool) : Polyhedral (face p v w b)
  | join {s t : Set Space} : Polyhedral s → Polyhedral t → Polyhedral (s ∪ t)

def axis (a b : ℝ) (p : Space) : Space := atLevel (xy p) (a+b*up p)

theorem Polyhedral.axis_image {u : Set Space} (h : Polyhedral u) (a b : ℝ) :
    Polyhedral (axis a b '' u) := by
  induction h with
  | empty => rw [image_empty]; exact .empty
  | join _ _ x y => rw [image_union]; exact .join x y
  | page p v w c =>
    have eq (s t : ℝ) : axis a b (affinePoint p v w s t) =
        affinePoint (axis a b p) (axis 0 b v) (axis 0 b w) s t := by
      simp [axis,atLevel,xy,up,affinePoint]
      ring
    have e : axis a b '' face p v w c =
        face (axis a b p) (axis 0 b v) (axis 0 b w) c := by
      ext z
      constructor
      · rintro ⟨_,⟨s,t,i,j,k,rfl⟩,rfl⟩
        exact ⟨s,t,i,j,k,(eq s t).symm⟩
      · rintro ⟨s,t,i,j,k,rfl⟩
        exact ⟨_,⟨s,t,i,j,k,rfl⟩,eq s t⟩
    rw [e]
    exact .page _ _ _ _

def liftSet (f : Plane → ℝ → Space) (s : Set Plane) : Set Space :=
  {x | ∃ p ∈ s, ∃ t, unit t ∧ f p t = x}

def triangle (p : Plane) (s : ℝ) : Space := (s*p.1,s*p.2,(s+1)/2)

theorem lifted {U : Set Plane} (h : Polygonal U) (f : Plane → ℝ → Space)
    (base : ∀ p v, Polyhedral (liftSet f (interval p v))) :
    Polyhedral (liftSet f U) := by
  induction h with
  | empty =>
    have e : liftSet f ∅ = ∅ := by ext; simp [liftSet]
    rw [e]
    exact .empty
  | segment p v => exact base p v
  | join _ _ a b =>
    have e (S T : Set Plane) : liftSet f (S ∪ T) = liftSet f S ∪ liftSet f T := by
      ext x
      constructor
      · rintro ⟨p,hp,u⟩
        rcases hp with i|i
        · exact Or.inl ⟨p,i,u⟩
        · exact Or.inr ⟨p,i,u⟩
      · rintro (⟨p,i,u⟩|⟨p,i,u⟩)
        · exact ⟨p,Or.inl i,u⟩
        · exact ⟨p,Or.inr i,u⟩
    rw [e]
    exact .join a b

theorem prism {U : Set Plane} (h : Polygonal U) : Polyhedral (liftSet atLevel U) := by
  apply lifted h
  intro p v
  have e : liftSet atLevel (interval p v) =
      face (atLevel p 0) (atLevel v 0) (0,0,1) false := by
    ext x
    constructor
    · rintro ⟨_,⟨s,i,rfl⟩,t,j,rfl⟩
      exact ⟨s,t,i,j,by simp,by simp [affinePoint,atLevel,line]⟩
    · rintro ⟨s,t,i,j,_,rfl⟩
      exact ⟨_,⟨s,i,rfl⟩,t,j,by simp [affinePoint,atLevel,line]⟩
  rw [e]
  exact .page _ _ _ _

theorem fan {U : Set Plane} (h : Polygonal U) : Polyhedral (liftSet triangle U) := by
  apply lifted h
  intro p v
  have eq (s t : ℝ) : triangle (line p v t) s =
      affinePoint (0,0,1/2) (atLevel p (1/2)) (atLevel v 0) s (s*t) := by
    simp [triangle,line,affinePoint,atLevel]
    refine ⟨?_,?_,?_⟩ <;> ring
  have e : liftSet triangle (interval p v) =
      face (0,0,1/2) (atLevel p (1/2)) (atLevel v 0) true := by
    ext x
    constructor
    · rintro ⟨_,⟨t,j,rfl⟩,s,i,rfl⟩
      have le := mul_le_of_le_one_right i.1 j.2
      exact ⟨s,s*t,i,⟨mul_nonneg i.1 j.1,le.trans i.2⟩,fun _ => le,(eq s t).symm⟩
    · rintro ⟨s,t,i,j,k,rfl⟩
      obtain ⟨r,hr,er⟩ : ∃ r, unit r ∧ s*r = t := by
        by_cases hz : s = 0
        · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [mul_zero]; linarith [k rfl,j.1]⟩
        have pos := lt_of_le_of_ne i.1 (Ne.symm hz)
        exact ⟨t/s,⟨div_nonneg j.1 i.1,(div_le_one pos).mpr (k rfl)⟩,mul_div_cancel₀ _ hz⟩
      exact ⟨_,⟨r,hr,rfl⟩,s,i,by rw [eq,er]⟩
  rw [e]
  exact .page _ _ _ _

end
end JFlat.PL
