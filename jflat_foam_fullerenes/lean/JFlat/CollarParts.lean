/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CollarEuler
import JFlat.IntrinsicBody

/-! Appending a vertical cylinder preserves the actual components of
any subspace below its base, including the open regular locus. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Extension
noncomputable section
open Set Topology
open Rays (XYZ)
open Sweep (Covered Block Straight)
open PL (xy atLevel)
open scoped Classical
variable {S T : Piece} {x : XYZ} {l : ℝ}

theorem remove (S T : Piece) (l : ℝ) : pad l S \ pad l T = pad l (S \ T) := by
  ext
  simp [pad]
  tauto

theorem contracted (h : x ∈ pad l S) : flatten l x ∈ S := h.2

theorem vertical (p : Below l S) (h : x ∈ pad l S) :
    atom (into p (contracted h)) = atom h := by
  rcases le_total (PL.up x) l with a|a
  · apply Subtype.ext
    simp [atom,fixed a]
  let f := atLevel (xy x)
  have c : Continuous f := by unfold f atLevel; fun_prop
  have m : flatten l x ∈ f '' Icc l (PL.up x) :=
    ⟨l,⟨le_rfl,a⟩,by rw [flatten,min_eq_right a]⟩
  have n : x ∈ f '' Icc l (PL.up x) := ⟨_,⟨a,le_rfl⟩,rfl⟩
  have r : f '' Icc l (PL.up x) ⊆ pad l S := by
    rintro _ ⟨t,ht,rfl⟩
    exact (top ht.1 (ht.2.trans h.1)).mpr ((top a h.1).mp h)
  exact Subtype.ext (connectedComponentIn_eq
    ((isPreconnected_Icc.image _ c.continuousOn).subset_connectedComponentIn m r n))

def back (l : ℝ) {S : Piece} (C : Components (pad l S)) : Components S :=
  atom (contracted C.property.choose_spec.1)

theorem back_at (h : x ∈ pad l S) : back l (atom h) = atom (contracted h) := by
  let C := atom h
  have m : x ∈ connectedComponentIn (pad l S) C.property.choose := by
    rw [C.property.choose_spec.2]
    exact mem_connectedComponentIn h
  have k : flatten l '' pad l S ⊆ S := by rintro _ ⟨_,g,rfl⟩; exact g.2
  exact Subtype.ext (connectedComponentIn_eq (connectedComponentIn_mono _ k
    ((continuous l).continuousOn.image_connectedComponentIn_subset C.property.choose_spec.1
      (mem_image_of_mem _ m))))

def extend (p : Below l S) (a : T = pad l S) : Components S ≃ Components T := by
  subst T
  refine ⟨push (into p),back l,?_,?_⟩
  · apply components_induction
    intro x h
    rw [push_atom,back_at]
    exact Subtype.ext (by simp [atom,fixed (p x h)])
  · apply components_induction
    intro x h
    rw [back_at,push_atom]
    exact vertical p h

theorem extend_at (p : Below l S) (a : T = pad l S) (m : x ∈ S) (n : x ∈ T) :
    extend p a (atom m) = atom n := by
  subst T
  exact push_atom (into p) m

theorem extend_back (p : Below l S) (a : T = pad l S) (m : flatten l x ∈ S) (n : x ∈ T) :
    extend p a (atom m) = atom n := by
  subst T
  exact (push_atom (into p) m).trans (vertical p n)

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Extension
