/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SolidEuler

/-! Inclusion-exclusion on a cover by compact convex sets.
The linearity domains of a map need not fit the support or the seams. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep
noncomputable section
open Set Filter Topology Rays
open scoped Classical

variable {S T U : Piece} {P Q : Piece → Prop}

inductive Pieces (P : Piece → Prop) : Piece → Prop
  | nil : Pieces P ∅
  | cons {A B} : P A → Pieces P B → Pieces P (A ∪ B)

namespace Pieces

theorem single (h : P S) : Pieces P S := union_empty S ▸ Pieces.cons h .nil

theorem join (h : Pieces P S) (k : Pieces P T) : Pieces P (S ∪ T) := by
  induction h with
  | nil => rwa [empty_union]
  | cons h _ ih => rw [union_assoc]; exact .cons h ih

theorem mono (h : Pieces P S) (e : ∀ A, P A → Q A) : Pieces Q S := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (e _ h) ih

theorem restrict (h : Pieces P S) (e : ∀ A, P A → Q (A ∩ T)) : Pieces Q (S ∩ T) := by
  induction h with
  | nil => rw [empty_inter]; exact .nil
  | cons h _ ih => rw [union_inter_distrib_right]; exact .cons (e _ h) ih

theorem intersect (h : Pieces P S) (k : Pieces P T)
    (e : ∀ A B, P A → P B → P (A ∩ B)) : Pieces P (S ∩ T) := by
  induction k with
  | nil => rw [inter_empty]; exact .nil
  | cons p _ ih =>
    rw [inter_union_distrib_left]
    exact (h.restrict (fun _ q => e _ _ q p)).join ih

end Pieces

def Block (S : Piece) := IsCompact S ∧ Straight S
abbrev Covered := Pieces Block

theorem Block.inter (p : Block S) (q : Block T) : Block (S ∩ T) :=
  ⟨p.1.inter_right q.1.isClosed,p.2.inter q.2⟩

theorem Covered.inter (p : Covered S) (q : Covered T) : Covered (S ∩ T) :=
  p.intersect q (fun _ _ => Block.inter)

def AffineOn (h : XYZ ≃ₜ XYZ) (S : Piece) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ Icc (0:ℝ) 1, h (PL.Cone.ray x y u) = PL.Cone.ray (h x) (h y) u

variable {h : XYZ ≃ₜ XYZ}

def Charts (h : XYZ ≃ₜ XYZ) := Pieces fun S => Block S ∧ AffineOn h S

def Common (h : XYZ ≃ₜ XYZ) (S : Piece) :=
  ∃ z, Measure 3 (char S) z ∧ Measure 3 (char (h '' S)) z

theorem Common.nil (h : XYZ ≃ₜ XYZ) : Common h ∅ :=
  ⟨0,blank _,by rw [image_empty]; exact blank _⟩

theorem Common.one (p : Block S) (e : AffineOn h S) : Common h S := by
  rcases S.eq_empty_or_nonempty with rfl|r
  · exact .nil _
  refine ⟨1,solid p.1 p.2 r,solid (p.1.image h.continuous) ?_ (r.image h)⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ u hu
  exact ⟨_,p.2 _ hx _ hy _ hu,e _ hx _ hy _ hu⟩

theorem Common.join (p : Common h S) (q : Common h T) (r : Common h (S ∩ T)) :
    Common h (S ∪ T) := by
  obtain ⟨_,a,b⟩ := p
  obtain ⟨_,c,d⟩ := q
  obtain ⟨_,e,f⟩ := r
  rw [image_inter h.injective] at f
  exact ⟨_,a.union c e,by rw [image_union]; exact b.union d f⟩

theorem Charts.slice (d : Charts h S) (k : Straight T) (l : IsClosed T) :
    Common h (S ∩ T) := by
  induction d generalizing T with
  | nil => rw [empty_inter]; exact .nil _
  | @cons A B p _ ih =>
    rw [union_inter_distrib_right]
    refine Common.join (Common.one ⟨p.1.1.inter_right l,p.1.2.inter k⟩
      (fun x hx y hy => p.2 x hx.1 y hy.1)) (ih k l) ?_
    rw [show (A ∩ T) ∩ (B ∩ T) = B ∩ (A ∩ T) by ext; simp; tauto]
    exact ih (p.1.2.inter k) (p.1.1.isClosed.inter l)

theorem Charts.common (d : Charts h S) : Common h S := by
  rw [← inter_univ S]
  exact d.slice (fun _ _ _ _ _ _ => trivial) isClosed_univ

theorem Charts.clip (d : Charts h S) (k : Covered T) : Charts h (S ∩ T) := by
  induction k with
  | nil => rw [inter_empty]; exact .nil
  | cons p _ ih =>
    rw [inter_union_distrib_left]
    exact (Pieces.restrict d (fun _ q => ⟨q.1.inter p,fun x hx y hy => q.2 x hx.1 y hy.1⟩)).join ih

def euler (S : Piece) : ℤ :=
  if e : ∃ d, Measure 3 (char S) d then e.choose else 0

theorem read {z : ℤ} (h : Measure 3 (char S) z) : euler S = z := by
  rw [euler,dite_eq_left (show ∃ d, Measure 3 (char S) d from ⟨z,h⟩)]
  exact Measure.unique (Exists.choose_spec _) h

theorem Covered.count (p : Covered S) : Measure 3 (char S) (euler S) := by
  have a : Charts (Homeomorph.refl _) S := p.mono (fun _ h => ⟨h,fun _ _ _ _ _ _ => rfl⟩)
  obtain ⟨_,d,_⟩ := a.common
  rwa [read d]

theorem Charts.invariant (d : Charts h S) (k : Covered T) (l : T ⊆ S) :
    euler (h '' T) = euler T := by
  have r := (d.clip k).common
  rw [inter_eq_self_of_subset_right l] at r
  obtain ⟨_,a,b⟩ := r
  rw [read a,read b]

theorem Covered.add (p : Covered S) (q : Covered T) :
    euler (S ∪ T) = euler S + euler T - euler (S ∩ T) :=
  read (p.count.union q.count (p.inter q).count)

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep
