/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.RimPoints
import JFlat.BorderSpec
import JFlat.ComponentCover

/-! On the common drawing the triple sides end at exactly the original
vertices. Therefore deleting the triple sides from the joined carrier
also gives a relatively closed cover by the two regular halves. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Rays Radial Radial.Spatial Radial.Affine

namespace Common
variable {w : Web} {a a' : Table} {ts ts' : Web} {d d' : Grid} {s s' : Soup} {n n' : Nat}
  {e : Nat} {z : XYZ}
  (H : Common w a ts d s n) (G : Common w a' ts' d' s' n')

theorem vertices (o : Bool) (m : Border w a d s n) (hz : z ∈ drawing w) :
    (64:ℝ) • z ∈ H.seamsAt o ↔ ∃ v ∈ knots w, z = point v := by
  constructor
  · intro hy
    obtain ⟨i,u,hu,h,n3,x,hx,k,t⟩ := H.seam_side o hz hy
    obtain ⟨b,r⟩ := H.side_info i hu
    have le : (d.cell i.val).hi = n :=
      le_antisymm (H.below _ i.property) (h ▸ (included.mp b).2.1)
    have hit : u ∈ tips d n := List.mem_flatMap.mpr
      ⟨i.val,List.mem_filter.mpr ⟨i.property,beq_iff_eq.mpr le⟩,
        List.mem_filter.mpr ⟨hu,by simp [h,n3]⟩⟩
    let j := u.keys.head!
    have key : u.keys = [j] := m.single _ hit
    have idx := r.2.2.2.2 j (key.symm ▸ List.mem_singleton_self j)
    have eq : Rays.collapse a x = (n:ℝ) • point (ray a j) := by
      rw [single_ray r key hx,k,spike idx]
    refine ⟨_,m.ends _ hit,?_⟩
    exact (smul_right_injective XYZ (show (64:ℝ) ≠ 0 by norm_num))
      (t.symm.trans (H.at_top o k eq))
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨u,hu,rfl⟩ := m.reaches v hv
    let j := u.keys.head!
    have key : u.keys = [j] := m.single _ hu
    obtain ⟨i,hi,hq⟩ := List.mem_flatMap.mp hu
    obtain ⟨si,b⟩ := List.mem_filter.mp hq
    simp only [Bool.and_eq_true,beq_iff_eq] at b
    let I : Page d := ⟨i,(List.mem_filter.mp hi).1⟩
    obtain ⟨incl,r⟩ := H.side_info I si
    have hj : j ∈ u.keys := key.symm ▸ List.mem_singleton_self j
    have idx := r.2.2.2.2 _ hj
    have hx : atRay j n ∈ Radial.Closed a u :=
      vertex r hj (by exact_mod_cast r.2.1.trans_eq b.1) (by rw [b.1])
    have rad : radius a (atRay j n) = n := by simp [radius,atRay,idx]
    have hx' : atRay j n ∈ domain a d := mem_iUnion.mpr ⟨I,Radial.mono incl hx⟩
    refine ⟨(⟨_,hx'⟩ : domain a d),?_,H.at_top o rad (spike idx _)⟩
    exact ⟨I,u,si,b.2,_,hx,rfl⟩

theorem midpoint (o : Bool) (m : Border w a d s n) (he : e ∈ edges w) :
    (64:ℝ) • middle (endpoints w e) ∈ H.regularAt o := by
  have k := middle_mem (endpoints w e)
  obtain ⟨x,hx,_⟩ := H.hit o he k
  refine ⟨⟨x,hx⟩,fun h => ?_⟩
  obtain ⟨v,hv,t⟩ := (H.vertices o m ⟨e,he,k⟩).mp h
  exact m.clear _ he _ hv (middle_eq t)

def joinedRegular :=
  range (H.glued G).pt \ (H.seamsAt false ∪ G.seamsAt true)

theorem cover (m : Border w a d s n) (r : Border w a' d' s' n') :
    Cover (H.regularAt false) (G.regularAt true) (H.joinedRegular G) := by
  have agrees {x} (hx : x ∈ range (H.half false).pt ∩ range (G.half true).pt) :
      x ∈ H.seamsAt false ↔ x ∈ G.seamsAt true := by
    rw [H.intersection G] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    exact (H.vertices false m hz).trans (G.vertices true r hz).symm
  have l : H.seamsAt false ⊆ range (H.half false).pt := image_subset_range _ _
  have t : G.seamsAt true ⊆ range (G.half true).pt := image_subset_range _ _
  constructor
  · rw [joinedRegular,(H.closed_pair G).2.2.1]
    ext x
    constructor
    · rintro ⟨ha|ha,hb⟩
      · exact Or.inl ⟨ha,fun h => hb (Or.inl h)⟩
      · exact Or.inr ⟨ha,fun h => hb (Or.inr h)⟩
    · rintro (⟨ha,hb⟩|⟨ha,hb⟩)
      · exact ⟨Or.inl ha,fun h => hb (h.elim id (fun p => (agrees ⟨ha,t p⟩).mpr p))⟩
      · exact ⟨Or.inr ha,fun h => hb (h.elim (fun p => (agrees ⟨l p,ha⟩).mp p) id)⟩
  · exact fun _ h => ⟨closure_minimal sdiff_subset (H.half false).embedded.isClosed_range h.2,
      fun k => h.1.2 (Or.inl k)⟩
  · exact fun _ h => ⟨closure_minimal sdiff_subset (G.half true).embedded.isClosed_range h.2,
      fun k => h.1.2 (Or.inr k)⟩

end Common
end
end JFlat.Disk.Spherical.Fixed
