/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.IntrinsicColor
import JFlat.RetainedUnion

/-! A homeomorphism need not take triangles to triangles to
identify the colorings or the retained subsets of two testers. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
noncomputable section
open Set Topology Rays
variable {w : Web} {V : View w}

structure Reembed (A B : Drawing V) where
  map : XYZ ≃ₜ XYZ
  support : map '' A.mesh.support = B.mesh.support
  regular : map '' A.mesh.regular = B.mesh.regular
  lid : ∀ u, map (PL.atLevel u (A.height + 1)) = PL.atLevel u (B.height + 1)

namespace Reembed
variable {A B : Drawing V} (h : Reembed A B)

def parts := transfer h.map.isEmbedding h.regular
def pull (f : Components B.mesh.regular → ℕ) := f ∘ h.parts

theorem at_point {x : XYZ} (r : x ∈ A.mesh.regular) (s : h.map x ∈ B.mesh.regular)
    (f : Components B.mesh.regular → ℕ) : h.pull f (atom r) = f (atom s) :=
  congrArg f (transfer_at h.map.isEmbedding h.regular r s)

theorem mem {x : XYZ} : h.map x ∈ B.mesh.regular ↔ x ∈ A.mesh.regular := by
  rw [← h.regular,← mem_preimage,preimage_image_eq _ h.map.injective]

theorem regions (f : Components B.mesh.regular → ℕ) (P : ℕ → Prop) :
    h.map '' closure {x | ∃ r : x ∈ A.mesh.regular, P (h.pull f (atom r))} =
      closure {x | ∃ s : x ∈ B.mesh.regular, P (f (atom s))} := by
  rw [h.map.image_closure]
  apply congrArg closure
  ext y
  constructor
  · rintro ⟨x,⟨r,k⟩,rfl⟩
    exact ⟨h.mem.mpr r,by rwa [← h.at_point r (h.mem.mpr r) f]⟩
  · rintro ⟨s,k⟩
    obtain ⟨x,rfl⟩ := h.map.surjective y
    exact ⟨x,⟨h.mem.mp s,by rwa [h.at_point _ s]⟩,rfl⟩

theorem near (f : Components B.mesh.regular → ℕ) (k : ℕ) {x : XYZ} :
    h.map x ∈ nearColor f k ↔ x ∈ nearColor (h.pull f) k := by
  have e : h.map '' nearColor (h.pull f) k = nearColor f k := h.regions f (· = k)
  rw [← e,← mem_preimage,preimage_image_eq _ h.map.injective]

theorem retained (f : Components B.mesh.regular → ℕ) (k : ℕ) :
    h.map '' band (h.pull f) (· ≠ k) = band f (· ≠ k) := by
  let _ := A.mesh.finite
  let _ := B.mesh.finite
  rw [← closure_chosen,← closure_chosen]
  exact h.regions f (· ≠ k)

theorem legal (c : Paint) (f : Components B.mesh.regular → ℕ) :
    B.body.legal c f ↔ A.body.legal c (h.pull f) := by
  rw [B.intrinsic,A.intrinsic]
  constructor
  · rintro ⟨b,s,d⟩
    refine ⟨fun _ => b _,fun x m n k l => (h.near f k).mp ?_,?_⟩
    · exact s _ (h.support ▸ mem_image_of_mem h.map m) (mt h.mem.mp n) k l
    · intro e he u a v
      have r := h.mem.mpr v
      rw [h.at_point v r]
      have t : PL.atLevel u (B.height + 1) ∈ B.mesh.regular := h.lid u ▸ r
      refine Eq.trans (congrArg f ?_) (d e he u a t)
      apply Subtype.ext
      simp only [atom]
      rw [h.lid]
  · rintro ⟨b,s,d⟩
    refine ⟨?_,?_,?_⟩
    · intro i
      obtain ⟨j,rfl⟩ := h.parts.surjective i
      exact b j
    · intro x m n k l
      rw [← h.support] at m
      obtain ⟨y,v,rfl⟩ := m
      exact (h.near f k).mpr (s _ v (mt h.mem.mpr n) k l)
    · intro e he u a v
      have r : h.map (PL.atLevel u (A.height + 1)) ∈ B.mesh.regular := by rwa [h.lid]
      have p := d e he u a (h.mem.mp r)
      rw [h.at_point _ r] at p
      exact (congrArg f (by apply Subtype.ext; simp only [atom]; rw [h.lid])).trans p

def reindex (c : Paint) : B.body.Color c ≃ A.body.Color c :=
  (Equiv.arrowCongr h.parts.symm (Equiv.refl ℕ)).subtypeEquiv (h.legal c)

end Reembed
end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
