/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Subdivision

/-! Dots may move inside their facets and the list may be reordered.
Keep all extensions in each fiber of the boundary restriction. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
noncomputable section
open Set Topology Rays Roots

def SameTerm (u v : Term) :=
  u.c0 = v.c0 ∧ u.c1 = v.c1 ∧ u.c2 = v.c2 ∧ u.dots.Perm v.dots

theorem SameTerm.join {a b : Term} (h : SameTerm a b) (c : Term) :
    SameTerm (a.attach c) (b.attach c) :=
  ⟨congrArg (· + c.c0) h.1,congrArg (· + c.c1) h.2.1,congrArg (· + c.c2) h.2.2.1,
    h.2.2.2.append_right _⟩

variable {w : Web} {V : View w} {A B : Drawing V} {h : Reembed A B}

def Reembed.dotted (h : Reembed A B) :=
  (A.marks.map fun z => h.parts (atom z.property)).Perm (B.marks.map fun z => atom z.property)

namespace Subdivision
variable (d : Subdivision h) (m : h.dotted)

theorem singular (h : Reembed A B) : h.map '' A.mesh.singular = B.mesh.singular := by
  ext y
  obtain ⟨x,rfl⟩ := h.map.surjective y
  rw [← mem_preimage,preimage_image_eq _ h.map.injective,A.mesh.singular_point,
      B.mesh.singular_point,h.mem,← h.support,← mem_preimage,preimage_image_eq _ h.map.injective]

include d m in
theorem degree : A.body.degree = B.body.degree := by
  have a := d.invariant A.mesh.whole (by rw [h.support]; exact B.mesh.whole)
  have b := d.invariant A.mesh.triple (by rw [singular h]; exact B.mesh.triple)
  have j := m.length_eq
  rw [h.support] at a
  rw [singular h] at b
  simp only [List.length_map] at j
  rw [A.degree,B.degree,a,b,j]

include d in
theorem count (c : Paint) (f : B.body.Color c) (k : ℕ) :
    A.body.count c (h.reindex c f) k = B.body.count c f k := by
  rw [A.count,B.count]
  have p := d.invariant (A.mesh.colored (h.pull f.val) k) (by
    erw [h.retained]; exact B.mesh.colored _ _)
  erw [h.retained] at p
  exact p.symm

include d m in
theorem term (c : Paint) (f : B.body.Color c) :
    SameTerm (B.body.term f) (A.body.term (h.reindex c f)) := by
  refine ⟨(d.count _ f 0).symm,(d.count _ f 1).symm,(d.count _ f 2).symm,?_⟩
  have k := m.symm.map fun i => (f.val i, (1 : ℕ))
  erw [List.map_map,List.map_map] at k
  exact k

end Subdivision
end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
