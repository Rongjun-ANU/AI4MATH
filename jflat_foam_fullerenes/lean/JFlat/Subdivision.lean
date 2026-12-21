/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Reembed
import JFlat.EulerMesh

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
noncomputable section
open Set Topology Rays
open scoped Classical

/-! A homeomorphism carrying a finite subdivision of the source to
open simplices preserves all the required counts. No alignment with
the target triangulation is needed. -/

variable {w : Web} {V : View w} {A B : Drawing V}

structure Subdivision (h : Reembed A B) where
  pieces : List Signed
  covers : multiplicity pieces = Sweep.char A.mesh.support
  inside : ∀ u ∈ pieces, ∃ U ∈ A.mesh.pieces, u.1 ⊆ U
  shape : ∀ u ∈ pieces, Simplex u.1 u.2
  carried : ∀ u ∈ pieces, Simplex (h.map '' u.1) u.2

namespace Subdivision
variable {h : Reembed A B} (d : Subdivision h) {S : Piece} (k : A.mesh.Strata S)

def original (p : ∀ u ∈ A.mesh.signed, Simplex (h.map '' u.1) u.2) : Subdivision h :=
  ⟨A.mesh.signed,A.mesh.once,fun u m => ⟨_,A.mesh.signed_mem u m,subset_rfl⟩,A.mesh.simple,p⟩

def image := d.pieces.map fun u => (h.map '' u.1,u.2)

theorem once : multiplicity d.image = Sweep.char B.mesh.support := by
  ext y
  obtain ⟨x,rfl⟩ := h.map.surjective y
  have e (T : Piece) : Sweep.char (h.map '' T) (h.map x) = Sweep.char T x := by
    simp [Sweep.char,h.map.injective.mem_set_image]
  rw [← h.support,e,← d.covers]
  simp only [image,multiplicity,List.map_map,Function.comp_def,e]

theorem block : tally (h.map '' S) d.image = tally S d.pieces := by
  unfold tally image
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  simp [← h.map.image_closure,image_subset_image_iff h.map.injective]

include k in
theorem fixed (u : Signed) (m : u ∈ d.pieces) : Uncut S u.1 := by
  obtain ⟨U,n,e⟩ := d.inside u m
  exact fun x v p => e.trans (k.2 _ n x (e v) p)

include k in
theorem mapped (v : Signed) (m : v ∈ d.image) : Uncut (h.map '' S) v.1 := by
  obtain ⟨u,n,rfl⟩ := List.mem_map.mp m
  rintro _ ⟨x,p,rfl⟩ a
  exact image_mono (d.fixed k u n x p (h.map.injective.mem_set_image.mp a))

include d k in
theorem invariant (j : B.mesh.Strata (h.map '' S)) : B.mesh.euler (h.map '' S) = A.mesh.euler S := by
  have a := count_union k.1 d.pieces d.shape (d.fixed k) d.covers
  have v : ∀ u ∈ d.image, Simplex u.1 u.2 := by
    intro u m
    obtain ⟨x,n,rfl⟩ := List.mem_map.mp m
    exact d.carried x n
  have b := count_union j.1 d.image v (d.mapped k) d.once
  rw [d.block] at b
  exact ((Mesh.euler_measure j).unique b).trans (a.unique (Mesh.euler_measure k))

end Subdivision

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
