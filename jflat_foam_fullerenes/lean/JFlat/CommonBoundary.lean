/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Alignment
import JFlat.WallSection

namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Rays Radial Radial.Spatial
variable {w : Web} {a : Table} {ts : Web} {d : Grid} {s : Soup} {n : Nat}
  {x : Coeff} {r : ℝ} {e i : Nat}

def labelled (a : Table) (d : Grid) (s : Soup) (e : Nat) (r : ℝ) : Set XYZ :=
  {y | ∃ i ∈ d.graph.nodes, (e,d.owner i) ∈ s.top ∧ y ∈ fiber a (d.cell i) r}

def sectionAt (a : Table) (d : Grid) (r : ℝ) : Set XYZ :=
  {y | ∃ x ∈ domain a d, radius a x = r ∧ Rays.collapse a x = y}

namespace Common
variable (H : Common w a ts d s n)
include H

theorem bounds (hx : x ∈ domain a d) : 0 < radius a x ∧ radius a x ≤ n := by
  obtain ⟨i,u⟩ := mem_iUnion.mp hx
  obtain ⟨_,_,l,v,_⟩ := closed_iff.mp u
  exact ⟨lt_of_lt_of_le (by exact_mod_cast (H.spatial.admissible i).1) l,
    v.trans (by exact_mod_cast H.below _ i.property)⟩

theorem measureAt (hx : x ∈ domain a d) :
    Level (planes w) (radius a x) (Rays.collapse a x) := by
  obtain ⟨i,u⟩ := mem_iUnion.mp hx
  exact level_of_cone H.planes_ok (closed_in_cone (H.spatial.grid.shape _ i.property) u)

theorem near (hr : (n:ℝ)-1 < r) (hi : i ∈ d.graph.nodes) (u : x ∈ Radial.Closed a (d.cell i))
    (eq : radius a x = r) : i ∈ outer d n := by
  have t := (closed_iff.mp u).2.2.2.1
  have h : n ≤ (d.cell i).hi := by
    by_contra! h
    have : ((d.cell i).hi:ℝ)+1 ≤ n := by exact_mod_cast h
    linarith
  exact List.mem_filter.mpr ⟨hi,beq_iff_eq.mpr (le_antisymm (H.below i hi) h)⟩

theorem wall (hi : i ∈ outer d n) (hr : (n:ℝ)-1 ≤ r) (hr' : r ≤ n) :
    fiber a (d.cell i) r = dilate r (line (part a d i)) := by
  obtain ⟨⟨len,l⟩,_⟩ := H.strip i hi
  obtain ⟨k,t⟩ := List.mem_filter.mp hi
  have u : (d.cell i).hi = n := eq_of_beq t
  have shape := H.spatial.grid.shape i k
  have ord := (sizes shape).1
  obtain ⟨i',j',e⟩ := List.length_eq_two.mp len
  rw [e] at ord
  simp at ord
  have l' : ((d.cell i).lo:ℝ) + 1 = n := by exact_mod_cast l
  have eq := two_keys (a:=a) (r:=r) (ready H.spatial.rays shape) e ord.ne
    (by linarith) (by rw [u]; exact hr')
  simpa [part,e] using eq

theorem edge (he : e ∈ edges w) (hr : (n:ℝ)-1 < r) (hr' : r ≤ n) :
    labelled a d s e r = dilate r (line (endpoints w e)) := by
  rw [← joined (H.labels_ok e he)]
  ext y
  constructor
  · rintro ⟨i,hi,tag,h⟩
    obtain ⟨x,hx,v,_⟩ := id h
    have m := H.near hr hi hx v
    have f := H.wall m hr.le hr'
    rw [f] at h
    obtain ⟨z,hz,rfl⟩ := h
    exact ⟨z,⟨_,List.mem_map.mpr ⟨i,List.mem_filter.mpr
      ⟨m,List.contains_iff_mem.mpr tag⟩,rfl⟩,hz⟩,rfl⟩
  · rintro ⟨z,⟨v,hv,hz⟩,rfl⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    obtain ⟨m,g⟩ := List.mem_filter.mp hi
    refine ⟨i,(List.mem_filter.mp m).1,List.contains_iff_mem.mp g,?_⟩
    rw [H.wall m hr.le hr']
    exact ⟨z,hz,rfl⟩

theorem collar_section (hr : (n:ℝ)-1 < r) (hr' : r ≤ n) :
    sectionAt a d r = dilate r (drawing w) := by
  ext y
  constructor
  · rintro ⟨x,hx,k,rfl⟩
    obtain ⟨i,u⟩ := mem_iUnion.mp hx
    obtain ⟨e,he,tag⟩ := (H.strip _ (H.near hr i.property u k)).2
    have m : Rays.collapse a x ∈ labelled a d s e r :=
      ⟨_,i.property,tag,x,u,k,rfl⟩
    rw [H.edge he hr hr'] at m
    obtain ⟨z,hz,q⟩ := m
    exact ⟨z,⟨e,he,hz⟩,q⟩
  · rintro ⟨z,⟨e,he,hz⟩,rfl⟩
    have m : r • z ∈ labelled a d s e r := by
      rw [H.edge he hr hr']; exact ⟨z,hz,rfl⟩
    obtain ⟨i,hi,_,x,u,k,q⟩ := m
    exact ⟨x,mem_iUnion.mpr ⟨⟨i,hi⟩,u⟩,k,q⟩

end Common
end
end JFlat.Disk.Spherical.Fixed
