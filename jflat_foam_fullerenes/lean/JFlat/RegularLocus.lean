/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.SpatialFacets

/-! Identify the regular set with the complement in the embedded
carrier of the union of the closed triple sides, including endpoints. -/
namespace JFlat.Disk.Spherical.Radial
noncomputable section
open Set Rays
variable {a : Table} {ts : Web} {d : Grid} {s : Soup} {b e : Block} {x : Coeff}

def singular (a : Table) (d : Grid) : Set XYZ :=
  {p | ∃ i : Page d, ∃ u ∈ (face i).sides, (d.index u).length = 3 ∧
    p ∈ Rays.collapse a '' Closed a u}

theorem side_length (h : e.side = true) :
    (e.keys.length = 2 ∧ e.lo = e.hi) ∨ (e.keys.length = 1 ∧ e.hi = e.lo+1) := by
  simpa only [Block.side,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] using h

theorem subside (h : b.side = true) (k : e.side = true)
    (p : b.keys.Pairwise (· < ·)) (q : e.keys.Pairwise (· < ·))
    (r : e.incl b = true) : e = b := by
  obtain ⟨l,u,w⟩ := included.mp r
  have s1 := side_length h
  have s2 := side_length k
  have t := sublist_sorted q p w
  have n := t.length_le
  have eq := t.eq_of_length (by omega)
  have el : e.lo = b.lo := by omega
  have eu : e.hi = b.hi := by omega
  cases e; cases b; simp_all

theorem smallest (k : Ready a b) (ord : b.keys.Pairwise (· < ·)) (h : x ∈ Closed a b) :
    ∃ u, u.keys.Pairwise (· < ·) ∧ u.keys ≠ [] ∧ u.incl b = true ∧ Inner a u x := by
  classical
  obtain ⟨p,q,l,r,z⟩ := closed_iff.mp h
  let w := b.keys.filter fun i => decide (0 < x i)
  have mem (i) : i ∈ w ↔ i ∈ b.keys ∧ 0 < x i := by simp [w]
  have zero (i) (v : i ∉ w) : x i = 0 := by
    by_cases t : i ∈ b.keys
    · exact le_antisymm (le_of_not_gt (fun u => v ((mem i).mpr ⟨t,u⟩))) (p i)
    · exact z i t
  have ne : w ≠ [] := by
    intro f
    have eq : radius a x = 0 := Finset.sum_eq_zero fun i _ => zero i (by simp [f])
    have pos : (0:ℝ) < b.lo := by exact_mod_cast k.1
    linarith
  have sorted : w.Pairwise (· < ·) := ord.sublist List.filter_sublist
  have sub (i) (hi : i ∈ w) := ((mem i).mp hi).1
  have pos (i) (hi : i ∈ w) := ((mem i).mp hi).2
  have low (i : ℕ) : x i ≤ radius a x := by
    by_cases v : i ∈ b.keys
    · exact Finset.single_le_sum (f:=x) (fun j _ => p j) (Finset.mem_range.mpr (k.2.2.2.2 i v))
    · rw [z i v]
      exact (Nat.cast_nonneg b.lo).trans l
  by_cases left : (b.lo:ℝ) = radius a x
  · refine ⟨⟨w,b.lo,b.lo⟩,sorted,ne,included.mpr ⟨le_rfl,k.2.1,sub⟩,?_,pos,Or.inl rfl⟩
    exact closed_iff.mpr ⟨p,fun i => (low i).trans_eq left.symm,l,left.ge,zero⟩
  by_cases right : radius a x = b.hi
  · exact ⟨⟨w,b.hi,b.hi⟩,sorted,ne,included.mpr ⟨k.2.1,le_rfl,sub⟩,
      closed_iff.mpr ⟨p,q,right.ge,r,zero⟩,pos,Or.inl rfl⟩
  exact ⟨⟨w,b.lo,b.hi⟩,sorted,ne,included.mpr ⟨le_rfl,le_rfl,sub⟩,
    closed_iff.mpr ⟨p,q,l,r,zero⟩,pos,Or.inr ⟨lt_of_le_of_ne l left,lt_of_le_of_ne r right⟩⟩

theorem classify (k : b.sane ts = true) (p : e.keys.Pairwise (· < ·)) (n : e.keys ≠ [])
    (u : e.incl b = true) (h : Inner a e x) :
    e = b ∨ e.side = true ∨ ∃ i, e.keys = [i] ∧ e.lo = e.hi := by
  obtain ⟨f,_,g,_⟩ := sizes k
  obtain ⟨l,r,w⟩ := included.mp u
  have t := sublist_sorted p f w
  have bound := t.length_le
  have pos := List.length_pos_of_ne_nil n
  have le : e.lo ≤ e.hi := by
    have z := closed_iff.mp h.1
    exact_mod_cast z.2.2.1.trans z.2.2.2.1
  by_cases m : e.keys.length = b.keys.length ∧ e.lo = b.lo ∧ e.hi = b.hi
  · have eq := t.eq_of_length m.1
    obtain ⟨_,v,q⟩ := m
    left
    cases e; cases b; simp_all
  right
  simp only [Block.side,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
  by_cases single : e.keys.length = 1 ∧ e.lo = e.hi
  · obtain ⟨i,v⟩ := List.length_eq_one_iff.mp single.1
    exact Or.inr ⟨i,v,single.2⟩
  · left; omega

namespace Spatial
variable (H : Spatial a ts d s)

include H in
theorem avoids {i : Page d} {p : XYZ} (v : Part a i p) : p ∉ singular a d := by
  rintro ⟨j,e,he,three,y,hy,rfl⟩
  obtain ⟨x,u,k⟩ := v
  have r : x ∈ Closed a (face i) := by
    rcases k with t|⟨_,_,_,inc,_,t⟩|⟨t,_⟩
    · exact t.1
    · exact mono inc t.1
    · exact t
  have bound := H.grid.side _ j.property e he
  have ie : e.incl (face j) = true := (bound.2.2.2 _ bound.1).2.1
  have se := (List.mem_filter.mp (List.mem_eraseDups.mp he)).2
  have so := side_sorted (sizes (H.grid.shape _ j.property)).1 he
  have equal := faithful H.rays (closed_in_cone (H.grid.shape _ i.property) r)
    (closed_in_cone (H.grid.shape _ j.property) (mono ie hy)) u
  subst y
  rcases k with t|⟨w,sw,ow,inc,le,t⟩|⟨_,v,atv,free⟩
  · obtain ⟨lo,hi,sub⟩ := included.mp (contact (H.admissible i) t hy)
    obtain ⟨ord,_,sz,_⟩ := sizes (H.grid.shape _ i.property)
    have nn := (sublist_sorted ord so sub).length_le
    have vv := side_length se
    unfold face at lo hi
    omega
  · have q := contact (side_ready (H.admissible i) sw inc) t hy
    have et := subside se sw so ow q
    rw [et,three] at le
    omega
  · exact free ⟨j.val,j.property,e,he,corner_of (side_ready (H.admissible j) se ie) atv hy,three⟩

include H in
theorem complement : regular a d = carrier a d \ singular a d := by
  ext p
  constructor
  · rintro ⟨i,u⟩
    exact ⟨regular_subset ⟨i,u⟩,H.avoids u⟩
  rintro ⟨v,missing⟩
  obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp v
  have shape := H.grid.shape _ i.property
  obtain ⟨e,ord,ne,inc,t⟩ := smallest (H.admissible i) (sizes shape).1 hx
  refine ⟨i,x,rfl,?_⟩
  rcases classify shape ord ne inc t with eq|k|⟨j,k,lh⟩
  · subst e
    exact Or.inl t
  · have he := side_of_incl k ord shape inc
    have size := (H.grid.side i.val i.property e he).2.1
    have ns : (d.index e).length ≠ 3 := fun u => missing ⟨i,e,he,u,x,t.1,rfl⟩
    exact Or.inr (Or.inl ⟨e,k,ord,inc,by omega,t⟩)
  · have c := closed_iff.mp t.1
    have q : radius a x = (e.lo:ℝ) := le_antisymm
      (by rw [lh]; exact c.2.2.2.1) c.2.2.1
    refine Or.inr (Or.inr ⟨hx,(j,e.lo),⟨q,t.2.1 _ (by simp [k]),
      fun l h => c.2.2.2.2 _ (by simp [k,h])⟩,?_⟩)
    rintro ⟨m,hm,w,hw,uv,n⟩
    obtain ⟨z,hz,tz⟩ := List.mem_flatMap.mp uv
    have bnd := H.grid.side _ hm w hw
    have r := (bnd.2.2.2 m bnd.1).2.1
    have sw := (List.mem_filter.mp (List.mem_eraseDups.mp hw)).2
    have readyW := side_ready (H.admissible ⟨m,hm⟩) sw r
    have le := readyW.2.1
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at tz
    have sub : e.incl w = true := by
      apply included.mpr
      rcases tz with ⟨rfl,h⟩|⟨rfl,h⟩ <;>
        exact ⟨by omega,by omega,by simpa [k] using hz⟩
    exact missing ⟨⟨m,hm⟩,w,hw,n,x,mono sub t.1,rfl⟩

end Spatial
end
end JFlat.Disk.Spherical.Radial
