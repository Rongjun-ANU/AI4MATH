/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.SheetColors
import JFlat.Topology
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.Basic

/-! Barycentric realization of the polygon incidence structure. Each
face, edge and vertex has its own coordinate. At a two-page edge the
two closed flags meet in the same geometric segment. At a three-page
edge the common line is removed when taking facets. -/
namespace JFlat.Disk.Spherical.RealSheets
noncomputable section
open Set

abbrev Ends := Nat → Pair
abbrev Coord := Nat ⊕ Nat ⊕ Nat
abbrev Space := Coord → ℝ
def F (i : Nat) : Coord := .inl i
def E (i : Nat) : Coord := .inr (.inl i)
def V (i : Nat) : Coord := .inr (.inr i)

def unit (i : Coord) : Space := fun j => if j = i then 1 else 0
def tri (i e v : Nat) (a b c : ℝ) : Space := fun j =>
  a * unit (F i) j + b * unit (E e) j + c * unit (V v) j

variable {s : Soup} {d : Ends} {x : Space} {i j : Sheet s}

def flag (d : Ends) (i : Sheet s) (e v : Nat) :=
  e < s.lines.length ∧ i.val ∈ s.lines[e]! ∧ (v = (d e).1 ∨ v = (d e).2)

/-- Puncture the zero-skeleton and the three-sheet lines. -/
def Piece (d : Ends) (i : Sheet s) (x : Space) : Prop :=
  x = unit (F i.val) ∨ ∃ e v, flag d i e v ∧ ∃ a b c : ℝ,
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1 ∧
    (0 < a ∨ (s.lines[e]!.length ≤ 2 ∧ 0 < b)) ∧ x = tri i.val e v a b c

def regular (s : Soup) (d : Ends) : Set Space := {x | ∃ i : Sheet s, Piece d i x}

def hit (i : Sheet s) : Set Space :=
  {x | 0 < x (F i.val)} ∪ ⋃ e : Nat, ⋃ (_ : e < s.lines.length ∧ i.val ∈ s.lines[e]! ∧
      s.lines[e]!.length ≤ 2), {x | 0 < x (E e)}

theorem hit_open (i : Sheet s) : IsOpen (hit i) :=
  (isOpen_lt continuous_const (continuous_apply _)).union (isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => isOpen_lt continuous_const (continuous_apply _))

theorem hit_iff : x ∈ hit i ↔ 0 < x (F i.val) ∨ ∃ e, e < s.lines.length ∧
    i.val ∈ s.lines[e]! ∧ s.lines[e]!.length ≤ 2 ∧ 0 < x (E e) := by
  simp [hit,and_assoc]

theorem meets (h : Piece d i x) : x ∈ hit i := by
  rw [hit_iff]
  rcases h with rfl|⟨e,v,u,a,b,c,_,_,_,_,h,rfl⟩
  · exact Or.inl (by simp [unit])
  rcases h with ha|⟨le,hb⟩
  · exact Or.inl (by simpa [tri,unit,F,E,V] using ha)
  exact Or.inr ⟨e,u.1,u.2.1,le,by simpa [tri,unit,F,E,V] using hb⟩

theorem same_line {l : List Nat} (hl : l ∈ s.lines) (hi : i.val ∈ l)
    (hj : j.val ∈ l) (n : l.length ≤ 2) :
    Quot.mk (raw s).related i = Quot.mk _ j := by
  match l with
  | [] => contradiction
  | [a] =>
    have h : i = j := Subtype.ext ((List.mem_singleton.mp hi).trans (List.mem_singleton.mp hj).symm)
    rw [h]
  | [a,b] =>
    have pair : (a,b) ∈ (raw s).bonds := List.mem_filterMap.mpr ⟨[a,b],hl,rfl⟩
    simp at hi hj
    rcases hi with h|h <;> rcases hj with k|k
    · rw [show i = j from Subtype.ext (h.trans k.symm)]
    · apply Quot.sound
      change (i.val,j.val) ∈ (raw s).bonds
      rwa [h,k]
    · symm
      apply Quot.sound
      change (j.val,i.val) ∈ (raw s).bonds
      rwa [k,h]
    · rw [show i = j from Subtype.ext (h.trans k.symm)]
  | _::_::_::_ => simp at n

theorem identify (p : Piece d i x) (h : x ∈ hit j) :
    Quot.mk (raw s).related i = Quot.mk _ j := by
  rw [hit_iff] at h
  by_cases eq : j.val = i.val
  · rw [show j = i from Subtype.ext eq]
  rcases p with rfl|⟨e,v,u,a,b,c,_,_,_,_,_,rfl⟩
  · simp [unit,F,E,eq] at h
  rcases h with f|⟨k,_,hj,l,q⟩
  · simp [tri,unit,F,E,V,eq] at f
  have ke : k = e := by
    by_contra ne
    simp [tri,unit,F,E,V,ne] at q
  subst k
  apply same_line _ u.2.1 hj l
  rw [getElem!_pos s.lines e u.1]
  exact List.getElem_mem _

def zone (s : Soup) (r : Region s) : Set Space :=
  ⋃ i : Sheet s, ⋃ (_ : Quot.mk (raw s).related i = r), hit i

theorem distinct (a : x ∈ regular s d) {r t : Region s}
    (h : x ∈ zone s r) (k : x ∈ zone s t) : r = t := by
  obtain ⟨i,p⟩ := a
  simp only [zone,mem_iUnion] at h k
  obtain ⟨j,rfl,h⟩ := h
  obtain ⟨l,rfl,k⟩ := k
  exact (identify p h).symm.trans (identify p k)

theorem covered (h : Piece d i x) : x ∈ zone s (Quot.mk _ i) :=
  mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨rfl,meets h⟩⟩

theorem separated {x y : Space} (p : Piece d i x) (q : Piece d j y)
    (same : connectedComponentIn (regular s d) x = connectedComponentIn (regular s d) y) :
    Quot.mk (raw s).related i = Quot.mk _ j := by
  let r := Quot.mk (raw s).related i
  let D := connectedComponentIn (regular s d) x
  let B := ⋃ t : Region s, ⋃ (_ : t ≠ r), zone s t
  have op (t : Region s) : IsOpen (zone s t) :=
    isOpen_iUnion fun l => isOpen_iUnion fun _ => hit_open l
  have cov : D ⊆ zone s r ∪ B := by
    intro z hz
    obtain ⟨l,u⟩ := connectedComponentIn_subset _ _ hz
    by_cases b : Quot.mk (raw s).related l = r
    · exact Or.inl (b ▸ covered u)
    exact Or.inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨b,covered u⟩⟩)
  by_contra ne
  have hx : x ∈ D := mem_connectedComponentIn (show x ∈ regular s d from ⟨i,p⟩)
  have hy : y ∈ D := same.ge (mem_connectedComponentIn (show y ∈ regular s d from ⟨j,q⟩))
  have hB : IsOpen B := isOpen_iUnion fun t => isOpen_iUnion fun _ => op t
  have z : y ∈ B := mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨Ne.symm ne,covered q⟩⟩
  obtain ⟨v,hv,a,b⟩ := isPreconnected_connectedComponentIn _ _ (op r) hB cov
    ⟨x,hx,covered p⟩ ⟨y,hy,z⟩
  simp only [B,mem_iUnion] at b
  obtain ⟨t,nt,e⟩ := b
  exact nt (distinct (connectedComponentIn_subset _ _ hv) e a)

end
end JFlat.Disk.Spherical.RealSheets
