/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.StripLocalOrder

/-! An open edge meets one page for every incident triangle.
The coordinate along the edge is shared by all these pages. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
noncomputable section
open Set Topology Filter Tri
open Unbounded.Shell.Joint
open Rays (XYZ)
open scoped Classical
namespace StripChart

variable {D L : List Cell} {A B : Cell} {p q r s : Node} {e : Node × Node}
  {u v : Param}

theorem Order.no_third (nm : named D = true) (a : A ∈ D) (b : B ∈ D)
    (h : Order A p q r) (k : Order B p q s) (g : A ≠ B) : r ∉ nodes B := by
  intro z
  have sub : (nodes A).all (nodes B).contains = true := by
    apply List.all_eq_true.mpr
    intro n m
    apply List.contains_iff_mem.mpr
    rcases (h.points _).mp m with rfl|rfl|rfl
    · exact k.mem
    · exact k.rotate.mem
    · exact z
  have v := List.all_eq_true.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp nm).2).2 A a) B b
  simp [sub,g] at v

theorem tri_zero (p q r : Node) (d : ℝ) :
    tri p q r (d,0) = mix p.point q.point d := by simp [tri,bary,mix]

theorem shared_edge (ok : test D = true) (nm : named D = true)
    (a : A ∈ D) (b : B ∈ D) (h : Order A p q r) (k : Order B p q s)
    (hu : u ∈ simplex) (hv : v ∈ simplex) :
    tri p q r u = tri p q s v → u = v ∧ (r = s ∨ u.2 = 0) := by
  intro eq
  by_cases same : A = B
  · subst B
    have e := (k.points _).mp h.rotate.rotate.mem
    have rs : r = s :=
      (e.resolve_left h.rotate.rotate.diff).resolve_left h.rotate.diff.symm
    subst s
    exact ⟨h.one_to_one eq,.inl rfl⟩
  have t : u.2 = 0 := by
    by_contra d
    exact h.no_third nm a b k same
      ((Order.contact ok a b h hu (eq.symm ▸ k.inside hv)).2 d)
  have l : v.2 = 0 := by
    by_contra d
    exact k.no_third nm b a h (Ne.symm same)
      ((Order.contact ok b a k hv (eq ▸ h.inside hu)).2 d)
  refine ⟨h.one_to_one (eq.trans ?_),Or.inr t⟩
  simp only [tri,bary,l,zero_smul]

def pageCoord (L : List Cell) (z : ℝ) (A : Cell) (u : Param) :
    Unbounded.Shell.Joint.Axis :=
  (u.1-z,u.2 • Unbounded.Shell.Joint.spoke (L.idxOf A))

theorem rays_eq {i j : ℕ} (h : i < 3) (k : j < 3) (a b : ℝ) :
    a • Unbounded.Shell.Joint.spoke i = b • Unbounded.Shell.Joint.spoke j ↔
      a = b ∧ (i = j ∨ a = 0) := by
  interval_cases i <;> interval_cases j <;>
    simp [Unbounded.Shell.Joint.spoke] <;> grind

theorem pageCoord_eq (z : ℝ) (l : L.length ≤ 3) (a : A ∈ L) (b : B ∈ L) :
    pageCoord L z A u = pageCoord L z B v ↔ u = v ∧ (A = B ∨ u.2 = 0) := by
  have i := lt_of_lt_of_le (List.idxOf_lt_length_of_mem a) l
  have j := lt_of_lt_of_le (List.idxOf_lt_length_of_mem b) l
  rw [pageCoord,pageCoord,Prod.mk.injEq,sub_left_inj,rays_eq i j,List.idxOf_inj a]
  exact ⟨fun ⟨q,r,m⟩ => ⟨Prod.ext q r,m⟩,
    fun ⟨k,m⟩ => ⟨congrArg Prod.fst k,congrArg Prod.snd k,m⟩⟩

theorem bar_iff (ok : test D = true) (nm : named D = true) (m : e ∈ bars D)
    (l : (atBar D e).length ≤ 3) (a : A ∈ atBar D e) (b : B ∈ atBar D e)
    (z : ℝ) (hu : u ∈ simplex) (hv : v ∈ simplex) :
    tri e.1 e.2 (third e A) u = tri e.1 e.2 (third e B) v ↔
      pageCoord (atBar D e) z A u = pageCoord (atBar D e) z B v := by
  have h := bar_order ok nm m a
  have k := bar_order ok nm m b
  have aa := (List.mem_filter.mp a).1
  have bb := (List.mem_filter.mp b).1
  rw [pageCoord_eq z l a b]
  constructor
  · intro eq
    obtain ⟨rfl,r|r⟩ := shared_edge ok nm aa bb h k hu hv eq
    · refine ⟨rfl,Or.inl ?_⟩
      by_contra ne
      exact h.no_third nm aa bb k ne (by rw [r]; exact k.rotate.rotate.mem)
    exact ⟨rfl,Or.inr r⟩
  rintro ⟨rfl,rfl|k⟩
  · rfl
  simp only [tri,bary,k,zero_smul]

def radial (v : XYZ) := v.1 + v.2.1 + v.2.2

theorem radial_axis (i : ℕ) (u : ℝ) : radial (u • Unbounded.Shell.Joint.spoke i) = u := by
  cases i with
  | zero => simp [radial,Unbounded.Shell.Joint.spoke]
  | succ n =>
    cases n <;> simp [radial,Unbounded.Shell.Joint.spoke]

def sheets (n : ℕ) := (Set.univ : Set ℝ) ×ˢ Unbounded.Shell.Joint.legs (List.range n)

theorem reaches (nodup : L.Nodup) {z : ℝ} (ha : 0 < z) (hb : z < 1) :
    ∀ᶠ y in 𝓝 (0 : Unbounded.Shell.Joint.Axis), y ∈ sheets L.length →
      ∃ A ∈ L, ∃ u ∈ simplex, pageCoord L z A u = y := by
  have a : IsOpen {y : Unbounded.Shell.Joint.Axis |
      0 < y.1+z ∧ y.1+z+radial y.2 < 1} := by
    change IsOpen ({y : Unbounded.Shell.Joint.Axis | 0 < y.1+z} ∩ {y | y.1+z+radial y.2 < 1})
    exact (isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt (by unfold radial; fun_prop) continuous_const)
  filter_upwards [a.mem_nhds (show (0 : Unbounded.Shell.Joint.Axis) ∈ _ by
    simp [radial,ha,hb])] with y h
  rintro ⟨_,i,m,t,g,k⟩
  obtain ⟨c,d⟩ := h
  rw [k,radial_axis] at d
  have f := List.mem_range.mp m
  refine ⟨L[i],List.getElem_mem f,(y.1+z,t),⟨c.le,g,d.le⟩,?_⟩
  simp only [pageCoord,nodup.idxOf_getElem i f,add_sub_cancel_right]
  exact Prod.ext rfl k.symm

theorem bar_chart (ok : test D = true) (nm : named D = true) (m : e ∈ bars D)
    (len : (atBar D e).length ≤ 3) {x : XYZ} (hx : OpenBar e x) :
    Neighborhood (support D) x (sheets (atBar D e).length) 0 := by
  have inc := bar_incident ok m hx
  obtain ⟨z,a,b,rfl⟩ := hx
  let L := atBar D e
  refine param_chart inc (fun _ => e.1) (fun _ => e.2) (third e)
    (fun A h => (bar_order ok nm m h).whole) (pageCoord L z)
    (fun _ => by unfold pageCoord; fun_prop) ?_ ?_ ?_
    (reaches ((no_duplicates nm).filter _) a b)
  · intro A i B j u hu v hv
    exact bar_iff ok nm m len i j z hu hv
  · obtain ⟨A,g,l,r⟩ := bar_endpoints m
    have t : A ∈ L := List.mem_filter.mpr ⟨g,Bool.and_eq_true_iff.mpr
      ⟨List.contains_iff_mem.mpr l,List.contains_iff_mem.mpr r⟩⟩
    exact ⟨A,t,(z,0),⟨a.le,le_rfl,by dsimp; linarith⟩,tri_zero _ _ _ _,by simp [pageCoord]⟩
  · intro A h u k
    exact ⟨trivial,L.idxOf A,List.mem_range.mpr (List.idxOf_lt_length_of_mem h),u.2,k.2.1,rfl⟩

end StripChart

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
