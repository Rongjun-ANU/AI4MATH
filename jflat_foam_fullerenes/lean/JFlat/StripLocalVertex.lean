/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.StripLocalCoordinates

/-! The vertex chart is the cone over the checked link. At an open
face the two free barycentric coordinates give a planar neighborhood. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
noncomputable section
open Set Topology Filter Tri
open Unbounded.Shell.Joint
open Rays (XYZ)
open scoped Classical
namespace StripChart

variable {D : List Cell} {p : Node} {A : Cell} {x : XYZ}

theorem pair_eq (p : Node) (A : Cell) :
    directionPair p A = (number (others p A).1,number (others p A).2) := by
  simp only [directionPair,others,beq_iff_eq]
  split_ifs <;> rfl

theorem vertex_chart (ok : test D = true) (nm : named D = true) (hp : p ∈ pool D)
    (h : border p = false) :
    Neighborhood (support D) p.point (Local.fan (graphAt p (atVertex D p))) 0 := by
  let L := atVertex D p
  let q := fun A => (others p A).1
  let r := fun A => (others p A).2
  have data (A) (e : A ∈ L) : A ∈ D ∧ Order A p (q A) (r A) := by
    obtain ⟨a,b⟩ := List.mem_filter.mp e
    exact ⟨a,vertex_order ok nm a (List.contains_iff_mem.mp b)⟩
  have graph : graphAt p L = L.map (fun A => (number (q A),number (r A))) := by
    simp only [graphAt,arms,h,Bool.false_eq_true,↓reduceIte,List.map_nil,List.append_nil]
    exact List.map_congr_left fun A _ => pair_eq p A
  rw [graph]
  refine param_chart (point_incident ok hp) (fun _ => p) q r (fun A e => (data A e).2.whole)
    (fun A => coord (q A) (r A)) (fun _ => coord_continuous _ _) ?_ ?_ ?_ ?_
  · intro A a B b
    exact coord_iff ok nm (data A a).1 (data B b).1 (data A a).2 (data B b).2
  · obtain ⟨A,m,n⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hp)
    exact ⟨A,List.mem_filter.mpr ⟨m,List.contains_iff_mem.mpr n⟩,0,
      by simp [simplex],by simp [tri,bary],coord_zero _ _⟩
  · intro A m u k
    exact ⟨_,List.mem_map.mpr ⟨A,m,rfl⟩,_,_,k.1,k.2.1,rfl⟩
  · have bound : ∀ᶠ y : Local.Vector in 𝓝 0,
        ∀ A ∈ ({A | A ∈ L} : Set Cell), y (number (q A)) + y (number (r A)) < 1 := by
      apply (eventually_all_finite L.finite_toSet).mpr
      intro A _
      have c := (continuous_apply (number (q A)) : Continuous (fun y : Local.Vector =>
        y (number (q A)))).add (continuous_apply (number (r A)))
      exact (c.tendsto 0).eventually (gt_mem_nhds (by simp))
    filter_upwards [bound] with y b
    rintro ⟨e,m,s,t,l,k,rfl⟩
    obtain ⟨A,a,rfl⟩ := List.mem_map.mp m
    have g := b A a
    have i := (data A a).2.different_numbers nm (data A a).1
    have v := coord_at i (s,t)
    change coord (q A) (r A) (s,t) _ + coord (q A) (r A) (s,t) _ < 1 at g
    rw [v.1,v.2] at g
    exact ⟨A,a,(s,t),⟨l,k,g.le⟩,rfl⟩

theorem face_chart (ok : test D = true) (nm : named D = true) (a : A ∈ D)
    (m : Interior A x) : Neighborhood (support D) x (Set.univ : Set PL.Plane) 0 := by
  have inc := inside_only ok nm a m
  obtain ⟨r,s,t,i,j,k,e,rfl⟩ := m
  refine param_chart inc Cell.p Cell.q Cell.r (fun _ _ => rfl)
    (fun _ u => u - (s,t)) (fun _ => by fun_prop) ?_ ?_ (fun _ _ _ _ => trivial) ?_
  · intro B b C c u _ v _
    have p := List.mem_singleton.mp b
    have q := List.mem_singleton.mp c
    subst B C
    exact (ordered ok nm a).one_to_one.eq_iff.trans sub_left_inj.symm
  · exact ⟨A,List.mem_singleton_self _,(s,t),⟨j.le,k.le,by dsimp; linarith⟩,
      by rw [show r = 1-s-t by linarith]; rfl,sub_self _⟩
  · have p : IsOpen {y : Param | 0 < y.1 ∧ 0 < y.2 ∧ y.1+y.2 < 1} := by
      change IsOpen ({y : Param | 0 < y.1} ∩ ({y | 0 < y.2} ∩ {y | y.1+y.2 < 1}))
      exact (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
    have b : ∀ᶠ y : Param in 𝓝 0, 0 < (y+(s,t)).1 ∧ 0 < (y+(s,t)).2 ∧
        (y+(s,t)).1 + (y+(s,t)).2 < 1 :=
      (show Continuous (fun y : Param => y+(s,t)) by fun_prop).continuousAt
        (p.mem_nhds (by simp [j,k]; linarith))
    filter_upwards [b] with y h
    intro _
    exact ⟨_,List.mem_singleton_self A,y+(s,t),⟨h.1.le,h.2.1.le,h.2.2.le⟩,add_sub_cancel_right _ _⟩

end StripChart

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
