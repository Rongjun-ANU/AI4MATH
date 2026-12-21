/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.IntrinsicMotion

/-! On every triangulation the intrinsic construction recovers the
original closed state sum. This identifies both conventions for Euler
characteristic and does not require triangulating a second foam. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep
noncomputable section
open Set Filter Topology Rays
open scoped Classical

theorem atom_weight (x : XYZ) (z : ℤ) : Measure 1 (fun y => if y = x then z else 0) z := by
  rw [Measure]
  apply Eventually.of_forall
  intro t
  refine ⟨_,Jump.pt (height t x) z,fun y => ?_⟩
  by_cases h : y = height t x
  · rw [ite_eq_left h]
    rw [Measure]
    convert singleton x z using 1
    ext v
    by_cases e : v = x <;> simp [level,e,h]
  · rw [ite_eq_right h]
    convert zero 0 using 1
    ext v
    by_cases e : v = x <;> simp [level,e,Ne.symm h]

theorem lift_mass {f : XYZ → ℤ} {z : ℤ} (a : Mass f z) : Measure 1 f z := by
  obtain ⟨s,h⟩ := eventually_atTop.mp a
  have out (x : XYZ) (m : x ∉ s) : f x = 0 := by
    have t := h (insert x s) (Finset.subset_insert _ _)
    rwa [Finset.sum_insert m,h s le_rfl,add_eq_right] at t
  have b (u : Finset XYZ) :
      Measure 1 (fun x => if x ∈ u then f x else 0) (∑ x ∈ u, f x) := by
    induction u using Finset.induction_on with
    | empty => simpa using zero 1
    | @insert x t m ih =>
      rw [Finset.sum_insert m]
      convert (atom_weight x (f x)).add ih using 1
      ext y
      by_cases e : y = x <;> simp [e,m]
  have k := b s
  rw [h s le_rfl] at k
  convert k using 1
  ext x
  by_cases p : x ∈ s <;> simp [p,out x]

theorem promote {n : ℕ} {f : XYZ → ℤ} {z : ℤ} (h : Measure n f z) : Measure (n+1) f z := by
  induction n generalizing f z with
  | zero => exact lift_mass h
  | succ n ih =>
    rw [Measure] at h ⊢
    filter_upwards [h] with t k
    obtain ⟨g,d,q⟩ := k
    exact ⟨g,d,fun y => ih (q y)⟩

theorem agrees {M : Mesh} {S : Piece} (p : M.Strata S) (k : S ⊆ M.support) :
    euler S = M.euler S := by
  have b := promote (Mesh.euler_measure p)
  rw [inter_eq_self_of_subset_left k] at b
  exact read b

theorem wire {U : Piece} (d : Segment U) : ∃ a b, closure U = Between a b := by
  obtain ⟨a,b,_,e,c⟩ := d
  refine ⟨a,b,?_⟩
  rw [c,e]
  ext x
  constructor
  · rintro (⟨t,h,k,rfl⟩|rfl|rfl)
    · exact ⟨t,⟨h.le,k.le⟩,rfl⟩
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [PL.Cone.ray]⟩
    · exact ⟨1,⟨zero_le_one,le_rfl⟩,by simp [PL.Cone.ray]⟩
  · rintro ⟨t,⟨l,r⟩,rfl⟩
    rcases l.eq_or_lt with h|h
    · simp [← h,PL.Cone.ray]
    rcases r.eq_or_lt with k|k
    · simp [k,PL.Cone.ray]
    exact .inl ⟨_,h,k,rfl⟩

theorem polygonal (M : Mesh) : Wires M.singular := by
  let t := {E : M.Wire | (M.star E.val).length = 3}
  have f : t.Finite := by let _ : Finite M.Wire := M.wires.finite_toSet; exact toFinite _
  have eq : M.singular = ⋃ E ∈ t, closure E.val := by ext; simp [t,Mesh.singular]
  rw [eq]
  clear eq
  revert f
  generalize t = s
  intro hs
  induction s, hs using Set.Finite.induction_on with
  | empty => simp; exact .nil
  | @insert a s _ _ ih =>
    rw [biUnion_insert]
    exact .cons (wire (M.wire _ a.property)) ih

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

namespace Carrier
variable (D : Drawing V)

def fromMesh : Carrier V where
  level := D.height
  positive := D.positive
  support := D.mesh.support
  poly := D.mesh.polyhedral
  singular := D.mesh.singular
  graph := Sweep.polygonal _
  inside _ m := (D.mesh.singular_point.mp m).1
  bounds := D.limits
  product := D.product
  edge := D.openEdge
  dots := D.marks
  distinct := D.distinct
  interior := D.interior

theorem mesh_degree : (fromMesh D).degree = D.body.degree := by
  rw [D.degree,← Sweep.agrees D.mesh.whole subset_rfl,
    ← Sweep.agrees D.mesh.triple (fromMesh D).inside]
  rfl

theorem mesh_legal (c : Paint) (f : Components D.mesh.regular → ℕ) :
    D.body.legal c f ↔ (fromMesh D).body.legal c f := by
  rw [D.intrinsic]
  change _ ↔ (fromMesh D).Legal c f
  refine and_congr_right fun _ => and_congr_left fun _ => ⟨?_,?_⟩
  · intro h x m
    obtain ⟨a,b⟩ := D.mesh.singular_point.mp m
    exact h x a b
  · intro h x a b
    exact h x (D.mesh.singular_point.mpr ⟨a,b⟩)

def mesh_relabel : Relabel D.body (fromMesh D).body where
  colors c := (Equiv.refl _).subtypeEquiv (mesh_legal D c)
  keeps c f := by
    have k (i : ℕ) : D.body.count c f i = Sweep.euler (band f.val (· ≠ i)) := by
      rw [D.count]
      let _ := D.body.finite
      exact (Sweep.agrees (D.mesh.colored _ i)
        (band_inside f.val i sdiff_subset D.mesh.compact.isClosed)).symm
    exact ⟨k 0,k 1,k 2,.refl _⟩

theorem mesh_pair (k : AtRim V) {b : Bool} (m : (w,b) ∈ Disk.marked)
    (T : Body V) (p : T.Traced) :
    (Stack.close D.body T (D.tester.trace k) p k.2.2).ordinary =
      (Stack.close (fromMesh D).body T ((fromMesh D).trace k) p k.2.2).ordinary :=
  Sheet.scalar_congr ((mesh_relabel D).rational T _ _ _ k.2.2 (edge_twice m))

end Carrier
end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
