/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RetainedUnion

/-! A two-color surface meets the top plane precisely in the closure
of its retained open edges. Projecting vertically through the open
collar also handles limit points on the singular locus. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Body
noncomputable section
open Set Topology Rays Radial Roots
variable {w : Web} {V : View w} (D : Body V) {c : Paint} (f : D.Color c) (k : ℕ)

def traceSet (c : Paint) (k : ℕ) :=
  {x | ∃ u e, e ∈ edges w ∧ rim V e u ∧ hue c e ≠ k ∧ x = D.lid u}

def retained (f : D.Color c) (k : ℕ) := band f.val (· ≠ k)

theorem retained_closed : IsClosed (D.retained f k) := by
  let _ := D.finite
  exact closed_band _ _

theorem contained : D.retained f k ⊆ D.support := by
  let _ := D.finite
  exact band_inside _ _ D.subset D.compact.isClosed

variable (h : D.Traced) (a : D.Collared)

include a in
theorem vertical {x : XYZ} (hx : x ∈ D.regular) (lo : D.height < PL.up x) :
    ∃ m : D.lid (PL.xy x) ∈ D.regular, atom hx = atom m := by
  have hi := (D.limits _ (D.subset hx)).2
  let g := PL.atLevel (PL.xy x)
  let I := Icc (PL.up x) (D.height + 1)
  have cont : Continuous g := by unfold g PL.atLevel; fun_prop
  have s : g '' I ⊆ D.regular := by
    rintro _ ⟨t,⟨l,r⟩,rfl⟩
    exact (a _ t (lo.trans_le l) r).mpr ((a (PL.xy x) _ lo hi).mp hx)
  have l : x ∈ g '' I := ⟨_,⟨le_rfl,hi⟩,rfl⟩
  have r : D.lid (PL.xy x) ∈ g '' I := ⟨_,⟨hi,le_rfl⟩,rfl⟩
  exact ⟨s r,Subtype.ext (connectedComponentIn_eq
    ((isPreconnected_Icc.image _ cont.continuousOn).subset_connectedComponentIn l s r))⟩

include h a in
theorem project {u : PL.Plane} (m : D.lid u ∈ D.retained f k) :
    D.lid u ∈ closure (D.traceSet c k) := by
  let _ := D.finite
  rw [retained,← closure_chosen] at m
  let O := {x | D.height < PL.up x}
  have op : IsOpen O := isOpen_lt continuous_const (by unfold PL.up; fun_prop)
  have l : D.lid u ∈ O := by change D.height < D.height + 1; linarith
  let g := D.lid ∘ PL.xy
  have cont : Continuous g := by unfold g lid PL.xy PL.atLevel; fun_prop
  have s : g '' (O ∩ chosen f.val k) ⊆ D.traceSet c k := by
    rintro _ ⟨x,⟨lo,hx,n⟩,rfl⟩
    obtain ⟨p,e⟩ := D.vertical a hx lo
    obtain ⟨i,hi,r⟩ := (h.top _).mp p
    exact ⟨_,i,hi,r,by rwa [← h.agrees f i hi _ r p,← e],rfl⟩
  exact closure_mono s (image_closure_subset_closure_image cont
    (mem_image_of_mem g (op.inter_closure ⟨l,m⟩)))

include h a in
theorem intersection (T : Set XYZ) (closed : IsClosed T)
    (level : ∀ x ∈ D.support ∩ T, ∃ u, x = D.lid u)
    (top : D.traceSet c k ⊆ T) :
    D.retained f k ∩ T = closure (D.traceSet c k) := by
  apply Subset.antisymm
  · rintro x ⟨m,n⟩
    obtain ⟨u,rfl⟩ := level x ⟨D.contained f k m,n⟩
    exact D.project f k h a m
  · refine closure_minimal (subset_inter ?_ top) ((D.retained_closed f k).inter closed)
    rintro _ ⟨u,e,he,r,n,rfl⟩
    have m := (h.top u).mpr ⟨e,he,r⟩
    have ne : f.val (atom m) ≠ k := by rwa [h.agrees f e he _ r m]
    exact mem_iUnion.mpr ⟨⟨_,ne⟩,subset_closure (mem_connectedComponentIn m)⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Body
