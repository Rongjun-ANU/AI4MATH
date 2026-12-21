/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.LocalCone
import JFlat.MeshLinks

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
noncomputable section
open Set Topology Filter PL.Cone
open Rays (XYZ)
open scoped Classical

/-! A ray through an incident open cell stays inside it when
contracted towards the chosen point. Distinct open cells give
disjoint sectors of directions. -/

def sector (x : XYZ) (T : Piece) : Piece := {z | ∃ r : ℝ, 0 < r ∧ ray x z r ∈ T}

def Contract (x : XYZ) (T : Piece) :=
  ∀ y ∈ T, ∀ r ∈ Ioc (0:ℝ) 1, ray x y r ∈ T

variable {x y : XYZ} {U T : Piece}

theorem Contract.scaled (h : Contract x U) (p : y ∈ sector x U) :
    ∃ u : ℝ, 0 < u ∧ ∀ s ∈ Ioc (0:ℝ) u, ray x y s ∈ U := by
  obtain ⟨u,g,k⟩ := p
  refine ⟨u,g,fun s f => ?_⟩
  have d := h _ k (s/u) ⟨div_pos f.1 g,(div_le_one g).mpr f.2⟩
  rwa [ray_ray,div_mul_cancel₀ _ g.ne'] at d

theorem Contract.distinct (a : Contract x U) (b : Contract x T) (e : Disjoint U T) :
    Disjoint (sector x U) (sector x T) := by
  apply disjoint_left.mpr
  intro y m n
  obtain ⟨s,l,p⟩ := a.scaled m
  obtain ⟨t,r,q⟩ := b.scaled n
  have k := lt_min l r
  exact disjoint_left.mp e (p _ ⟨k,min_le_left _ _⟩) (q _ ⟨k,min_le_right _ _⟩)

theorem Contract.tangent_eq (a : Contract x T) (p : PL.Polyhedral (closure T)) :
    closure (sector x T) = tangent (closure T) x := by
  apply Subset.antisymm
  · refine closure_minimal ?_ (PL.Cone.closed p x)
    intro z k
    obtain ⟨s,h,m⟩ := a.scaled k
    exact ⟨s,h,fun r v => subset_closure (m r v)⟩
  · rintro z ⟨s,h,m⟩
    exact PL.Cone.expand x z h (m s ⟨h,le_rfl⟩)

theorem unit_mix {a b r : ℝ} (e : 0 ≤ a) (g : 0 < b) (m : r ∈ Ioc (0:ℝ) 1) :
    0 < (1-r)*a + r*b := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr m.2) e)
      (mul_pos m.1 g)

theorem wire_contract (e : Segment U) (a : x ∈ closure U) : Contract x U := by
  obtain ⟨v,w,_,rfl,c⟩ := e
  obtain ⟨s,g,h,rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = (1-s) • v + s • w := by
    rw [c] at a
    rcases a with ⟨s,h,k,rfl⟩|rfl|rfl
    · exact ⟨s,h.le,k.le,rfl⟩
    · exact ⟨0,le_rfl,zero_le_one,by simp⟩
    · exact ⟨1,zero_le_one,le_rfl,by simp⟩
  rintro _ ⟨t,l,k,rfl⟩ r m
  refine ⟨(1-r)*s+r*t,unit_mix g l m,?_,?_⟩
  · linarith [unit_mix (sub_nonneg.mpr h) (sub_pos.mpr k) m]
  apply Prod.ext
  · simp [ray]; ring
  apply Prod.ext <;> simp [ray] <;> ring

theorem tile_contract (e : Triangle T) (a : x ∈ closure T) : Contract x T := by
  obtain ⟨u,v,w,_,rfl,c⟩ := e
  rw [c] at a
  obtain ⟨i,j,k,l,m,n,f,rfl⟩ := a
  rintro _ ⟨s,t,r,d,g,h,p,rfl⟩ z q
  refine ⟨_,_,_,unit_mix l d q,unit_mix m g q,unit_mix n h q,?_,?_⟩
  · linarith [congrArg (· * z) f,congrArg (· * z) p]
  apply Prod.ext
  · simp [ray,Tri.bary]; ring
  apply Prod.ext <;> simp [ray,Tri.bary] <;> ring

namespace Mesh
variable (M : Mesh) {x : XYZ} {U : Piece}

theorem spans_sector (A : M.Tile) (h : x ∈ closure A.val) :
    closure (sector x A.val) = tangent (closure A.val) x := by
  have e := M.tile A.val A.property
  apply (tile_contract e h).tangent_eq
  obtain ⟨a,b,c,_,_,p⟩ := e
  rw [p]
  exact Tri.flat _ _ _

theorem touches (E : M.Wire) (A : M.Tile) (m : x ∈ closure E.val)
    (h : x ∈ closure A.val) :
    (sector x E.val ∩ closure (sector x A.val)).Nonempty ↔ E.val ⊆ closure A.val := by
  rw [M.spans_sector A h]
  have d := wire_contract (M.wire E.val E.property) m
  constructor
  · rintro ⟨z,u,⟨t,k,f⟩⟩
    obtain ⟨s,p,q⟩ := d.scaled u
    have r := lt_min p k
    exact M.frontier _ (by simp [E.property]) _ (by simp [A.property]) _
      (q _ ⟨r,min_le_left _ _⟩) (f _ ⟨r,min_le_right _ _⟩)
  · intro a
    obtain ⟨y,p⟩ := M.present (U:=E.val) (by simp [pieces,E.property])
    refine ⟨y,⟨1,zero_lt_one,by simpa [ray] using p⟩,1,zero_lt_one,?_⟩
    exact fun t b => a (d _ p t b)

theorem separate_tiles {A B : M.Tile} (m : x ∈ closure A.val) (h : x ∈ closure B.val)
    (d : A ≠ B) : Disjoint (sector x A.val) (sector x B.val) := by
  apply (tile_contract (M.tile _ A.property) m).distinct (tile_contract (M.tile _ B.property) h)
  exact M.separate _ (by simp [A.property]) _ (by simp [B.property])
    fun e => d (Subtype.ext e)

theorem separate_wires {E F : M.Wire} (m : x ∈ closure E.val) (h : x ∈ closure F.val)
    (d : E ≠ F) : Disjoint (sector x E.val) (sector x F.val) := by
  apply (wire_contract (M.wire _ E.property) m).distinct (wire_contract (M.wire _ F.property) h)
  exact M.separate _ (by simp [E.property]) _ (by simp [F.property])
    fun e => d (Subtype.ext e)

theorem star_cone (u : U ∈ M.pieces) (p : x ∈ U) :
    ∀ᶠ y in 𝓝 x, y ∈ M.support ↔ ∃ A ∈ M.star U, y ∈ closure (sector x A.val) := by
  obtain ⟨O,op,m,k⟩ := M.local_star u p
  have many (l : List M.Tile) (s : ∀ A ∈ l, A ∈ M.star U) :
      ∀ᶠ y in 𝓝 x, ∀ A ∈ l, y ∈ closure A.val ↔ y ∈ closure (sector x A.val) := by
    induction l with
    | nil => simp
    | cons A l ih =>
      have c : PL.Polyhedral (closure A.val) := by
        obtain ⟨a,b,c,_,_,f⟩ := M.tile _ A.property
        rw [f]
        exact Tri.flat _ _ _
      filter_upwards [conical c x,ih (fun B h => s B (by simp [h]))] with y g v
      intro B h
      rcases List.mem_cons.mp h with rfl|h
      · rw [M.spans_sector _ (M.star_iff.mp (s _ (by simp)) p)]
        exact g
      · exact v B h
  filter_upwards [op.mem_nhds m,many (M.star U) (fun _ e => e)] with y hy h
  rw [k y hy]
  exact exists_congr fun A => and_congr_right (h A)

end Mesh

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
