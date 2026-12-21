/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PolyZones
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.CWComplex.Classical.Finite

/-! A characteristic map is defined on the entire parameter space.
The closed ball embeds, even for a cell of dimension zero. -/

namespace JFlat.PL.Cuts
noncomputable section
open Set Topology Filter Metric
open scoped Classical

variable {H : ListOfCuts} {x : Space} {S : Set Space} {n : ℕ}

theorem convex_zone (H : ListOfCuts) (x : Space) : Convex ℝ (zone H x) := by
  rw [convex_iff_forall_pos]
  intro y u z v a b ha hb e
  apply in_zone.mpr
  intro f m
  rw [Convex.combo_affine_apply e,smul_eq_mul,smul_eq_mul]
  obtain ⟨i,j⟩ := in_zone.mp u f m
  obtain ⟨k,l⟩ := in_zone.mp v f m
  rcases lt_trichotomy (f x) 0 with h|h|h
  · have p := add_neg (mul_neg_of_pos_of_neg ha (i.mpr h)) (mul_neg_of_pos_of_neg hb (k.mpr h))
    exact ⟨iff_of_true p h,iff_of_false p.not_gt h.not_gt⟩
  · rw [zero_on u f m h,zero_on v f m h,h]
    simp
  · have p := add_pos (mul_pos ha (j.mpr h)) (mul_pos hb (l.mpr h))
    exact ⟨iff_of_false p.not_gt h.not_gt,iff_of_true p h⟩

abbrev DiskSpace (n : ℕ) := Fin n → ℝ

theorem parameters (e : dim H x = n) :
    ∃ g : DiskSpace n →ᵃ[ℝ] Space, IsClosedEmbedding g ∧
      IsOpen (g ⁻¹' zone H x) ∧ g '' (g ⁻¹' zone H x) = zone H x := by
  let E := dir H x
  have d : Module.finrank ℝ (DiskSpace n) = Module.finrank ℝ E := by
    rw [Module.finrank_pi,Fintype.card_fin]
    exact e.symm
  let j : DiskSpace n ≃ₗ[ℝ] E := LinearEquiv.ofFinrankEq _ _ d
  let u := E.subtype.comp j.toLinearMap
  let g := u.toAffineMap + AffineMap.const ℝ (DiskSpace n) x
  have c : IsClosedEmbedding u := LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr (E.subtype_injective.comp j.injective))
  have p : IsClosedEmbedding g := (Homeomorph.addRight x).isClosedEmbedding.comp c
  refine ⟨g,p,open_zone p.continuous ?_,image_preimage_eq_of_subset ?_⟩
  · intro v
    change u v + x - x ∈ E
    rw [add_sub_cancel_right]
    exact (j v).property
  · intro y h
    obtain ⟨v,i⟩ := j.surjective ⟨y-x,difference h⟩
    refine ⟨v,?_⟩
    change (j v).val + x = y
    rw [i]
    exact sub_add_cancel y x

structure Chart (n : ℕ) (O : Set Space) where
  map : PartialEquiv (DiskSpace n) Space
  source : map.source = ball 0 1
  embed : IsClosedEmbedding map
  opens : map '' ball 0 1 = O
  closes : map '' closedBall 0 1 = closure O

theorem chart (e : dim H x = n) (k : IsCompact S) (m : zone H x ⊆ S) :
    Nonempty (Chart n (zone H x)) := by
  obtain ⟨g,c,o,r⟩ := parameters e
  have b := (c.isCompact_preimage k).isBounded.subset (preimage_mono (f := g) m)
  have q : (interior (g ⁻¹' zone H x)).Nonempty := by
    rw [o.interior_eq]
    have a : x ∈ g '' (g ⁻¹' zone H x) := by rw [r]; exact center _ _
    obtain ⟨u,h,_⟩ := a
    exact ⟨u,h⟩
  obtain ⟨h,u,_,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    ((convex_zone H x).affine_preimage g) q b
  rw [o.interior_eq] at u
  let f := g ∘ h.symm
  have j : IsClosedEmbedding f := c.comp h.symm.isClosedEmbedding
  have w : f '' ball 0 1 = zone H x := by
    rw [← u,show f = g ∘ h.symm from rfl,image_comp,h.image_symm,
      preimage_image_eq _ h.injective,r]
  refine ⟨⟨Set.InjOn.toPartialEquiv f (ball 0 1) j.injective.injOn,rfl,j,w,?_⟩⟩
  change f '' closedBall 0 1 = closure (zone H x)
  rw [← w,j.isClosedMap.closure_image_eq_of_continuous j.continuous,
    closure_ball _ (one_ne_zero : (1:ℝ) ≠ 0)]

namespace Chart
variable {O : Set Space} (a : Chart n O)

theorem inverse : ContinuousOn a.map.symm a.map.target := by
  apply a.embed.isEmbedding.continuousOn_iff.mpr
  exact continuousOn_id.congr (fun _ b => a.map.right_inv b)

theorem rim {u : DiskSpace n} (b : u ∈ sphere (0 : DiskSpace n) 1) :
    a.map u ∈ closure O \ O := by
  constructor
  · rw [← a.closes]
    exact mem_image_of_mem _ (sphere_subset_closedBall b)
  · intro j
    have h := a.embed.injective.mem_set_image.mp (a.opens.symm.subset j)
    exact (mem_ball.mp h).ne (mem_sphere.mp b)

end Chart
end
end JFlat.PL.Cuts
