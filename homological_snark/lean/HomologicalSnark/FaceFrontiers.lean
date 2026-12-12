import HomologicalSnark.EmbeddingFaces
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Analysis.Normed.Module.Connected

/-! Connected frontiers of the actual disk faces of an embedded graph.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open Set Topology Metric

namespace HomologicalSnark.Singular.EmbeddingFaces

open CategoryTheory AlgebraicTopology in
/-- Every connected surface has one degree-zero singular class over the
binary field, independently of the graph or its face decomposition. -/
theorem surface_betti_zero (X : Type) [TopologicalSpace X] [ChartedSpace Plane X]
    [ConnectedSpace X] :
    Module.finrank F₂ (((singularHomologyFunctor (ModuleCat.{0} F₂) 0).obj coeff).obj (TopCat.of X)) = 1 := by
  let _ := ChartedSpace.locallyPathConnectedSpace Plane X
  let _ : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact (asIso ((TopCat.of X).singularHomology₀ε coeff)).toLinearEquiv.finrank_eq.trans
    (Module.finrank_self F₂)

private theorem nested_connected {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (K : ℕ → Set X) (anti : Antitone K) (closed : ∀ n, IsClosed (K n))
    (conn : ∀ n, IsConnected (K n)) : IsConnected (⋂ n, K n) := by
  refine ⟨IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K anti.directed_ge
    (fun n => (conn n).nonempty) (fun n => (closed n).isCompact) closed,?_⟩
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_iInter closed)).mpr
  intro A B hA hB cover disj
  obtain ⟨U,V,hu,hv,au,bv,uv⟩ := normal_separation hA hB disj
  have inside : (⋂ n, K n) ⊆ U ∪ V := cover.trans (union_subset_union au bv)
  have away : Disjoint (U ∪ V)ᶜ (⋂ n, K n) :=
    disjoint_left.mpr (fun _ hc hk => hc (inside hk))
  obtain ⟨n,hn⟩ := (hu.union hv).isClosed_compl.isCompact.elim_directed_family_closed
    K closed away anti.directed_ge
  have whole : K n ⊆ U ∪ V := fun x hx => by
    by_contra out
    exact disjoint_left.mp hn out hx
  have both : K n ∩ (U ∩ V) = ∅ := by rw [uv.inter_eq,inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint.mp (conn n).isPreconnected U V hu hv whole both with l|r
  · left
    intro x hx
    exact (cover hx).resolve_right (fun b => disjoint_left.mp uv (l (mem_iInter.mp hx n)) (bv b))
  · right
    intro x hx
    exact (cover hx).resolve_left (fun a => disjoint_left.mp uv (au a) (r (mem_iInter.mp hx n)))

private def outer (n : ℕ) : Set Plane := {x | (n : ℝ) + 1 ≤ ‖x‖}

private theorem outer_connected (n : ℕ) : _root_.IsConnected (outer n) := by
  let T := (Ici ((n:ℝ)+1)) ×ˢ (sphere (0 : Plane) 1)
  let f (p : ℝ × Plane) := p.1 • p.2
  have rank : 1 < Module.rank ℝ Plane := Module.one_lt_rank_of_one_lt_finrank (by simp [Plane])
  have connected : _root_.IsConnected T :=
    isConnected_Ici.prod (isConnected_sphere rank 0 (show (0:ℝ) ≤ 1 by norm_num))
  have image : f '' T = outer n := by
    ext x
    constructor
    · rintro ⟨⟨r,u⟩,⟨hr,hu⟩,rfl⟩
      have ru : ‖u‖ = 1 := by simpa using hu
      change (n : ℝ)+1 ≤ r at hr
      change (n : ℝ)+1 ≤ ‖r • u‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith),ru,mul_one]
      exact hr
    · intro hx
      change (n:ℝ)+1 ≤ ‖x‖ at hx
      have pos : 0 < ‖x‖ := by linarith
      refine ⟨(‖x‖,‖x‖⁻¹ • x),⟨hx,?_⟩,?_⟩
      · simp [norm_smul,pos.ne']
      · change ‖x‖ • ‖x‖⁻¹ • x = x
        rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
  rw [← image]
  exact connected.image f (continuous_fst.smul continuous_snd).continuousOn

/-- In a compact Hausdorff ambient space, an open disk has a nonempty,
compact connected frontier. This applies to each disk of the complement
even when there is no injective parametrization of its boundary. -/
theorem disk_frontier_connected {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {U : Set X} (op : IsOpen U) (chart : U ≃ₜ Plane) : IsConnected (frontier U) := by
  let f (p : Plane) : X := (chart.symm p).val
  have emb : IsOpenEmbedding f := op.isOpenEmbedding_subtypeVal.comp chart.symm.isOpenEmbedding
  let K (n : ℕ) := closure (f '' outer n)
  have anti : Antitone K := by
    intro a b h
    apply closure_mono (image_mono ?_)
    intro p hp
    change (b:ℝ)+1 ≤ ‖p‖ at hp
    change (a:ℝ)+1 ≤ ‖p‖
    have ab : (a:ℝ) ≤ b := by exact_mod_cast h
    linarith
  have connected := nested_connected K anti (fun _ => isClosed_closure)
    (fun n => ((outer_connected n).image f emb.continuous.continuousOn).closure)
  suffices eq : frontier U = ⋂ n, K n by rwa [eq]
  ext x
  rw [op.frontier_eq,mem_iInter]
  constructor
  · rintro ⟨hx,out⟩ n
    let D := f '' closedBall 0 ((n:ℝ)+1)
    have closed : IsClosed D := ((isCompact_closedBall ..).image emb.continuous).isClosed
    have all : U ⊆ D ∪ f '' outer n := by
      intro y hy
      let p := chart ⟨y,hy⟩
      have image : f p = y := congrArg Subtype.val (chart.symm_apply_apply _)
      rcases le_total ‖p‖ ((n:ℝ)+1) with h|h
      · exact Or.inl ⟨p,by simpa using h,image⟩
      · exact Or.inr ⟨p,h,image⟩
    have h := closure_mono all hx
    rw [closure_union,closed.closure_eq] at h
    exact h.resolve_left (by rintro ⟨p,_,rfl⟩; exact out (chart.symm p).property)
  · intro hx
    have inside : f '' outer 0 ⊆ U := by
      rintro y ⟨p,_,rfl⟩
      exact (chart.symm p).property
    refine ⟨closure_mono inside (hx 0),?_⟩
    intro hu
    let p := chart ⟨x,hu⟩
    obtain ⟨n,hn⟩ := exists_nat_gt ‖p‖
    let O := f '' ball 0 ((n:ℝ)+1)
    have mem : x ∈ O := ⟨p,by simpa using (show ‖p‖ < (n:ℝ)+1 by linarith),
      congrArg Subtype.val (chart.symm_apply_apply _)⟩
    obtain ⟨y,⟨v,hv,eq⟩,w,hw,eq'⟩ := mem_closure_iff.mp (hx n) O (emb.isOpenMap _ isOpen_ball) mem
    have same : v = w := emb.injective (eq.trans eq'.symm)
    have small : ‖v‖ < (n:ℝ)+1 := by simpa using hv
    rw [same] at small
    exact small.not_ge hw

open CategoryTheory in
/-- Every disk in the complement of the finite graph has a nonempty, compact
connected frontier contained in the graph image. -/
theorem disk_face_frontier {V E : Type} [Finite V] [Finite E] (ends : E → Fin 2 → V)
    {Y : TopCat.{0}} [T2Space Y] [CompactSpace Y] [ChartedSpace Plane Y] (f : graphSpace ends ⟶ Y)
    (t : Face (range f)) (disk : region (range f) t ≃ₜ Plane) :
    _root_.IsConnected (frontier (region (range f) t)) ∧
      IsCompact (frontier (region (range f) t)) ∧ frontier (region (range f) t) ⊆ range f := by
  let _ := ChartedSpace.locallyConnectedSpace Plane Y
  have closed := closed_graph_image ends f
  exact ⟨disk_frontier_connected (region_open closed t) disk, isClosed_frontier.isCompact,
    frontier_region closed t⟩

end HomologicalSnark.Singular.EmbeddingFaces
