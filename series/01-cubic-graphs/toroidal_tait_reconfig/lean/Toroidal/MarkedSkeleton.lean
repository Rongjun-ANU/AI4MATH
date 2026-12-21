import Toroidal.CompressedGraph
import Toroidal.HexagonWalls

/-! The prescribed map on the changed graph in the physical torus, with actual
continuous parametrizations of every ray. Its restriction is a covering of
the physical theta graph. -/
namespace Toroidal.MarkedSkeleton
open Dir TorusCover FlatHexagons EmbeddedHoneycomb Rays FaceCorners HexagonWalls
open HoneycombEuler PhysicalTiles PhysicalGraph Set Topology
noncomputable section

private abbrev Q (K : AddSubgroup Grid) := QuotientAddGroup.mk' (K.map integerGrid)
private def std (K : AddSubgroup Grid) (x : Grid ⧸ K) (d : Dir) :=
  segment K x standardA (standardB+integerGrid (HexagonCover.generator d))
private def site (K : AddSubgroup Grid) (s : Bool) (x : Grid ⧸ K) :=
  cellOrigin K x+Q K (if s then standardB else standardA)

private theorem ends_std (K : AddSubgroup Grid) (x : Grid ⧸ K) (d : Dir) :
    std K x d 0=site K false x ∧ std K x d 1=site K true (x+QuotientAddGroup.mk' _ (HexagonCover.generator d)) := by
  constructor
  · simp [std,EmbeddedHoneycomb.segment,site]
  · change cellOrigin _ x+Q K (standardA+(1:ℝ) • (_-standardA))=_
    rw [one_smul,show standardA+(standardB+integerGrid (HexagonCover.generator d)-standardA)=
      standardB+integerGrid (HexagonCover.generator d) by abel,map_add]
    change _=cellOrigin K (x+_)+Q K standardB
    rw [map_add]; change _=cellOrigin K x+Q K (integerGrid (HexagonCover.generator d))+Q K standardB
    abel

private theorem std_projects (K : AddSubgroup Grid) (z : Grid) (d : Dir) (t : Time) :
    Q K (edge z d t.val)=std K (QuotientAddGroup.mk' K z) d t := by rw [edge,map_add]; rfl

private def rotate (z : Grid) : Grid := (-z.2,z.1)
private def align (p : Plane) : Plane := (-p.2,p.1+1)
private theorem rotated_edge (z : Grid) (d : Dir) (t : Time) :
    align (edge z d t.val)=line (rotate z) d t := by
  cases d <;> apply Prod.ext <;> norm_num [align,rotate,edge,line,standardA,standardB,physA,physB,integerGrid,HexagonCover.generator,offset] <;> ring

private theorem unique_std (K : AddSubgroup Grid) {x y : Grid ⧸ K} {d k : Dir} {t u : Time}
    (h₀ : t≠0) (h₁ : t≠1) (eq : std K x d t=std K y k u) : x=y ∧ d=k ∧ t=u := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  rw [←std_projects,←std_projects] at eq
  have diff : edge z d t.val-edge w k u.val∈K.map integerGrid :=
    (QuotientAddGroup.eq_zero_iff _).1 (show Q K (_-_) = 0 by rw [map_sub,eq,sub_self])
  obtain ⟨i,hi,h⟩ := diff
  have shifted : edge z d t.val=edge (w+i) k u.val := by
    rw [edge,edge] at h ⊢; rw [map_add]; abel_nf at h ⊢; linear_combination -h
  have lt₀ : 0<t.val := lt_of_le_of_ne t.property.1 (fun h => h₀ (Subtype.ext h.symm))
  have lt₁ : t.val<1 := lt_of_le_of_ne t.property.2 (fun h => h₁ (Subtype.ext h))
  have aligned := congrArg align shifted
  rw [rotated_edge,rotated_edge] at aligned
  obtain ⟨cent,dk,tu⟩ := PhysicalEdgeEmbedding.plane_unique _ _ _ _ lt₀ lt₁ aligned
  have zw : z=w+i := Prod.ext (congrArg Prod.snd cent) (neg_inj.mp (congrArg Prod.fst cent))
  have zero : QuotientAddGroup.mk' K i=0 := (QuotientAddGroup.eq_zero_iff _).2 hi
  exact ⟨by rw [zw,map_add,zero,add_zero],dk,tu⟩

private theorem different_std (K : AddSubgroup Grid) (x y : Grid ⧸ K) : site K false x≠site K true y := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  intro h
  have eq : Q K (integerGrid z+standardA)=Q K (integerGrid w+standardB) := by rw [map_add,map_add]; exact h
  have diff : (integerGrid z+standardA)-(integerGrid w+standardB)∈K.map integerGrid :=
    (QuotientAddGroup.eq_zero_iff _).1 (show Q K (_-_) = 0 by rw [map_sub,eq,sub_self])
  obtain ⟨i,_,h⟩ := diff
  have f := congrArg Prod.fst h
  change (i.1:ℝ)=((z.1:ℝ)+(-1/3))-((w.1:ℝ)+(-2/3)) at f
  have v : (3:ℝ)*i.1=3*z.1-3*w.1+1 := by linarith
  have vint : 3*i.1=3*z.1-3*w.1+1 := by exact_mod_cast v
  omega

/-- The two marked vertices of the standard one-face torus. -/
def thetaPt (s : Bool) := site (⊤ : AddSubgroup Grid) s 0

/-- The three physical segments from the first theta vertex to the second. -/
def thetaArc (d : Dir) : Path (thetaPt false) (thetaPt true) :=
  ⟨⟨std ⊤ 0 d,continuous_segment _ _ _ _⟩,(ends_std _ _ _).1,by
    change std ⊤ 0 d 1=site ⊤ true 0; rw [(ends_std _ _ _).2]
    apply congrArg (site ⊤ true); rw [zero_add]; exact (QuotientAddGroup.eq_zero_iff _).2 (by trivial)⟩

theorem thetaArc_formula (d : Dir) (t : Time) :
    thetaArc d t=Q ⊤ (standardA+t.val • ((standardB+integerGrid (HexagonCover.generator d))-standardA)) := by
  change cellOrigin (⊤ : AddSubgroup Grid) 0+Q ⊤ (standardA+t.val • ((standardB+integerGrid (HexagonCover.generator d))-standardA))=_
  rw [map_zero,zero_add]

theorem theta_embeds : IsEmbedding (TopologicalGraph.realize (fun (_ : Dir) (s : Bool) => s) thetaPt thetaArc) := by
  let : T1Space (Realization (⊤ : AddSubgroup Grid)) := QuotientAddGroup.t1Space_iff.mpr
    (grid_embedding.isClosedMap _ (isClosed_discrete _))
  apply TopologicalGraph.embedding
  · intro s t h; cases s <;> cases t
    · rfl
    · exact (different_std ⊤ 0 0 h).elim
    · exact (different_std ⊤ 0 0 h.symm).elim
    · rfl
  · intro d t l r s eq; cases s
    · exact l (unique_std ⊤ (x:=0) (y:=0) (d:=d) (k:=flat) (u:=0) l r (eq.trans (thetaArc flat).source.symm)).2.2
    · exact r (unique_std ⊤ (x:=0) (y:=0) (d:=d) (k:=flat) (u:=1) l r (eq.trans (thetaArc flat).target.symm)).2.2
  · intro d t l r k u h
    obtain ⟨_,eq,tu⟩ := unique_std ⊤ (x:=0) (y:=0) (d:=d) (k:=k) (u:=u) l r h
    exact ⟨eq,tu⟩

variable {a b : ℤ} [Fintype (X a b)] (c : Labels a b) (hc : Proper c)
variable (K : AddSubgroup Grid) (chart : Grid ⧸ K ≃ BranchOn c false)
variable (walk : ∀ z d, chart (QuotientAddGroup.mk' K (z+HexagonCover.generator d))=
  HexagonCover.shift c hc d (chart (QuotientAddGroup.mk' K z)))

private def modelSite : End c → Realization K
  | .inl s => site K false (chart.symm s)
  | .inr s => site K true (chart.symm ((opposite c hc flat).symm s))

include walk in
private theorem transition (s : BranchOn c false) (d : Dir) :
    chart.symm ((opposite c hc flat).symm (opposite c hc d s))=
      chart.symm s+QuotientAddGroup.mk' K (HexagonCover.generator d) := by
  obtain ⟨z,hz⟩ := QuotientAddGroup.mk'_surjective K (chart.symm s)
  apply chart.injective
  rw [chart.apply_symm_apply,←hz,←map_add,walk, hz,chart.apply_symm_apply]; rfl

private def modelArc (walk : ∀ z d, chart (QuotientAddGroup.mk' K (z+HexagonCover.generator d))=
    HexagonCover.shift c hc d (chart (QuotientAddGroup.mk' K z))) (e : CompressedGraph.Edge c) :
    Path (modelSite c hc K chart (CompressedGraph.ends c hc e false))
      (modelSite c hc K chart (CompressedGraph.ends c hc e true)) :=
  ⟨⟨std K (chart.symm e.1) e.2,continuous_segment _ _ _ _⟩,(ends_std _ _ _).1,by
    change std K (chart.symm e.1) e.2 1=site K true _
    rw [(ends_std _ _ _).2,transition c hc K chart walk]⟩

private def model := TopologicalGraph.realize (CompressedGraph.ends c hc) (modelSite c hc K chart) (modelArc c hc K chart walk)

include walk in
private theorem model_embedding : IsEmbedding (model c hc K chart walk) := by
  let : T1Space (Realization K) := QuotientAddGroup.t1Space_iff.mpr (grid_embedding.isClosedMap _ (isClosed_discrete _))
  apply TopologicalGraph.embedding
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (chart.symm.injective (origin_injective _ (add_right_cancel h)))
    · exact (different_std K _ _ h).elim
    · exact (different_std K _ _ h.symm).elim
    · exact congrArg Sum.inr ((opposite c hc flat).symm.injective (chart.symm.injective (origin_injective _ (add_right_cancel h))))
  · rintro ⟨x,d⟩ t l r (z|z) eq
    · exact l (unique_std K l r (eq.trans (ends_std K (chart.symm z) flat).1.symm)).2.2
    · have endFlat := (ends_std K (chart.symm ((opposite c hc flat).symm z)) flat).2
      rw [show HexagonCover.generator flat=0 from rfl,map_zero,add_zero] at endFlat
      exact r (unique_std K l r (eq.trans endFlat.symm)).2.2
  · intro e t l r f u eq
    obtain ⟨xy,dk,tu⟩ := unique_std K l r eq
    exact ⟨Prod.ext (chart.symm.injective xy) dk,tu⟩

private theorem model_image : range (model c hc K chart walk)=drawing K := by
  rw [model,TopologicalGraph.realize_range]
  have edgeColor (e : CompressedGraph.Edge c) : range (modelArc c hc K chart walk e)⊆modelColor K e.2 :=
    fun _ h => mem_iUnion.mpr ⟨chart.symm e.1,h⟩
  ext y; constructor
  · rintro (⟨s,rfl⟩|h)
    · cases s with
      | inl s => exact mem_iUnion.mpr ⟨flat,edgeColor (s,flat) (modelArc c hc K chart walk (s,flat)).source_mem_range⟩
      | inr s =>
        let e : CompressedGraph.Edge c := ((opposite c hc flat).symm s,flat)
        have e' : CompressedGraph.ends c hc e true=Sum.inr s := congrArg Sum.inr ((opposite c hc flat).apply_symm_apply s)
        exact mem_iUnion.mpr ⟨flat,edgeColor e (congrArg (modelSite c hc K chart) e' ▸ (modelArc c hc K chart walk e).target_mem_range)⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp h; exact mem_iUnion.mpr ⟨e.2,edgeColor e he⟩
  · intro h; right
    obtain ⟨d,hd⟩ := mem_iUnion.mp h
    obtain ⟨x,t,eq⟩ := mem_iUnion.mp hd
    exact mem_iUnion.mpr ⟨(chart x,d),t,by change std K (chart.symm (chart x)) d t=y; rwa [chart.symm_apply_apply]⟩

include walk in
/-- The homeomorphism on the actual physical one-skeleton, with every
parameter point of every ray prescribed in source-to-sink orientation. -/
theorem marked_graph (cop : IsCoprime a b) (s : BranchOn c false) :
    ∃ g : ↥(support c) ≃ₜ ↥(drawing K),
      (∀ (e : CompressedGraph.Edge c) (t : unitInterval),
        ∃ x : ↥(support c), x.val=CompressedGraph.arc c hc e t ∧
          (g x).val=std K (chart.symm e.1) e.2 t) ∧
      ∀ (d : Dir) (x : ↥(support c)), x.val∈changed c d ↔ (g x).val∈modelColor K d := by
  let U : TopologicalGraph.Space (CompressedGraph.ends c hc) ≃ₜ ↥(support c) := CompressedGraph.supportChart c hc cop s
  let T : TopologicalGraph.Space (CompressedGraph.ends c hc) ≃ₜ ↥(drawing K) :=
    (model_embedding c hc K chart walk).toHomeomorph.trans (Homeomorph.setCongr (model_image c hc K chart walk))
  let g := U.symm.trans T
  have traceAt (e : CompressedGraph.Edge c) (t : unitInterval) :
      ∃ x : ↥(support c), x.val=CompressedGraph.arc c hc e t ∧
        (g x).val=std K (chart.symm e.1) e.2 t := by
    let z : TopologicalGraph.Space (CompressedGraph.ends c hc) := TopologicalGraph.edge _ e t
    exact ⟨U z,rfl,by change (T (U.symm (U z))).val=_; rw [U.symm_apply_apply]; rfl⟩
  refine ⟨g,traceAt,fun d x => ⟨?_,?_⟩⟩
  · intro h
    rw [←CompressedGraph.color_image c hc cop s] at h
    obtain ⟨u,t,hit⟩ := mem_iUnion.mp h
    obtain ⟨v,hv,gv⟩ := traceAt (u,d) t
    have eq : v=x := Subtype.ext (hv.trans hit)
    exact mem_iUnion.mpr ⟨chart.symm u,t,eq ▸ gv.symm⟩
  · intro h; obtain ⟨u,t,h⟩ := mem_iUnion.mp h
    obtain ⟨v,hv,gv⟩ := traceAt (chart u,d) t
    rw [chart.symm_apply_apply] at gv
    have eq := g.injective (Subtype.ext (gv.trans h))
    rw [←eq,hv,←CompressedGraph.color_image c hc cop s]; exact mem_iUnion.mpr ⟨chart u,t,rfl⟩

/-- The theta graph in the ordinary target torus is the image of the walls of
the standard hexagon tiling. -/
def thetaGraph : Set (Plane ⧸ integerGrid.range) :=
  QuotientAddGroup.mk' integerGrid.range '' {p | ∃ z : Grid, gauge (p-integerGrid z)=1}

theorem drawing_preimage (K : AddSubgroup Grid) : drawing K=(projection integerGrid K) ⁻¹' thetaGraph := by
  ext y; obtain ⟨p,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  rw [on_wall]; constructor
  · intro h; exact ⟨p,h,rfl⟩
  · rintro ⟨q,⟨z,hz⟩,eq⟩
    let Q₀ := QuotientAddGroup.mk' integerGrid.range
    change Q₀ q=Q₀ p at eq
    obtain ⟨i,hi⟩ := (QuotientAddGroup.eq_zero_iff _).1 (show Q₀ (q-p)=0 by rw [map_sub,eq,sub_self])
    refine ⟨z-i,?_⟩
    rw [map_sub,hi,show p-(integerGrid z-(q-p))=q-integerGrid z by abel]; exact hz

/-- The prescribed map on the entire original graph is a genuine covering
of the one-face theta graph. This statement uses neither the determinant
identity nor a surface extension. -/
theorem graph_cover (cop : IsCoprime a b) (pos : 0<nBranch c) (s : BranchOn c false) :
    ∃ (K : AddSubgroup Grid) (chart : Grid ⧸ K ≃ BranchOn c false)
      (g : ↥(support c) ≃ₜ ↥(drawing K)) (f : ↥(support c) → ↥thetaGraph),
      IsCoveringMap f ∧ (∀ y, Nat.card (f ⁻¹' {y})=Nat.card (BranchOn c false)) ∧
      (∀ x, (f x).val=projection integerGrid K (g x).val) ∧
      (∀ (e : CompressedGraph.Edge c) (t : unitInterval),
        ∃ x : ↥(support c), x.val=CompressedGraph.arc c hc e t ∧
          (g x).val=segment K (chart.symm e.1) standardA (standardB+integerGrid (HexagonCover.generator e.2)) t) ∧
      ∀ (d : Dir) (x : ↥(support c)), x.val∈changed c d ↔ (g x).val∈modelColor K d := by
  obtain ⟨K,chart,walk,cover,count,_⟩ := HexagonCover.actual_lattice_cover c hc cop pos s
  obtain ⟨g,arcs,colors⟩ := marked_graph c hc K chart walk cop s
  let proj := projection integerGrid K
  let G := g.trans (Homeomorph.setCongr (drawing_preimage K))
  let f := thetaGraph.restrictPreimage proj ∘ G
  refine ⟨K,chart,g,f,(cover.restrictPreimage thetaGraph).comp_homeomorph G,fun y => ?_,fun _ => rfl,arcs,colors⟩
  let fiber : (f ⁻¹' {y}) ≃ (proj ⁻¹' {y.val}) :=
    { toFun := fun p => ⟨(G p.val).val,congrArg Subtype.val (show f p.val=y from p.property)⟩
      invFun := fun q =>
        let v : ↥(proj ⁻¹' thetaGraph) := ⟨q.val,by
          change proj q.val∈thetaGraph; rw [show proj q.val=y.val from q.property]; exact y.property⟩
        ⟨G.symm v,Subtype.ext (by change proj (G (G.symm v)).val=y.val; rw [G.apply_symm_apply]; exact q.property)⟩
      left_inv := fun p => Subtype.ext (G.symm_apply_apply p.val)
      right_inv := fun q => by
        apply Subtype.ext
        change (G (G.symm _)).val=q.val
        rw [G.apply_symm_apply] }
  exact (Nat.card_congr fiber).trans (count y.val)

end
end Toroidal.MarkedSkeleton
