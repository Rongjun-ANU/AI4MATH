import Toroidal.PhysicalGraph

namespace Toroidal.EmbeddedRays
open Dir Rays HoneycombEuler FaceCorners EmbeddedHoneycomb RayTraceCover PhysicalGraph Set Relation Topology
noncomputable section
variable {a b : ℤ}
private abbrev V (a b : ℤ) := Vertex (TorusCell a b)

private theorem join_injective {Y : Type*} [TopologicalSpace Y] {x y z : Y}
    (p : Path x y) (q : Path y z) (hp : Function.Injective p) (hq : Function.Injective q)
    (cut : ∀ t ∈ range p, t∈range q → t=y) : Function.Injective (p.trans q) := by
  intro s t eq
  simp only [Path.trans_apply] at eq
  split_ifs at eq with hs ht ht
  · have e := congrArg Subtype.val (hp eq); exact Subtype.ext (by dsimp at e; linarith)
  · have middle := cut _ ⟨_,rfl⟩ ⟨_,eq.symm⟩
    have e := congrArg Subtype.val (hq ((eq.symm.trans middle).trans q.source.symm))
    dsimp at e; exfalso; linarith
  · have middle := cut _ ⟨_,eq.symm⟩ ⟨_,rfl⟩
    have e := congrArg Subtype.val (hq (middle.trans q.source.symm))
    dsimp at e; exfalso; linarith
  · have e := congrArg Subtype.val (hq eq); exact Subtype.ext (by dsimp at e; linarith)

private theorem no_cycle {Y : Type*} {R : Y → Y → Prop} {u : Y} (acc : Acc (fun x y => R y x) u) :
    ∀ v, R u v → ¬ ReflTransGen R v u := by
  induction acc with
  | intro u _ ih =>
    intro v uv vu
    rcases vu.cases_head with eq|⟨w,vw,wu⟩
    · subst v; exact ih u uv u uv .refl
    · exact ih v uv w vw (wu.tail uv)

private theorem accessible {Y : Type*} {R : Y → Y → Prop} (uniq : Relator.RightUnique R)
    {t : Y} (stop : ∀ v, ¬ R t v) {u : Y} (q : ReflTransGen R u t) : Acc (fun x y => R y x) u := by
  induction q using ReflTransGen.head_induction_on with
  | refl => exact .intro _ fun v e => (stop v e).elim
  | @head u v e _ ih => exact .intro _ fun w h => uniq e h ▸ ih

private def straight (x : TorusCell a b) (d : Dir) :
    Path (point (false,x)) (point (true,x+project a b (offset d))) :=
  ⟨⟨edgePath x d,continuous_segment _ _ _ _⟩,(endpoints _ _).1,(endpoints _ _).2⟩

private theorem segment_arc (u : V a b) (d : Dir) :
    ∃ p : Path (point u) (point (neighbor u d)), range p=edgeSet u d ∧ Function.Injective p := by
  obtain ⟨s,x⟩ := u; cases s
  · exact ⟨straight x d,rfl,(PhysicalEdgeEmbedding.edge_embeds x d).injective⟩
  · let y := x-project a b (offset d)
    let p := straight y d
    have hy : y+project a b (offset d)=x := sub_add_cancel _ _
    refine ⟨p.symm.cast (congrArg (fun z => point (true,z)) hy.symm) rfl,p.symm_range,?_⟩
    exact (PhysicalEdgeEmbedding.edge_embeds y d).injective.comp unitInterval.symm_bijective.injective

private theorem ends_of_cell (u : V a b) (d : Dir) :
    (tip (cell u d,d) false=u ∧ tip (cell u d,d) true=neighbor u d) ∨
    (tip (cell u d,d) false=neighbor u d ∧ tip (cell u d,d) true=u) := by
  obtain ⟨s,x⟩ := u; cases s
  · exact Or.inl ⟨rfl,rfl⟩
  · right; simp [tip,cell,neighbor]

theorem vertex_on_segment {u v : V a b} {d : Dir} (hit : point v∈edgeSet u d) :
    v=u ∨ v=neighbor u d := by
  obtain ⟨t,h⟩ := hit
  have f : v=tip (cell u d,d) false ∨ v=tip (cell u d,d) true := by
    by_cases h₀ : t=0
    · subst t; exact Or.inl (point_injective (h.symm.trans (endpoints _ _).1))
    by_cases h₁ : t=1
    · subst t; exact Or.inr (point_injective (h.symm.trans (endpoints _ _).2))
    exact (interior_not_vertex _ _ _ h₀ h₁ v h).elim
  rcases ends_of_cell u d with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] at f
  · exact f
  · exact f.symm

theorem vertex_on_trace (c : Labels a b) (rev : Bool) (k : Dir) (u v : V a b) :
    point v∈traceSet c rev k u ↔ ReflTransGen (RayStep c rev k) u v := by
  constructor
  · rintro (eq|⟨w,d,reach,out,hit⟩)
    · rw [point_injective eq]
    · rcases vertex_on_segment hit with rfl|rfl
      · exact reach
      · exact reach.tail ⟨d,out,rfl⟩
  · intro q; rcases q.cases_tail with rfl|⟨w,reach,d,out,rfl⟩
    · exact Or.inl rfl
    · obtain ⟨p,rng,_⟩ := segment_arc w d
      exact Or.inr ⟨w,d,reach,out,rng ▸ p.target_mem_range⟩

variable [Fintype (TorusCell a b)] (c : Labels a b) (hc : Proper c)

private theorem overlap_at_next {rev k u d} (out : port u.1 rev (frameAt c u) k d)
    (backwards : ¬ReflTransGen (RayStep c rev k) (neighbor u d) u)
    (x) (hd : x∈edgeSet u d) (ht : x∈traceSet c rev k (neighbor u d)) : x=point (neighbor u d) := by
  let v := neighbor u d
  have step := segment_arc u d
  have notU : point u∉traceSet c rev k v := fun h => backwards ((vertex_on_trace c rev k v u).1 h)
  by_cases eq : x=point (neighbor u d)
  · exact eq
  exfalso
  have notVertex (w : V a b) : x≠point w := by
    rintro rfl
    rcases vertex_on_segment hd with rfl|rfl
    · exact notU ht
    · exact eq rfl
  obtain ⟨t,rt⟩ := hd
  have nt₀ : 0<t.val := by
    apply lt_of_le_of_ne t.property.1; intro h
    rw [show t=0 from Subtype.ext h.symm] at rt
    exact notVertex _ (rt.symm.trans (endpoints _ _).1)
  have nt₁ : t.val<1 := by
    apply lt_of_le_of_ne t.property.2; intro h
    rw [show t=1 from Subtype.ext h] at rt
    exact notVertex _ (rt.symm.trans (endpoints _ _).2)
  rcases ht with he|⟨w,j,reach,emit,same⟩
  · exact eq he
  obtain ⟨s,rs⟩ := same
  obtain ⟨cells,dirs,_⟩ := PhysicalEdgeEmbedding.interior_unique _ _ _ _ nt₀ nt₁ (rt.trans rs.symm)
  have sets : edgeSet u d=edgeSet w j := by unfold edgeSet; rw [cells,dirs]
  obtain ⟨p,rng,_⟩ := step
  exact notU (Or.inr ⟨w,j,reach,emit,sets ▸ rng ▸ p.source_mem_range⟩)

/-- Every whole compressed edge, between its two specified branches, has
an injective parametrization in the original torus, including its endpoints. -/
theorem embedded_ray (s : End c) (k : Dir) :
    ∃ p : Path (point (vertex c s)) (point (vertex c (cross c hc k s))),
      range p=traceSet c (side s) k (vertex c s) ∧ IsEmbedding p := by
  let : T1Space (Realization (lattice a b)) := QuotientAddGroup.t1Space_iff.mpr
    (TorusCover.grid_embedding.isClosedMap _ (isClosed_discrete _))
  let t := vertex c (cross c hc k s)
  let rev := side s
  have flip : side (cross c hc k s)= !rev := by cases s <;> rfl
  have stop (v) : ¬RayStep c rev k t v := by
    simpa only [flip,Bool.not_not] using RayTraceCover.no_return c hc (cross c hc k s) k v
  have single := RayTraceCover.unique c hc rev k
  have path {u} (q : ReflTransGen (RayStep c rev k) u t) (ne : u≠t) :
      ∃ p : Path (point u) (point t), range p=traceSet c rev k u ∧ Function.Injective p := by
    induction q using ReflTransGen.head_induction_on with
    | refl => exact (ne rfl).elim
    | @head u v edge tail ih =>
      obtain ⟨d,out,rfl⟩ := edge
      obtain ⟨p,rng,inj⟩ := segment_arc u d
      have first : RayStep c rev k u (neighbor u d) := ⟨d,out,rfl⟩
      have rest := no_cycle (accessible single stop (tail.head first)) _ first
      rw [front c hc _ _ out]
      by_cases endHere : neighbor u d=t
      · rw [←endHere]
        have stopHere (w) : ¬RayStep c rev k (neighbor u d) w := fun h => stop w (endHere ▸ h)
        have endSet : traceSet c rev k (neighbor u d)={point (neighbor u d)} := by
          ext x; constructor
          · rintro (h|⟨w,j,h,e,_⟩)
            · exact h
            · obtain rfl := (reflTransGen_iff_eq stopHere).1 h; exact (stopHere _ ⟨j,e,rfl⟩).elim
          · exact fun h => Or.inl h
        rw [endSet,←rng,union_eq_left.mpr (singleton_subset_iff.mpr p.target_mem_range)]
        exact ⟨p,rfl,inj⟩
      · obtain ⟨q,hq,iq⟩ := ih endHere
        exact ⟨p.trans q,by rw [Path.trans_range,rng,hq],
          join_injective p q inj iq (fun x h g => overlap_at_next c out rest x (rng ▸ h) (hq ▸ g))⟩
  have distinct : vertex c s≠t := by
    intro eq
    have init := direction_port c hc s k
    exact stop _ (eq ▸ (show RayStep c rev k (vertex c s) (neighbor (vertex c s) _) from ⟨_,init,rfl⟩))
  obtain ⟨p,rng,inj⟩ := path (traversal c hc s k) distinct
  exact ⟨p,rng,(p.continuous.isClosedEmbedding inj).isEmbedding⟩

end
end Toroidal.EmbeddedRays
