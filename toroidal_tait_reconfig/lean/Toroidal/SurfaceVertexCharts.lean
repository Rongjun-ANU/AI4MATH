import Toroidal.StripNeighborhood

/-! Read a vertex rotation from actual planar chart coordinates. The two
core rays are horizontal. The determinant of the three charted exits tells
which side contains the third edge. -/
namespace Toroidal.SurfaceVertexCharts
open Cellular Cellular.Rotation SingularCurves CollarIntersection FactorIntersection StripNeighborhood
open Set Topology
noncomputable section
private abbrev I := unitInterval
private abbrev Plane := ℝ × ℝ

private def wedge (p q : Plane) := p.1*q.2-p.2*q.1
def turn (r : Dir → Plane) := wedge (r .flat) (r .left)+wedge (r .left) (r .up)+wedge (r .up) (r .flat)
private def forward (o : Bool) : Dir := if o then .up else .left
private def back (o : Bool) : Dir := if o then .left else .up
private def horizontal (o : Bool) (k : Dir) : ℤ := if k=.flat then 0 else if k=forward o then 1 else -1
private def vertical (k : Dir) : ℤ := if k=.flat then 1 else 0
private def minor (o : Bool) (k l : Dir) := horizontal o k*vertical l-vertical k*horizontal o l
private def model (o : Bool) (x y : ℝ) (k : Dir) : Plane :=
  ((horizontal o k:ℝ)+x*(vertical k:ℝ),y*(vertical k:ℝ))

private theorem six_orders : ∀ (p : Equiv.Perm Dir) (o : Bool),
    minor o (p .flat) (p .left)+minor o (p .left) (p .up)+minor o (p .up) (p .flat)=
      (if positiveExit p o then 2 else -2) := by decide

/-- The ordinary counterclockwise orientation of three straight rays reads
the side of the third ray. Its tangential displacement can be arbitrary. -/
theorem turn_reads_side (p : Equiv.Perm Dir) (o : Bool) (r : Dir → Plane)
    (fwd : r (p.symm (forward o))=(1,0)) (bwd : r (p.symm (back o))=(-1,0))
    (positive : 0<turn r) :
    if positiveExit p o then 0<(r (p.symm .flat)).2 else (r (p.symm .flat)).2<0 := by
  let h := r (p.symm .flat)
  have repr (d : Dir) : r d=model o h.1 h.2 (p d) := by
    obtain ⟨k,rfl⟩ := p.symm.surjective d
    rw [Equiv.apply_symm_apply]
    cases o <;> cases k <;> first
      | simpa [model,horizontal,vertical,forward] using fwd
      | simpa [model,horizontal,vertical,forward,back] using bwd
      | simp [h,model,horizontal,vertical]
  have pair (k l) : wedge (model o h.1 h.2 k) (model o h.1 h.2 l)=h.2*(minor o k l:ℝ) := by
    dsimp [wedge,model,minor]; push_cast; ring
  unfold turn at positive
  simp_rw [repr,pair] at positive
  rw [←mul_add,←mul_add,←Int.cast_add,←Int.cast_add,six_orders] at positive
  change if positiveExit p o then 0<h.2 else h.2<0
  cases e : positiveExit p o <;> simp [e] at positive ⊢ <;> linarith

variable {V E : Type} [Fintype V] [Fintype E] {M : Rotation V E} {S : TopCat.{0}}
variable (c : Tait M) (pt : V → S) (P : ∀ e, Path (pt (Drawing.graphEnds M e false)) (pt (Drawing.graphEnds M e true)))
variable (A : Strips (coreEdges c pt P)) (orient : E → Bool)

private def near (finish : Bool) (t z : I) := if finish then z≤t else t≤z
def exits (pt : V → S) (P : ∀ e, Path (pt (Drawing.graphEnds M e false)) (pt (Drawing.graphEnds M e true)))
    (v : V) (chart : OpenPartialHomeomorph S Plane) (probe : Dir → I) (d : Dir) : Plane :=
  chart (P (M.edge (v,d)) (probe d))

/-- An oriented disk chart around an actual three-valent vertex. Initial
edge segments are radial in this chart. Its height coordinate is the
normal coordinate of the incident strip rectangles. -/
structure VertexDisk (c : Tait M) (pt : V → S)
    (P : ∀ e, Path (pt (Drawing.graphEnds M e false)) (pt (Drawing.graphEnds M e true)))
    (A : Strips (coreEdges c pt P)) (orient : E → Bool) (v : V) where
  chart : OpenPartialHomeomorph S Plane
  center : pt v∈chart.source ∧ chart (pt v)=0
  probe : Dir → I
  interior : ∀ d, probe d∈Ioo 0 1
  localArcs : ∀ d t, near (M.incidence (v,d)).2 t (probe d) →
    P (M.edge (v,d)) t∈chart.source ∧
      chart (P (M.edge (v,d)) t)∈segment ℝ 0 (exits pt P v chart probe d)
  covered : chart.source ⊆ ⋃ j,range (A.tile j)
  height : ∀ j r u, A.tile j (r,u)∈chart.source →
    (chart (A.tile j (r,u))).2 = u.val-CollarDuality.center.val
  forwardRay : exits pt P v chart probe ((c.frame v).symm (forward (outgoing c orient v)))=(1,0)
  backwardRay : exits pt P v chart probe ((c.frame v).symm (back (outgoing c orient v)))=(-1,0)
  positive : 0<turn (exits pt P v chart probe)

namespace VertexDisk
variable {c : Tait M} {pt : V → S}
  {P : ∀ e, Path (pt (Drawing.graphEnds M e false)) (pt (Drawing.graphEnds M e true))}
  {A : Strips (coreEdges c pt P)} {orient : E → Bool} {v : V}
  (D : VertexDisk c pt P A orient v)

include D in
theorem read_port (d : Dir) (col : c.frame v d=.flat) :
    A.endSide (P (M.edge (v,d))).toContinuousMap (M.incidence (v,d)).2
      (positiveExit (c.frame v) (outgoing c orient v)) := by
  have slot : (c.frame v).symm .flat=d := (c.frame v).symm_apply_eq.mpr col.symm
  have sign := turn_reads_side (c.frame v) (outgoing c orient v) _ D.forwardRay D.backwardRay D.positive
  rw [slot] at sign
  have selfNear : near (M.incidence (v,d)).2 (D.probe d) (D.probe d) := by simp [near]
  have localPoint := (D.localArcs d _ selfNear).1
  obtain ⟨j,⟨r,u⟩,hits⟩ := mem_iUnion.mp (D.covered localPoint)
  have height := D.height j r u (hits ▸ localPoint)
  rw [hits] at height
  change (exits pt P v D.chart D.probe d).2=_ at height
  refine ⟨D.probe d,D.interior d,⟨j,r,u,?_,hits⟩,?_⟩
  · cases h : positiveExit (c.frame v) (outgoing c orient v) <;> simp [h] at sign ⊢
    · change u.val<CollarDuality.center.val; linarith
    · change CollarDuality.center.val<u.val; linarith
  · intro t ht
    obtain ⟨k,⟨r',u'⟩,eq⟩ := mem_iUnion.mp (D.covered (D.localArcs d t ht).1)
    exact ⟨k,r',u',eq⟩
end VertexDisk

/-- Oriented surface charts, the actual edge germs and matching strip
heights suffice; the side of any edge is derived inside the proof. -/
theorem signature_from_vertex_charts [T2Space S]
    (embed : IsEmbedding (TopologicalGraph.realize (Drawing.graphEnds M) pt P)) (stars : ∀ v, VertexDisk c pt P A orient v) :
    ∃ C : Collar (trace (coreEdges c pt P)) S,
      Nonempty (Marking C c pt P) ∧ C.core=trace (coreEdges c pt P) ∧
      normalParity C c (Drawing.ofPaths M S pt P)=
        (Fintype.card V/2 : ℕ)+∑ v, if Ribbon.reverseBit (c.frame v) then 1 else 0 := by
  apply signature_from_strips c pt P embed A orient
  intro e he s
  obtain ⟨⟨v,d⟩,eq⟩ := M.incidence.surjective (e,s)
  have edge_eq : M.edge (v,d)=e := congrArg Prod.fst eq
  have path_eq : (P (M.edge (v,d))).toContinuousMap=(P e).toContinuousMap :=
    congrArg (fun k => (P k).toContinuousMap) edge_eq
  have side_eq : (M.incidence (v,d)).2=s := congrArg Prod.snd eq
  have end_eq : Drawing.graphEnds M e s=v := congrArg Prod.fst (M.incidence.symm_apply_eq.mpr eq.symm)
  have col := (c.agrees v d).symm.trans ((congrArg c.color edge_eq).trans he)
  simpa only [path_eq,side_eq,end_eq] using (stars v).read_port d col

end
end Toroidal.SurfaceVertexCharts
