import Toroidal.FactorIntersection

/-! Assemble a bicollar from finite rectangular neighborhoods of the actual
edges. Points on several central edges are identified in the ambient space.
The rectangles glue with that same identification at every normal height. -/
namespace Toroidal.StripNeighborhood
open CategoryTheory Cellular Cellular.Rotation SingularCurves CollarIntersection FactorIntersection Set Topology
noncomputable section
private abbrev I := unitInterval
variable {S : TopCat.{0}} {J : Type} (p : J → C(I,S))

def trace : Set S := ⋃ j, range (p j)
def point (j : J) (s : I) : trace p := ⟨p j s,mem_iUnion.mpr ⟨j,mem_range_self s⟩⟩

/-- The two coordinate tests express exactly how individual closed strips
meet. Their open-width union is an open neighborhood of the central edges. -/
structure Strips where
  tile : J → C(I×I,S)
  middle : ∀ j s, tile j (s,CollarDuality.center)=p j s
  seams : ∀ j k s r t u, tile j (s,t)=tile k (r,u) ↔ p j s=p k r ∧ t=u
  openWidth : IsOpen (⋃ j, tile j '' (univ ×ˢ Ioo 0 1))

namespace Strips
variable {p} (A : Strips p) [Finite J] [T2Space S]

/-- The central parameter space is the actual union of traces in the
surface. Compactness and the Hausdorff property make the descended chart
a closed embedding. -/
theorem assemble : ∃ C : Collar (trace p) S,
    (∀ j s t, C.chart (point p j s,t)=A.tile j (s,t)) ∧ C.core=trace p := by
  classical
  let D := Σ _ : J, I×I
  let pack (d : D) := (point p d.1 d.2.1,d.2.2)
  let place (d : D) := A.tile d.1 d.2
  have pack_cont : Continuous pack := continuous_sigma_iff.mpr fun j =>
    (((p j).continuous.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  have place_cont : Continuous place := continuous_sigma_iff.mpr fun j => (A.tile j).continuous
  have onto : Function.Surjective pack := by
    rintro ⟨⟨x,hx⟩,t⟩; obtain ⟨j,s,rfl⟩ := mem_iUnion.mp hx; exact ⟨⟨j,s,t⟩,rfl⟩
  have same (u v : D) : place u=place v ↔ pack u=pack v := by
    rw [Prod.ext_iff,Subtype.ext_iff]; exact A.seams _ _ _ _ _ _
  let chart (x : trace p × I) := place (onto x).choose
  have placed (d : D) : chart (pack d)=place d := (same _ _).2 (onto _).choose_spec
  have quotient := pack_cont.isClosedMap.isQuotientMap pack_cont onto
  have continuous_chart : Continuous chart := quotient.continuous_iff.mpr
    ((show chart ∘ pack=place from funext placed) ▸ place_cont)
  have injective_chart : Function.Injective chart := by
    intro x y h; obtain ⟨u,rfl⟩ := onto x; obtain ⟨v,rfl⟩ := onto y
    exact (same _ _).1 ((placed u).symm.trans (h.trans (placed v)))
  let : CompactSpace (trace p × I) := onto.compactSpace pack_cont
  let C : Collar (trace p) S := {
    chart := chart
    embedded := continuous_chart.isClosedEmbedding injective_chart
    inside := by
      rintro ⟨x,hx⟩ t h₀ h₁
      obtain ⟨j,s,rfl⟩ := mem_iUnion.mp hx
      have contained : (⋃ k, A.tile k '' (univ ×ˢ Ioo 0 1)) ⊆ range chart := by
        intro y hy; obtain ⟨k,⟨r,u⟩,_,rfl⟩ := mem_iUnion.mp hy
        exact ⟨pack ⟨k,r,u⟩,placed ⟨k,r,u⟩⟩
      apply (interior_maximal contained A.openWidth)
      change chart (pack ⟨j,s,t⟩)∈_
      rw [placed]; exact mem_iUnion.mpr ⟨j,(s,t),⟨trivial,h₀,h₁⟩,rfl⟩ }
  refine ⟨C,fun j s t => placed ⟨j,s,t⟩,?_⟩
  ext x; constructor
  · rintro ⟨⟨y,hy⟩,rfl⟩
    obtain ⟨j,s,rfl⟩ := mem_iUnion.mp hy
    change chart (pack ⟨j,s,CollarDuality.center⟩)∈trace p
    rw [placed]
    change A.tile j (s,CollarDuality.center)∈trace p
    rw [A.middle]; exact (point p j s).property
  · intro hx
    obtain ⟨j,s,rfl⟩ := mem_iUnion.mp hx
    exact ⟨point p j s,(placed ⟨j,s,CollarDuality.center⟩).trans (A.middle j s)⟩

/-- The departure of a third-colored edge is described entirely by local
rectangles and the normal height in one of those rectangles. -/
def endSide (q : C(I,S)) (finish upper : Bool) : Prop :=
  ∃ z∈Ioo (0:I) 1,
    (∃ j r t, (if upper then CollarDuality.center<t else t<CollarDuality.center) ∧ A.tile j (r,t)=q z) ∧
    ∀ u, (if finish then z≤u else u≤z) → ∃ j r t, A.tile j (r,t)=q u

omit [Finite J] [T2Space S] in
theorem read_end (C : Collar (trace p) S)
    (placed : ∀ j s t, C.chart (point p j s,t)=A.tile j (s,t)) (q : C(I,S)) (finish upper : Bool)
    (depart : A.endSide q finish upper) : EndSide C q finish upper := by
  obtain ⟨z,hz,⟨j,r,t,ht,hq⟩,inside⟩ := depart
  refine ⟨z,hz,⟨point p j r,t,ht,(placed j r t).trans hq⟩,?_⟩
  intro u hu; obtain ⟨k,r,t,hq⟩ := inside u hu
  exact ⟨(point p k r,t),(placed k r t).trans hq⟩

end Strips

variable {V E : Type} [Fintype V] [Fintype E] {M : Rotation V E}
local notation "ends" => Drawing.graphEnds M

def coreEdges (c : Tait M) (pt : V → S) (P : ∀ e, Path (pt (ends e false)) (pt (ends e true))) :
    {e : E // c.color e≠.flat} → C(I,S) := fun e => (P e.val).toContinuousMap

/-- From oriented local strips construct the global collar, the marking of
the original cubic graph, and its actual singular homology evaluation. -/
theorem signature_from_strips [T2Space S] (c : Tait M) (pt : V → S)
    (P : ∀ e, Path (pt (ends e false)) (pt (ends e true)))
    (embed : IsEmbedding (TopologicalGraph.realize ends pt P)) (A : Strips (coreEdges c pt P))
    (orient : E → Bool)
    (order : ∀ e, c.color e=.flat → ∀ s, A.endSide (P e).toContinuousMap s
      (positiveExit (c.frame (ends e s)) (outgoing c orient (ends e s)))) :
    ∃ C : Collar (trace (coreEdges c pt P)) S,
      Nonempty (Marking C c pt P) ∧ C.core=trace (coreEdges c pt P) ∧
      normalParity C c (Drawing.ofPaths M S pt P) =
        (Fintype.card V/2 : ℕ)+∑ v, if Ribbon.reverseBit (c.frame v) then 1 else 0 := by
  classical
  obtain ⟨C,placed,core⟩ := A.assemble
  let mark : Marking C c pt P := {
    core := by
      intro x; rw [core]; constructor
      · intro h; obtain ⟨e,he⟩ := mem_iUnion.mp h; exact ⟨e.val,e.property,he⟩
      · rintro ⟨e,he,hx⟩; exact mem_iUnion.mpr ⟨⟨e,he⟩,hx⟩
    orient := orient
    order := fun e h s => A.read_end C placed _ _ _ (order e h s) }
  exact ⟨C,⟨mark⟩,core,(marked_parity C c pt P embed mark).trans c.formula⟩

end
end Toroidal.StripNeighborhood
