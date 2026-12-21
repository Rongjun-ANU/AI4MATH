import HomologicalSnark.PolygonEmbedding
import HomologicalSnark.FlowerRotationSingular
import HomologicalSnark.RotationSingular

/-! Topological properties of the Flower and Blanuša rotation witnesses.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory Set Topology
open scoped unitInterval
noncomputable section
namespace HomologicalSnark
open Singular Singular.EmbeddingFaces Singular.OrientedPolygons

namespace Singular.OrientedPolygons.Fan
variable {V E F : Type} (ends : E → Fin 2 → V) (S : SideLists E F)

/-- Connectivity stated in terms of the actual incidence labels. -/
def ConnectedEdges : Prop :=
  ∀ {A : Type} (c : V → A), (∀ e, c (ends e 0) = c (ends e 1)) → ∀ a b, c a = c b

theorem connected [Nonempty V] (conn : ConnectedEdges ends) :
    ConnectedSpace (surface ends S) := by
  let c := @ConnectedComponents.mk (surface ends S) _
  have same {T : Type} [TopologicalSpace T] [ConnectedSpace T]
      (p : T → surface ends S) (h : Continuous p) (s t : T) : c (p s) = c (p t) :=
    ConnectedComponents.coe_eq_coe'.2 ((isConnected_range h).isPreconnected.subset_connectedComponent
      (mem_range_self t) (mem_range_self s))
  let g := embedGraph ends S
  have arc (e : E) (s t : I) : c (g (seg ends e s)) = c (g (seg ends e t)) :=
    same (fun u => g (seg ends e u)) (g.hom.continuous.comp (seg ends e).continuous) s t
  have vertices := conn (fun v => c (g (vtx ends v))) (fun e =>
    (show c (g (vtx ends (ends e 0))) = c (g (vtx ends (ends e 1))) by
      rw [← (seg_ends ends e).2,← (seg_ends ends e).1]
      exact arc e 1 0))
  obtain ⟨a⟩ := ‹Nonempty V›
  have graph (x : graphSpace ends) : c (g x) = c (g (vtx ends a)) := by
    rcases graph_cases ends x with ⟨v,rfl⟩|⟨e,t,rfl⟩
    · exact vertices v a
    · rw [arc e t 0,(seg_ends ends e).1]
      exact vertices _ _
  apply connectedSpace_iff_connectedComponent.mpr
  refine ⟨g (vtx ends a),eq_univ_of_forall fun x => ConnectedComponents.coe_eq_coe'.mp ?_⟩
  rcases cases_surface ends S x with ⟨y,rfl⟩ | ⟨s,r,t,rfl⟩
  · exact graph y
  · have h : c (sheet ends S s r t) = c (sheet ends S s 1 t) :=
      same _ (continuous_sheet ends S s) (r,t) (1,t)
    rw [sheet_rim] at h
    exact h.trans (graph _)

theorem permutation_pos [Fintype E] [DecidableEq E] (p : Equiv.Perm (E × Fin 2))
    (q : E × Fin 2 → F) (onto : Function.Surjective q)
    (orbits : ∀ a b, p.SameCycle a b ↔ q a = q b) (f : F) :
    0 < (ofPermutation p q onto orbits).length f := by
  obtain ⟨s,rfl⟩ := onto f
  rw [← label_ofPermutation p q onto orbits s]
  exact ((ofPermutation p q onto orbits).side.symm s).2.pos

/-- The finite quotient is a compact connected Hausdorff space containing
the graph as a closed subspace. The face labels index actual disk regions. -/
structure Realization : Prop where
  compactSpace : CompactSpace (surface ends S)
  connectedSpace : ConnectedSpace (surface ends S)
  t2Space : T2Space (surface ends S)
  embedding : IsClosedEmbedding (embedGraph ends S)
  faces : Nonempty (F ≃ Face (range (embedGraph ends S)))
  disks : ∀ t : Face (range (embedGraph ends S)), Nonempty (region (range (embedGraph ends S)) t ≃ₜ Plane)

theorem realization [Finite V] [Finite E] [Nonempty V] (conn : ConnectedEdges ends)
    (corners : Corners ends S) (pos : ∀ f, 0 < S.length f) : Realization ends S :=
  ⟨compact ends S,connected ends S conn,hausdorff ends S corners pos,
   closed_embedding ends S corners pos,(face_disks ends S pos).1,(face_disks ends S pos).2⟩

end Singular.OrientedPolygons.Fan

open Singular.OrientedPolygons.Fan

namespace FlowerRotation
open FlowerSingular

theorem polygon_pos (n : ℕ) (f : Bool) : 0 < (polygons n).length f := permutation_pos ..

theorem polygon_corners (n : ℕ) : Corners (ends (n+1)) (polygons n) := by
  unfold Corners
  rw [polygon_successor]
  exact rotation_corners

theorem flower_connected (n : ℕ) : ConnectedEdges (ends (n+1)) := by
  intro A u along
  have spoke (i : Fin (n+1)) (j : Fin 3) : u (i,some j) = u (i,none) := by
    simpa [ends] using along (i,true,j)
  have step (i : Fin n) : u (i.castSucc,none) = u (i.succ,none) := by
    have e : u (i.castSucc,some (2 : Fin 3)) = u (i.succ,some 2) := by
      obtain ⟨j,hj⟩ := i
      simpa [ends,Fin.succ,show j+1 < n+1 by omega] using along ((⟨j,hj⟩ : Fin n).castSucc,false,2)
    exact (spoke _ 2).symm.trans (e.trans (spoke _ 2))
  have centers (i : Fin (n+1)) : u (i,none) = u (0,none) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (step i).symm.trans ih
  have all (v : Vertex (n+1)) : u v = u (0,none) := by
    obtain ⟨i,(_|j)⟩ := v
    · exact centers i
    · exact (spoke i j).trans (centers i)
  exact fun a b => (all a).trans (all b).symm

theorem two_face_embedding (n : ℕ) : Realization (ends (n+1)) (polygons n) :=
  Fan.realization _ _ (flower_connected n) (polygon_corners n) (polygon_pos n)

end FlowerRotation

namespace Singular.Rotation
open Rotations

theorem scheme_pos (w : Rotations.Rotation) {es} (len : es.length = 27) (h : w.Traces es)
    (f : Fin w.faces.length) : 0 < (scheme w len h).length f := by
  have step := h.2.2.2 _ (List.getElem_mem f.isLt)
  change 0 < w.faces[f.val].length
  cases eq : w.faces[f.val] with
  | nil => rw [eq] at step; contradiction
  | cons a xs => exact Nat.zero_lt_succ _

/-- The two graphs have the same vertex distances from vertex zero.
Certify connectedness by checking a descending edge at each other vertex. -/
private def height : Fin 18 → ℕ := ![0,4,3,2,1,1,3,2,2,2,3,2,1,4,3,3,3,2]

private theorem descend_height (ends : Fin 27 → Fin 2 → Fin 18)
    (step : ∀ v, v ≠ 0 → ∃ e i, ends e i = v ∧ height (ends e (1 - i)) < height v) :
    ConnectedEdges ends := by
  intro A c along
  have all (v : Fin 18) : c v = c 0 := by
    induction v using (measure height).wf.induction with
    | h v ih =>
      by_cases eq : v = 0
      · rw [eq]
      obtain ⟨e,i,hi,lt⟩ := step v eq
      have same : c (ends e i) = c (ends e (1 - i)) := by
        fin_cases i
        · exact along e
        · exact (along e).symm
      exact (congrArg c hi.symm).trans (same.trans (ih _ lt))
  exact fun a b => (all a).trans (all b).symm

private def firstEnds : Fin 27 → Fin 2 → Fin 18 := firstIncidence.ends
private def secondEnds : Fin 27 → Fin 2 → Fin 18 := secondIncidence.ends

set_option maxRecDepth 12000 in
theorem first_connected : ConnectedEdges firstIncidence.ends :=
  descend_height firstEnds (by decide +kernel)

set_option maxRecDepth 12000 in
theorem second_connected : ConnectedEdges secondIncidence.ends :=
  descend_height secondEnds (by decide +kernel)

theorem first_embedding (w : Rotations.Rotation) (h : w.Traces (blanusaEdges 7 9)) :
    Realization firstIncidence.ends (scheme w rfl h) :=
  Fan.realization firstEnds _ first_connected (first_corners w h) (scheme_pos w rfl h)

theorem second_embedding (w : Rotations.Rotation) (h : w.Traces (blanusaEdges 2 3)) :
    Realization secondIncidence.ends (scheme w rfl h) :=
  Fan.realization secondEnds _ second_connected (second_corners w h) (scheme_pos w rfl h)

theorem first_five_disks : Realization firstIncidence.ends (scheme first rfl first_rotation.1) :=
  first_embedding first first_rotation.1

theorem second_three_disks : Realization secondIncidence.ends (scheme second rfl second_rotation.1) :=
  second_embedding second second_rotation.1

end Singular.Rotation
end HomologicalSnark
