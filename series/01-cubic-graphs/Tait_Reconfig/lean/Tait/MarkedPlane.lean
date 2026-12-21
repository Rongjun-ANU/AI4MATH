import Tait.MarkedPlaneGeometry
import FourColorTheorem.Math.MainTheorem

namespace Tait.FourCut.Plane
open Hypermap

/-- Proposition 6.1. Every marked edge of a finite simple three-edge-connected
plane cubic graph gives a four-pole with a proper coloring whose two terminal
pairs are equal. The planarity and cut hypotheses refer to the original map. -/
theorem equal_pairs_of_plane (H : Hypermap) [DecidableEq H.Dart] (ds : List H.Dart)
    (complete : Math.IsCompleteDarts H ds) (planar : Math.IsPlanar H ds)
    (cu : Cubic H) (simple : Simple H) (three : ThreeEdgeConnected H) (a : H.Dart) :
    ∃ c : OpenDart H a → Nat, OpenTait H a c ∧ EqualPairs H a c := by
  let K := H.deleteEdgeSubtype a
  let ds' : List K.Dart := subDarts ds [a, H.edge.f a]
  have nd := complete.1
  have all := complete.2.1
  have nd' : ds'.Nodup := subDarts_nodup _ _ nd
  have all' (x : K.Dart) : x ∈ ds' := (mem_subDarts ds _ x).mpr (all x.val)
  have free : H.edge.f a ≠ a := fun h => simple.1 a (by rw [h]; exact sameOrbit_refl _ _)
  have ne' : ds' ≠ [] := by
    have live : H.node.f a ∉ [a, H.edge.f a] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨(cu a).2, fun h => simple.1 a (sameOrbit_step _ h)⟩
    have h := all' ⟨_,live⟩
    intro emp
    rw [emp] at h
    cases h
  have planar' : K.isPlanar ds'.length ds' = true :=
    deleteEdgeSubtype_isPlanar H ds nd all (Nat.le_refl _) planar a free ds' nd' all' (Nat.le_refl _)
  have bridgeless := bridgeless_of_deletions K ds' nd' all' planar'
    (connected_after_two H ds all cu simple three a)
  obtain ⟨f⟩ := Math.four_color_theorem K ds' ⟨nd', all', ne'⟩ planar' bridgeless
  exact cut_from_deleted_faces H ds all cu simple a f

end Tait.FourCut.Plane
