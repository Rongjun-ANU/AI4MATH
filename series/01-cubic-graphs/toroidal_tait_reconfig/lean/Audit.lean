import Toroidal
import Lean.Util.CollectAxioms

open Lean Elab Command

namespace Toroidal.Disk

/-- Two vertices of the radius-eight disk have squared distance greater than the lattice index. -/
private theorem radius_eight_distance :
    let u : Cell := (-8,-1)
    let v : Cell := (7,-1)
    let z := v-u
    (∃ s, Valid 8 8 (unchart false s u)) ∧ (∃ s, Valid 8 8 (unchart false s v)) ∧
    z.1^2-z.1*z.2+z.2^2 = 225 ∧ (3 : ℤ)*8^2 < 225 ∧ normSq 9 8 < 225 := by
  dsimp only
  exact ⟨⟨.rot, by unfold Valid; decide⟩, ⟨.rot2, by unfold Valid; decide⟩,
    by decide, by decide, by decide⟩

end Toroidal.Disk

/- Audit the transitive dependencies of every public theorem in the project.
The standard classical mathlib foundation is the entire allowlist. -/
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut used : Array Name := #[]
  for (name, info) in (← getEnv).constants.toList do
    if (`Toroidal).isPrefixOf name && !name.isInternal then
      if let .thmInfo _ := info then
        count := count + 1
        for a in ← collectAxioms name do
          unless allowed.contains a do
            throwError "{name} uses an unapproved axiom {a}"
          unless used.contains a do used := used.push a
  if count == 0 then throwError "No project theorems were found"
  logInfo m!"Audited {count} public theorem declarations. Axioms used: {used}."

#print axioms Toroidal.singleton_class
#print axioms Toroidal.Coloring.frozen
#print axioms Toroidal.Coloring.winding
#print axioms Toroidal.Disk.disk_escape
#print axioms Toroidal.Disk.internal_edges
#print axioms Toroidal.Disk.quotient_shortcut
#print axioms Toroidal.TwoBranch.classification
#print axioms Toroidal.escape_period
#print axioms Toroidal.universal_lower
#print axioms Toroidal.canonical_escape_bounds
#print axioms Toroidal.sharp_diagonal
#print axioms Toroidal.irrational_beta
#print axioms Toroidal.no_uniform_upper
#print axioms Toroidal.Census.table_exact
#print axioms Toroidal.Support.connected
#print axioms Toroidal.Rays.ray_matching
#print axioms Toroidal.Rays.closed_face_length
#print axioms Toroidal.Ribbon.relative_signature
#print axioms Toroidal.Cellular.Rotation.Tait.formula
#print axioms Toroidal.Cellular.Rotation.Tait.kempe_invariant
#print axioms Toroidal.Cellular.Rotation.Tait.kempe_by_curves
#print axioms Toroidal.Cellular.Carrier.ambient_cup_formula
#print axioms Toroidal.Cellular.Carrier.ambient_signature
#print axioms Toroidal.MatchingDisks.transverse
#print axioms Toroidal.SingularCurves.Drawing.three_singular_classes
#print axioms Toroidal.SingularCurves.Drawing.singular_switch
#print axioms Toroidal.SingularCup.FlagDrawing.singular_signature
#print axioms Toroidal.IntersectionTrace.matching_evaluation
#print axioms Toroidal.CollarIntersection.Collar.signature
#print axioms Toroidal.PhysicalEdgeEmbedding.edge_embeds
#print axioms Toroidal.EmbeddingDiagnostic.collapsed_theta
#print axioms Toroidal.OriginalDisks.physical_disks
#print axioms Toroidal.original_hexagonal_faces
#print axioms Toroidal.FaceClosures.six_sided_disks
#print axioms Toroidal.BoundaryPaths.frontier_edges
#print axioms Toroidal.BoundaryPaths.six_paths
#print axioms Toroidal.RayTraceCover.six_rays_bound_face
#print axioms Toroidal.PhysicalPeriodCover.original_period_cover
#print axioms Toroidal.MarkedGluing.marked_cover
#print axioms Toroidal.MarkedGluing.theta_boundary_identification
#print axioms Toroidal.DiskExtension.extends_boundary
#print axioms Toroidal.HexagonalFaces.hexagons
#print axioms Toroidal.HexagonalFaces.complement_exact
#print axioms Toroidal.BranchConnectivity.connected
#print axioms Toroidal.RayDisplacement.actual_ray
#print axioms Toroidal.ThetaTransfer.actual_transfer
#print axioms Toroidal.HexagonCover.actual_lattice_cover
#print axioms Toroidal.HexagonCover.ramified_graph_example
#print axioms Toroidal.FlatHexagons.faceMap_projects
#print axioms Toroidal.HexagonWalls.model_disks
#print axioms Toroidal.HexagonWalls.physical_disks_of_realizes
#print axioms Toroidal.CoverTransfer.covering_period_identity
#print axioms Toroidal.EmbeddedHoneycomb.compact_support
#print axioms Toroidal.SingularCurves.Drawing.reroute_in_disks
#print axioms Toroidal.MatchingWinding.resolved_signature
#print axioms Toroidal.MarkedSkeleton.graph_cover
#print axioms Toroidal.ClosedPhysicalFaces.physical_closed_disks
#print axioms Toroidal.FaceOccurrences.incidence_iff
#print axioms Toroidal.DevelopedFaceInterior.physical_face_strata
#print axioms Toroidal.ThetaWinding.embedded_theta_signature
#print axioms Toroidal.MatchingNeighborhoods.disjoint_open_sets
#print axioms Toroidal.LiftedFaceWalk.corner_injective
#print axioms Toroidal.LiftedFaceWalk.prescribed_ray
#print axioms Toroidal.LiftedFaceWalk.physical_face_development
#print axioms Toroidal.DevelopedBoundary.embedded_boundary
#print axioms Toroidal.SquareBoundary.marked_face_boundaries
#print axioms Toroidal.HexCap.extend
#print axioms Toroidal.MarkedSurface.covering
#print axioms Toroidal.MarkedSurface.realizes_cover
#print axioms Toroidal.original_theta_cover
#print axioms Toroidal.IntegralRayTransfer.physical_transfer
#print axioms Toroidal.CollarIntersection.Collar.disjoint_cycle
#print axioms Toroidal.CollarIntersection.Collar.switch_component
#print axioms Toroidal.RelativeIntersection.normalized_cocycle
#print axioms Toroidal.TorusSingularBasis.theta_basis
#print axioms Toroidal.CoveringHomology.determinant
#print axioms Toroidal.MarkedPeriodIdentity.physical_period_identity
#print axioms Toroidal.CollarDuality.dual_curve_class
#print axioms Toroidal.ThomUniqueness.relative_primitive
#print axioms Toroidal.ThomUniqueness.unique_normal_functional
#print axioms Toroidal.FactorIntersection.unique_end_side
#print axioms Toroidal.FactorIntersection.marked_kempe
#print axioms Toroidal.FactorIntersection.marked_relative_signature
#print axioms Toroidal.StripNeighborhood.Strips.assemble
#print axioms Toroidal.StripNeighborhood.signature_from_strips
#print axioms Toroidal.SurfaceVertexCharts.turn_reads_side
#print axioms Toroidal.SurfaceVertexCharts.signature_from_vertex_charts
#print axioms Toroidal.EmbeddedStarDisks.three_exits
#print axioms Toroidal.EmbeddedStarDisks.radial_germs
#print axioms Toroidal.EmbeddedStarDisks.last_exit
#print axioms Toroidal.CupIntersection.pairing_eq
#print axioms Toroidal.GraphBand.dual_factor
#print axioms Toroidal.TransverseCount.count_class
#print axioms Toroidal.SurfaceSignature.crossing_pairing
#print axioms Toroidal.SurfaceSignature.of_bands
#print axioms Toroidal.ThetaWinding.one_reversed_order
#print axioms Toroidal.HoneycombParity.signed_signature
#print axioms Toroidal.HoneycombWinding.physical_rotation
#print axioms Toroidal.HoneycombWinding.physical_column
#print axioms Toroidal.HoneycombWinding.physical_signature
#print axioms Toroidal.HoneycombWinding.physical_kempe
#print axioms Toroidal.HoneycombWinding.physical_relative_signature
#print axioms Toroidal.HoneycombWinding.canonical_intersection
#print axioms Toroidal.original_honeycomb_signature
