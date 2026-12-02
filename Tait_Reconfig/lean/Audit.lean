import Tait

/-! Print the trust dependencies of the statements corresponding to the numbered results. -/
#check @Tait.Sphere.vigneron_theta
#check @Tait.Sphere.dual_parity_lower_bound
#check @Tait.Sphere.four_le_betaConn
#check @Tait.FourCut.Plane.equal_pairs_of_plane

section
open Tait Tait.Sphere

example (m : PlaneMap V F E) (c : Coloring m) :
    (m.vertices.length % 4 = 0 → residue m c = 0 ∨ residue m c = 2) ∧
    (m.vertices.length % 4 = 2 → residue m c = 1 ∨ residue m c = 3) := by
  have parity := (vigneron_theta m c.val c.property).1.2
  unfold residue
  omega

example (m : PlaneMap V F E) (both : ∃ x y : Coloring m, residue m x ≠ residue m y) :
    LeastAt (fun k => k % 2 = 0 ∧ ConnectedAt (mapCost m) k) (betaConn m) ∧
    4 ≤ betaConn m :=
  ⟨betaConn_even_spec m, four_le_betaConn m both⟩

end
#print axioms Tait.Strands.System.unique_other_end
#print axioms Tait.Skeleton.kempe_cycle
#print axioms Tait.Skeleton.bridgeless
#print axioms Tait.Skeleton.two_vertices_theta
#print axioms Tait.Skeleton.theta_iff_two
#print axioms Tait.Skeleton.Kempe.kempe_iff_zero
#print axioms Tait.Skeleton.Kempe.global_relabel
#print axioms Tait.Truncation.single_insertion
#print axioms Tait.Truncation.thresholds
#print axioms Tait.Cyclic.Embedding.linear_family
#print axioms Tait.Sphere.PlaneMap.sphere_exact
#print axioms Tait.Sphere.vigneron_theta
#print axioms Tait.Sphere.dual_parity_lower_bound
#print axioms Tait.Sphere.betaConn_spec
#print axioms Tait.Sphere.betaConn_even_spec
#print axioms Tait.Sphere.four_le_betaConn
#print axioms Tait.Finite.c20_color_count
#print axioms Tait.Finite.c28_color_count
#print axioms Tait.Finite.Coverage.c20_exact
#print axioms Tait.Finite.Coverage.c28_exact
#print axioms Tait.Finite.inscribed_tetrahedra
#print axioms Tait.Finite.c20_rotations_A5
#print axioms Tait.Finite.tetrahedral_rigidity
#print axioms Tait.Finite.c28_tetrahedral_group
#print axioms Tait.Finite.nanotube_base_cases
#print axioms Tait.Finite.Coverage.fivefold_base_exact
#print axioms Tait.Finite.Coverage.sixfold_base_exact
#print axioms Tait.Nanotube.fivefold_parity
#print axioms Tait.Nanotube.sixfold_parity
#print axioms Tait.Nanotube.fivefold_eighteen_edge_bridge
#print axioms Tait.Nanotube.GraphRows.edge_coloring_bijection
#print axioms Tait.Nanotube.GraphRows.circuit_iff_vertices
#print axioms Tait.Nanotube.GraphRows.rotation_at
#print axioms Tait.Nanotube.GraphRows.decoded_counts
#print axioms Tait.Nanotube.GraphRows.fivefold_edges
#print axioms Tait.Nanotube.GraphRows.sixfold_even_edges
#print axioms Tait.Nanotube.GraphRows.sixfold_odd_edges
#print axioms Tait.Nanotube.Thresholds.fivefold
#print axioms Tait.Nanotube.Thresholds.sixfold_even
#print axioms Tait.Nanotube.Thresholds.sixfold_odd
#print axioms Tait.FourCut.smoothing_bridgeless
#print axioms Tait.FourCut.equal_pair_coloring
#print axioms Tait.FourCut.equal_pairs_via_four_color
#print axioms Tait.FourCut.MarkedFactor.closed_bridgeless
#print axioms Tait.FourCut.MarkedFactor.equal_pairs
#print axioms Math.four_color_theorem
#print axioms Tait.FourCut.Plane.equal_pairs_of_plane
#print axioms Tait.Finite.self_gluing_table
#print axioms Tait.Finite.incompatible_gluings
