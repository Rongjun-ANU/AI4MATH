-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import JFlat
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

-- Keep the compiled literals small as the audit grows.
@[noinline] private def independentGroup1 : Array Name := #[
    `JFlat.rank_sound,
    `JFlat.homDim_eq,
    `JFlat.chain_sound,
    `JFlat.obstruction,
    `JFlat.c30_of_check,
    `JFlat.c30_unit_of_check,
    `JFlat.w4_of_check,
    `JFlat.arbitrary_testers,
    `JFlat.ordinary_quotient,
    `JFlat.lattice_monotonicity,
    `JFlat.pure_exponents,
    `JFlat.index_one,
    `JFlat.lift_injective,
    `JFlat.unique_extension,
    `JFlat.radical_alternatives,
    `JFlat.extension_line,
    `JFlat.ordinary_alternatives,
    `JFlat.completeIntersection,
    `JFlat.flip_parity,
    `JFlat.seam_balance,
    `JFlat.k33_rank,
    `JFlat.Matching.fixed_matching,
    `JFlat.Matching.exactly_two,
    `JFlat.Matching.crossing_charge,
    `JFlat.Boundary.class_eq,
    `JFlat.Boundary.pullback_bound,
    `JFlat.Boundary.saturation,
    `JFlat.Boundary.gram_pullback,
    `JFlat.Saddle.respects,
    `JFlat.Saddle.recover,
    `JFlat.transport_corner,
    `JFlat.Diagram.descend_chain,
    `JFlat.Disk.sound,
    `JFlat.Disk.consume,
    `JFlat.Disk.support_of_descend,
    `JFlat.Disk.assembly_collars,
    `JFlat.Disk.extension_iff,
    `JFlat.Disk.extension_unique,
    `JFlat.Disk.audit_sound,
    `JFlat.Disk.constant_term,
    `JFlat.Disk.construct,
    `JFlat.Disk.block_read,
    `JFlat.Disk.identify,
    `JFlat.Disk.no_zero_cycles,
    `JFlat.Disk.Spherical.forest_eq,
    `JFlat.Disk.Spherical.Graph.sound,
    `JFlat.Disk.Spherical.Graph.connected,
    `JFlat.Disk.Spherical.Graph.constant,
    `JFlat.Disk.Spherical.match_of_check,
    `JFlat.Disk.Spherical.Matched.left,
    `JFlat.Disk.Spherical.Matched.right,
    `JFlat.Disk.Spherical.Matched.top,
    `JFlat.Disk.Spherical.determined,
    `JFlat.Disk.Spherical.unique,
    `JFlat.Disk.Spherical.exists_color,
    `JFlat.Disk.Spherical.value,
    `JFlat.Disk.Spherical.valid_sheets,
    `JFlat.Disk.Spherical.from_data,
    `JFlat.Disk.Spherical.chart_of_check,
    `JFlat.Disk.Spherical.Chart.relocate,
    `JFlat.Disk.Spherical.atlas_of_words,
    `JFlat.Disk.Spherical.Atlas.active_edges,
    `JFlat.Disk.Spherical.Atlas.accepts_iff,
    `JFlat.Disk.Spherical.Atlas.restrict,
    `JFlat.Disk.Spherical.Atlas.pulls_back,
    `JFlat.Disk.Spherical.RealSheets.identify,
    `JFlat.Disk.Spherical.RealSheets.separated,
    `JFlat.Disk.Spherical.RealSheets.to_center,
    `JFlat.Disk.Spherical.RealSheets.cross,
    `JFlat.Disk.Spherical.RealSheets.bijective,
    `JFlat.Disk.Spherical.RealSheets.correspondence,
    `JFlat.Disk.Spherical.Atlas.colors_iff,
    `JFlat.Disk.Spherical.Atlas.colorEquiv,
    `JFlat.Disk.Spherical.Atlas.exactly_one,
    `JFlat.Disk.Spherical.Atlas.counts,
    `JFlat.Disk.Spherical.Atlas.index,
    `JFlat.Disk.Spherical.Atlas.term,
    `JFlat.Disk.Spherical.Atlas.incidence,
    `JFlat.Disk.Spherical.Atlas.evaluation,
    `JFlat.Disk.Spherical.Rays.continuous_collapse,
    `JFlat.Disk.Spherical.Rays.projected,
    `JFlat.Disk.Spherical.Rays.dual,
    `JFlat.Disk.Spherical.Rays.one_cone,
    `JFlat.Disk.Spherical.Rays.common,
    `JFlat.Disk.Spherical.Rays.faithful,
    `JFlat.Disk.Spherical.Radial.sound,
    `JFlat.Disk.Spherical.Radial.Sound.left,
    `JFlat.Disk.Spherical.Radial.Sound.right,
    `JFlat.Disk.Spherical.Radial.sublist_sorted,
    `JFlat.Disk.Spherical.Radial.face_eq,
    `JFlat.Disk.Spherical.Radial.side_of_incl,
    `JFlat.Disk.Spherical.Radial.compact,
    `JFlat.Disk.Spherical.Radial.closed_in_cone,
    `JFlat.Disk.Spherical.Radial.contact,
    `JFlat.Disk.Spherical.Radial.central,
    `JFlat.Disk.Spherical.Radial.internal,
    `JFlat.Disk.Spherical.Radial.to_center,
    `JFlat.Disk.Spherical.Radial.witness,
    `JFlat.Disk.Spherical.Radial.corner_of,
    `JFlat.Disk.Spherical.Radial.compact_carrier,
    `JFlat.Disk.Spherical.Radial.Spatial.overlap,
    `JFlat.Disk.Spherical.Radial.Spatial.joined,
    `JFlat.Disk.Spherical.Radial.Spatial.separate,
    `JFlat.Disk.Spherical.Radial.Spatial.bijective,
    `JFlat.Disk.Spherical.Radial.Spatial.facets,
    `JFlat.Disk.Spherical.Radial.Spatial.on_page,
    `JFlat.Disk.Spherical.net_of_render,
    `JFlat.Disk.Spherical.Atlas.rendered,
    `JFlat.Disk.Spherical.Atlas.of_checks,
    `JFlat.Disk.Spherical.sorted_colors,
    `JFlat.Disk.Spherical.Atlas.Placed.facet_at,
    `JFlat.Disk.Spherical.Atlas.Placed.ink_at,
    `JFlat.Disk.Spherical.Atlas.Placed.extends_iff,
    `JFlat.Disk.Spherical.Atlas.Placed.coloring_iff,
    `JFlat.Disk.Spherical.Atlas.Placed.colorEquiv,
    `JFlat.Disk.Spherical.Atlas.Placed.exactly_one,
    `JFlat.Disk.Spherical.Atlas.Placed.counts,
    `JFlat.Disk.Spherical.Atlas.Placed.terms,
    `JFlat.Disk.Spherical.Radial.Affine.triangular,
    `JFlat.Disk.Spherical.Radial.Affine.inside,
    `JFlat.Disk.Spherical.Radial.Affine.horizontal,
    `JFlat.Disk.Spherical.Radial.Affine.vertical,
    `JFlat.Disk.Spherical.Radial.Affine.flat,
    `JFlat.Disk.Spherical.Radial.Spatial.restricted,
    `JFlat.Disk.Spherical.Radial.Spatial.image,
    `JFlat.Disk.Spherical.Radial.Spatial.polyhedral,
    `JFlat.Disk.Spherical.Radial.smallest,
    `JFlat.Disk.Spherical.Radial.classify,
    `JFlat.Disk.Spherical.Radial.Spatial.avoids,
    `JFlat.Disk.Spherical.Radial.Spatial.complement,
    `JFlat.Disk.Spherical.Radial.Spatial.embedded,
    `JFlat.Disk.piece_eq,
    `JFlat.PL.closed_sew,
    `JFlat.PL.Tetra.page_compact,
    `JFlat.PL.template_embedding,
    `JFlat.PL.Surface.join_point,
    `JFlat.PL.Surface.embedded,
    `JFlat.PL.Band.contact,
    `JFlat.PL.Band.entire_join,
    `JFlat.PL.Band.stack,
    `JFlat.PL.Chart.overlap,
    `JFlat.PL.Chart.collar,
    `JFlat.PL.Cap.contact,
    `JFlat.PL.Cap.filling,
    `JFlat.PL.Circle.homeo,
    `JFlat.PL.Cap.diskHomeo,
    `JFlat.PL.Cap.cap_boundary,
    `JFlat.PL.Plan.build,
    `JFlat.PL.Plan.embedding,
    `JFlat.PL.Atlas.realize,
    `JFlat.PL.Band.product_near_roof,
    `JFlat.PL.Plan.closed_double,
    `JFlat.PL.Polyhedral.axis_image,
    `JFlat.PL.prism,
    `JFlat.PL.fan,
    `JFlat.PL.Move.flat,
    `JFlat.PL.Band.stack_flat,
    `JFlat.PL.Plan.built_flat,
    `JFlat.PL.Plan.polyhedral_double,
    `JFlat.PL.PolygonAtlas.realize,
    `JFlat.PL.BallMap.model,
    `JFlat.PL.BallMap.extend,
    `JFlat.PL.BallMap.on_ray,
    `JFlat.PL.BallMap.on_sphere,
    `JFlat.PL.BallMap.on_sector,
    `JFlat.PL.BallMap.transport,
    `JFlat.PL.BallMap.bounded,
    `JFlat.PL.BallMap.extent,
    `JFlat.PL.BallMap.inside,
    `JFlat.PL.BallMap.exact_trace,
    `JFlat.PL.BallMap.in_ball,
    `JFlat.PL.BallMap.common,
    `JFlat.Disk.Roots.undo,
    `JFlat.Disk.Roots.closed_formula,
    `JFlat.Disk.Roots.join_term,
    `JFlat.Disk.Roots.gluing,
    `JFlat.Disk.Roots.cut_formula,
    `JFlat.Disk.Roots.middle_formula,
    `JFlat.Disk.Roots.CutData.single,
    `JFlat.Disk.Roots.CutData.close,
    `JFlat.Disk.Roots.CutData.evaluation,
    `JFlat.Disk.Roots.MiddleData.push,
    `JFlat.Disk.Roots.DiskData.disk,
    `JFlat.Disk.Roots.Incidence.read,
    `JFlat.Disk.Roots.DrawingData.disks,
    `JFlat.Disk.Roots.Attachment.glue,
    `JFlat.Disk.Roots.Drawings.field,
    `JFlat.Disk.Roots.disk_parity,
    `JFlat.Disk.Roots.saddle_parity,
    `JFlat.Disk.Roots.seam_even,
    `JFlat.Disk.Roots.disk_entries,
    `JFlat.Disk.Roots.direct_pair,
    `JFlat.Disk.Roots.all_direct,
    `JFlat.Disk.Roots.filter_sum,
    `JFlat.Disk.Roots.gram_sum,
    `JFlat.Disk.Roots.image_sum,
    `JFlat.Disk.Roots.blocks,
    `JFlat.Disk.Roots.printed_sum,
    `JFlat.Disk.Scalar4.codes,
    `JFlat.Disk.Exhaust.local_iff,
    `JFlat.Disk.Exhaust.walk_complete,
    `JFlat.Disk.Exhaust.verify_sound,
    `JFlat.Disk.Exhaust.key_iff,
    `JFlat.Disk.Exhaust.number_bijective,
    `JFlat.PL.disk_inj,
    `JFlat.PL.disk_boundary,
    `JFlat.PL.theta_boundary,
    `JFlat.PL.theta_contact,
    `JFlat.PL.square_boundary,
    `JFlat.PL.square_contact,
    `JFlat.PL.Tetra.in_tetrahedron,
    `JFlat.PL.Tetra.boundary,
    `JFlat.PL.Tetra.unique,
    `JFlat.PL.Tetra.intersection,
    `JFlat.PL.Tetra.apex,
    `JFlat.PL.Tetra.projection,
    `JFlat.PL.sew,
    `JFlat.PL.placement,
    `JFlat.PL.placement_height,
    `JFlat.PL.consecutive,
    `JFlat.PL.Stack.exact_gluing,
    `JFlat.PL.Stack.stack_injective,
    `JFlat.PL.Triod.injective,
    `JFlat.PL.Triod.image,
    `JFlat.PL.Triod.boundary_strip,
    `JFlat.PL.Triod.colored_strip,
    `JFlat.PL.Tetra.diamond_injective,
    `JFlat.PL.Tetra.diamond_range,
    `JFlat.PL.Tetra.boundary_diamond,
    `JFlat.PL.Tetra.four_pages,
    `JFlat.PL.Tetra.retained_pages,
    `JFlat.PL.Tetra.colored_diamond,
    `JFlat.Disk.Roots.power,
    `JFlat.Disk.Roots.inverse_squares,
    `JFlat.Disk.Roots.weight,
    `JFlat.Disk.quotient_basis,
    `JFlat.Disk.homogeneous_cycle,
    `JFlat.Disk.graded_corner,
    `JFlat.Disk.profile_of_data,
    `JFlat.Disk.Interface.move_eq,
    `JFlat.Disk.Roots.factor,
    `JFlat.Disk.Roots.folded,
    `JFlat.Disk.Roots.saddle_action,
    `JFlat.Disk.Roots.full_eq,
    `JFlat.Disk.Roots.compatible,
    `JFlat.Disk.Roots.law,
    `JFlat.Disk.Roots.expression,
    `JFlat.Disk.Roots.observe,
    `JFlat.Disk.Roots.Glue.rules,
    `JFlat.Disk.Roots.RealizesField.geometric,
    `JFlat.Disk.Dart.realizes,
    `JFlat.Disk.Roots.parameters,
    `JFlat.Disk.Roots.exponent,
    `JFlat.Disk.Roots.add,
    `JFlat.Disk.Roots.mul,
    `JFlat.Disk.Roots.dot,
    `JFlat.Disk.Roots.recover_bit,
    `JFlat.Disk.Roots.Law.character,
    `JFlat.Disk.form_expansion,
    `JFlat.Disk.reduce_form,
    `JFlat.Disk.free_reduction,
    `JFlat.KCert.equal,
    `JFlat.KCert.rank_of_certificate,
    `JFlat.Denominator.value,
    `JFlat.Denominator.nonzero,
    `JFlat.Denominator.obstruction,
    `JFlat.Denominator.nonpolynomial,
    `JFlat.Denominator.specialized,
    `JFlat.Symmetries.fixes_line,
    `JFlat.Symmetries.fixes_quotient,
    `JFlat.Heawood.wide,
    `JFlat.Heawood.odd_window,
    `JFlat.Heawood.counts,
    `JFlat.Heawood.exception,
    `JFlat.Heawood.deviation,
    `JFlat.Heawood.tally_step,
    `JFlat.Heawood.middle,
    `JFlat.Heawood.no_return,
    `JFlat.Heawood.balanced,
    `JFlat.Heawood.many_rows,
    `JFlat.Heawood.short_walk,
    `JFlat.Heawood.one_row,
    `JFlat.Heawood.same_sign,
    `JFlat.Heawood.half_window,
    `JFlat.Heawood.multiple,
    `JFlat.Heawood.parallel,
    `JFlat.Heawood.halve,
    `JFlat.Heawood.primitive_cycle,
    `JFlat.Heawood.parity_equal,
    `JFlat.Heawood.totals,
    `JFlat.Heawood.sign_parity,
    `JFlat.Heawood.charge_test,
    `JFlat.Disk.Spherical.Fixed.graded,
    `JFlat.Disk.Spherical.Fixed.norm_keep,
    `JFlat.Disk.Spherical.Fixed.norm_count,
    `JFlat.Disk.Spherical.Fixed.subdivision,
    `JFlat.Disk.Spherical.Fixed.Level.unique,
    `JFlat.Disk.Spherical.Fixed.level_of_cone,
    `JFlat.Disk.Spherical.Fixed.Level.scale,
    `JFlat.Disk.Spherical.Fixed.reverse_line,
    `JFlat.Disk.Spherical.Fixed.cut,
    `JFlat.Disk.Spherical.Fixed.joined,
    `JFlat.Disk.Spherical.Fixed.between_image,
    `JFlat.Disk.Spherical.Fixed.two_keys,
    `JFlat.Disk.Spherical.Fixed.alignment,
    `JFlat.Disk.Spherical.Fixed.align_of_checks,
    `JFlat.Disk.Spherical.Fixed.Common.bounds,
    `JFlat.Disk.Spherical.Fixed.Common.measureAt,
    `JFlat.Disk.Spherical.Fixed.Common.near,
    `JFlat.Disk.Spherical.Fixed.Common.wall,
    `JFlat.Disk.Spherical.Fixed.Common.edge,
    `JFlat.Disk.Spherical.Fixed.Common.collar_section,
    `JFlat.Disk.Spherical.Fixed.shift_shape,
    `JFlat.Disk.Spherical.Fixed.within_shift,
    `JFlat.Disk.Spherical.Fixed.rescaled,
    `JFlat.Disk.Spherical.Fixed.move_image,
    `JFlat.Disk.Spherical.Fixed.Common.elevation,
    `JFlat.Disk.Spherical.Fixed.Common.faithful,
    `JFlat.Disk.Spherical.Fixed.Common.continuous,
    `JFlat.Disk.Spherical.Fixed.Common.flat,
    `JFlat.Disk.Spherical.Fixed.Common.slice,
    `JFlat.Disk.Spherical.Fixed.Common.boundary,
    `JFlat.Disk.Spherical.Fixed.Common.intersection,
    `JFlat.Disk.Spherical.Fixed.Common.matched,
    `JFlat.Disk.Spherical.Fixed.Common.closed_pair,
    `JFlat.Disk.Spherical.Fixed.component_image,
    `JFlat.Disk.Spherical.Fixed.transfer,
    `JFlat.Disk.Spherical.Fixed.Common.regular_image,
    `JFlat.Disk.Spherical.Fixed.Common.carry_at,
    `JFlat.Disk.Spherical.Fixed.Aligned.at_point,
    `JFlat.Disk.Spherical.Fixed.Aligned.extends_iff,
    `JFlat.Disk.Spherical.Fixed.Aligned.coloring,
    `JFlat.Disk.Spherical.Fixed.Aligned.colorEquiv,
    `JFlat.Disk.Spherical.Fixed.Aligned.terms,
    `JFlat.Disk.Spherical.Fixed.Aligned.term_eq,
    `JFlat.Disk.Spherical.Fixed.Aligned.indexed,
    `JFlat.Disk.Spherical.Fixed.physical_eq,
    `JFlat.Disk.Spherical.Fixed.term_parity,
    `JFlat.Disk.Spherical.Fixed.parity_at,
    `JFlat.Disk.Spherical.Fixed.paired_even,
    `JFlat.Disk.Spherical.Fixed.product,
    `JFlat.Disk.Spherical.Fixed.push_atom,
    `JFlat.Disk.Spherical.Fixed.component_closed,
    `JFlat.Disk.Spherical.Fixed.Cover.paste,
    `JFlat.Disk.Spherical.Fixed.border_of_test,
    `JFlat.Disk.Spherical.Fixed.Aligned.traced,
    `JFlat.Disk.Spherical.Fixed.Aligned.legal_iff,
    `JFlat.Disk.Spherical.Fixed.single_ray,
    `JFlat.Disk.Spherical.Fixed.Common.hit,
    `JFlat.Disk.Spherical.Fixed.Common.seam_side,
    `JFlat.Disk.Spherical.Fixed.Common.vertices,
    `JFlat.Disk.Spherical.Fixed.Common.midpoint,
    `JFlat.Disk.Spherical.Fixed.Common.cover,
    `JFlat.Disk.Spherical.Fixed.Aligned.on_edge,
    `JFlat.Disk.Spherical.Fixed.Cut.paste,
    `JFlat.Disk.Spherical.Fixed.Cut.restriction,
    `JFlat.Disk.Spherical.Fixed.Cut.injective,
    `JFlat.Disk.Spherical.Fixed.Cut.reindex,
    `JFlat.Disk.Spherical.Fixed.web_zero,
    `JFlat.Disk.Spherical.Fixed.Aligned.cell_independent,
    `JFlat.Disk.Spherical.Fixed.Cut.three,
    `JFlat.Disk.Spherical.Fixed.Cut.cellular,
    `JFlat.Disk.Spherical.Fixed.Cut.split,
    `JFlat.Disk.Spherical.Fixed.enumerate_indices,
    `JFlat.Disk.Spherical.Fixed.distribute_cut,
    `JFlat.Disk.Spherical.Fixed.appears_iff,
    `JFlat.Disk.Spherical.Fixed.rows_of_test,
    `JFlat.Disk.Spherical.Fixed.measured_perm,
    `JFlat.Disk.Spherical.Fixed.Solid.model,
    `JFlat.Disk.Spherical.Fixed.Solid.standard,
    `JFlat.Disk.Spherical.Fixed.Solid.radial_standard,
    `JFlat.Disk.Spherical.Fixed.Common.surround,
    `JFlat.Disk.Spherical.Fixed.Common.ambient_slice,
    `JFlat.Disk.Spherical.Fixed.Solid.collar,
    `JFlat.Disk.Spherical.Fixed.Common.tube,
    `JFlat.Disk.Spherical.Fixed.Common.pack_embedding,
    `JFlat.Disk.Spherical.Fixed.Common.pack_trace,
    `JFlat.Disk.Spherical.Fixed.Solid.mirror,
    `JFlat.Disk.Spherical.Fixed.Solid.fixed,
    `JFlat.Disk.Spherical.Fixed.Common.inverted,
    `JFlat.Disk.Spherical.Fixed.Common.reflection,
    `JFlat.Disk.Spherical.Fixed.View.of_test,
    `JFlat.Disk.Spherical.Fixed.View.positive,
    `JFlat.Disk.Spherical.Fixed.View.web,
    `JFlat.Disk.Spherical.Fixed.View.strict,
    `JFlat.Disk.Spherical.Fixed.View.faithful,
    `JFlat.Disk.Spherical.Fixed.Common.plane_top,
    `JFlat.Disk.Spherical.Fixed.Common.plane_slice,
    `JFlat.Disk.Spherical.Fixed.Common.plane_injective,
    `JFlat.Disk.Spherical.Fixed.Common.slab,
    `JFlat.Disk.Spherical.Fixed.reflected_bands,
    `JFlat.Disk.Spherical.Fixed.Aligned.cellsOf_eq,
    `JFlat.Disk.Middle.embedded,
    `JFlat.Disk.Middle.classified,
    `JFlat.Disk.Middle.all_facts,
    `JFlat.Disk.Middle.delta,
    `JFlat.Disk.Middle.omission,
    `JFlat.Disk.Middle.bounded,
    `JFlat.Disk.Middle.shaped,
    `JFlat.Disk.Middle.extension]

@[noinline] private def independentGroup2 : Array Name := #[
    `JFlat.Disk.Middle.accepted,
    `JFlat.Disk.Middle.link,
    `JFlat.Disk.Middle.link_record,
    `JFlat.Disk.Middle.matching,
    `JFlat.Disk.Middle.complete,
    `JFlat.Disk.Middle.distinct,
    `JFlat.Disk.Middle.one,
    `JFlat.Disk.Middle.advance_eq,
    `JFlat.Disk.Spherical.Fixed.Tri.divide,
    `JFlat.Disk.Spherical.Fixed.Tri.subdivision,
    `JFlat.Disk.Spherical.Fixed.Tri.triangle,
    `JFlat.Disk.Spherical.Fixed.Tri.max_triangle,
    `JFlat.Disk.Spherical.Fixed.Tri.all_pages,
    `JFlat.Disk.Spherical.Fixed.View.flat_image,
    `JFlat.Disk.Spherical.Fixed.View.boundary_shape,
    `JFlat.Disk.Spherical.Fixed.Common.planar_flat,
    `JFlat.Disk.Spherical.Fixed.Common.collar_flat,
    `JFlat.Disk.Spherical.Fixed.Solid.scale_injective,
    `JFlat.Disk.Spherical.Fixed.Common.exchange,
    `JFlat.Disk.Spherical.Fixed.Collapse.lift_connected,
    `JFlat.Disk.Spherical.Fixed.Collapse.component,
    `JFlat.Disk.Spherical.Fixed.Collapse.components,
    `JFlat.Disk.Spherical.Fixed.Common.press_eq,
    `JFlat.Disk.Spherical.Fixed.Common.image_iff,
    `JFlat.Disk.Spherical.Fixed.Common.pressed_flat,
    `JFlat.Disk.Spherical.Fixed.Common.projectParts,
    `JFlat.Disk.Spherical.Fixed.Common.project_at,
    `JFlat.Disk.Spherical.Fixed.Crush.full,
    `JFlat.Disk.Spherical.Fixed.Crush.joined,
    `JFlat.Disk.Spherical.Fixed.Common.contract,
    `JFlat.Disk.Spherical.Fixed.Common.changeOfParts,
    `JFlat.Disk.Spherical.Fixed.Common.on_interval,
    `JFlat.Disk.Spherical.Fixed.Aligned.marked_edge,
    `JFlat.Disk.Spherical.Fixed.Cut.first_dot,
    `JFlat.Disk.Spherical.Fixed.Cut.second_dot,
    `JFlat.Disk.Spherical.Fixed.Cut.separate_left,
    `JFlat.Disk.Spherical.Fixed.Cut.separate_right,
    `JFlat.Disk.Spherical.Fixed.Cut.separate_sides,
    `JFlat.Disk.Spherical.Fixed.Cut.dress,
    `JFlat.Disk.Spherical.Fixed.Cut.record_eq,
    `JFlat.Disk.Spherical.Fixed.Cut.plane_split,
    `JFlat.Disk.Spherical.Fixed.move_record,
    `JFlat.Join.vertex_step,
    `JFlat.Join.edge_step,
    `JFlat.Join.vertex_recurrence,
    `JFlat.Join.vertex_formula,
    `JFlat.Join.edge_formula,
    `JFlat.Join.vertex_fifteen,
    `JFlat.Join.edge_thirty_one,
    `JFlat.Join.impossible,
    `JFlat.Join.ten_rows,
    `JFlat.Join.Fragment.parity,
    `JFlat.Join.Fragment.closes,
    `JFlat.Join.Tally.uniform,
    `JFlat.Join.splice_iff,
    `JFlat.Join.splice_distinct,
    `JFlat.Join.denominator,
    `JFlat.Join.no_iteration,
    `JFlat.Disk.Spherical.Schedule.count,
    `JFlat.Disk.Spherical.Schedule.recorded,
    `JFlat.Disk.Spherical.Schedule.exponents,
    `JFlat.Disk.Spherical.Atlas.marks_length,
    `JFlat.Disk.Spherical.Radial.Grid.source,
    `JFlat.Disk.Spherical.Radial.Grid.triple_of_seam,
    `JFlat.Disk.Spherical.Radial.Grid.seam_of_triple,
    `JFlat.Disk.Spherical.Radial.Spatial.open_edge,
    `JFlat.Disk.Spherical.Radial.Spatial.three_at,
    `JFlat.Disk.Spherical.Radial.Spatial.junction_stratum,
    `JFlat.Disk.Spherical.Radial.Spatial.unique_page,
    `JFlat.Disk.Spherical.Radial.Spatial.transversal,
    `JFlat.Disk.Spherical.Radial.Spatial.values_at,
    `JFlat.Disk.Spherical.Radial.Spatial.all_junctions,
    `JFlat.Disk.Spherical.Fixed.owner_count,
    `JFlat.Disk.Spherical.Fixed.owner_value,
    `JFlat.Disk.Spherical.Fixed.dot_product,
    `JFlat.Disk.Spherical.Fixed.Cut.distinct_spots,
    `JFlat.Disk.Spherical.Fixed.Cut.count_spots,
    `JFlat.Disk.Spherical.Fixed.Cut.spot_value,
    `JFlat.Disk.Spherical.Fixed.Aligned.actual_legal,
    `JFlat.Disk.Spherical.Fixed.Aligned.page_color,
    `JFlat.Disk.Spherical.Fixed.Common.counterpart,
    `JFlat.Disk.Spherical.Fixed.Aligned.reads_iff,
    `JFlat.Disk.Spherical.Fixed.Cut.incident_iff,
    `JFlat.Disk.Spherical.Fixed.Cut.byIncidence,
    `JFlat.Disk.Spherical.Fixed.Cut.assignments_once,
    `JFlat.Disk.Spherical.Fixed.Cut.one_factor,
    `JFlat.Disk.Spherical.Fixed.Cut.compare,
    `JFlat.Disk.Spherical.Fixed.Cut.realized,
    `JFlat.Disk.Spherical.Fixed.Retain.add,
    `JFlat.Disk.Spherical.Fixed.Retain.count_keys,
    `JFlat.Disk.Spherical.Fixed.Retain.scan,
    `JFlat.Disk.Spherical.Fixed.Retain.alternating,
    `JFlat.Disk.Spherical.Fixed.Retain.selected_eq,
    `JFlat.Disk.Spherical.Fixed.Retain.read_pages,
    `JFlat.Disk.Spherical.Fixed.Cut.first_read,
    `JFlat.Disk.Spherical.Fixed.Cut.second_read,
    `JFlat.Disk.Spherical.Fixed.Cut.read_euler,
    `JFlat.Disk.Spherical.Fixed.Cut.observed_eq,
    `JFlat.Disk.Spherical.Radial.closed_triples,
    `JFlat.Disk.Spherical.Radial.Spatial.recover_seams,
    `JFlat.Ribbon.strand,
    `JFlat.Ribbon.closed_orbit,
    `JFlat.Ribbon.connected,
    `JFlat.Ribbon.of_test,
    `JFlat.Ribbon.Surface.exhaustive,
    `JFlat.Ribbon.k33_faces,
    `JFlat.Ribbon.k33_flipped,
    `JFlat.Ribbon.cube_before,
    `JFlat.Ribbon.cube_after,
    `JFlat.Ribbon.petersen_torus,
    `JFlat.Ribbon.rotations,
    `JFlat.Ribbon.face_lengths,
    `JFlat.Ribbon.h713,
    `JFlat.Ribbon.h715,
    `JFlat.Ribbon.dual_k7,
    `JFlat.Ribbon.heawood_duals,
    `JFlat.Ribbon.reverse_heawood,
    `JFlat.Ribbon.ports,
    `JFlat.Ribbon.edge_names,
    `JFlat.Ribbon.petersen_l1,
    `JFlat.Ribbon.petersen_k0,
    `JFlat.Ribbon.petersen_k1,
    `JFlat.Ribbon.corner_labels,
    `JFlat.Ribbon.fano_incidence,
    `JFlat.Ribbon.fano_lines,
    `JFlat.KRows.edge,
    `JFlat.KRows.ports,
    `JFlat.KRows.graph,
    `JFlat.KRows.no_repeat,
    `JFlat.KRows.actual_entries,
    `JFlat.KRows.order,
    `JFlat.KRows.facts,
    `JFlat.KRows.missing,
    `JFlat.KRows.classify,
    `JFlat.KRows.coverage,
    `JFlat.KRows.correct,
    `JFlat.KRows.factor,
    `JFlat.KRows.six,
    `JFlat.KRows.generic,
    `JFlat.KRows.outside,
    `JFlat.SignedLinks.tetra_rotation,
    `JFlat.SignedLinks.proper_facts,
    `JFlat.SignedLinks.turn_rule,
    `JFlat.SignedLinks.opposite,
    `JFlat.SignedLinks.canonical,
    `JFlat.SignedLinks.spin_iff,
    `JFlat.SignedLinks.spin_sign,
    `JFlat.SignedLinks.orient_iff,
    `JFlat.SignedLinks.orient_sign,
    `JFlat.SignedLinks.chart_color,
    `JFlat.SignedLinks.pullback,
    `JFlat.SignedLinks.link_signs,
    `JFlat.SignedLinks.link_charge,
    `JFlat.SignedLinks.ends_proper,
    `JFlat.SignedLinks.ends_cancel,
    `JFlat.SignedLinks.perm_sum,
    `JFlat.SignedLinks.endpoint_sum,
    `JFlat.SignedLinks.Incidence.frames,
    `JFlat.SignedLinks.Incidence.proper,
    `JFlat.SignedLinks.Incidence.tait_boundary,
    `JFlat.SignedLinks.Incidence.tait_link,
    `JFlat.SignedLinks.sum_links,
    `JFlat.SignedLinks.Incidence.balance,
    `JFlat.SignedLinks.obstructions,
    `JFlat.SignedLinks.spin_color,
    `JFlat.SignedLinks.realize,
    `JFlat.SignedLinks.apply_colors,
    `JFlat.SignedLinks.FacetIncidence.color,
    `JFlat.SignedLinks.proposition_6_1,
    `JFlat.SignedLinks.extending,
    `JFlat.SignedLinks.formulas,
    `JFlat.SignedLinks.side_signs,
    `JFlat.SignedLinks.checked,
    `JFlat.SignedLinks.product_tait,
    `JFlat.SignedLinks.product_charge,
    `JFlat.SignedLinks.no_extension,
    `JFlat.SignedLinks.no_incidence,
    `JFlat.SignedLinks.product_chart,
    `JFlat.SignedLinks.product_incident,
    `JFlat.SignedLinks.no_global_assignment,
    `JFlat.SignedLinks.product_admits_top,
    `JFlat.SignedLinks.product_consistent,
    `JFlat.MatchingExtension.Pairing.step_inj,
    `JFlat.MatchingExtension.Pairing.walk_add,
    `JFlat.MatchingExtension.Pairing.walk_first,
    `JFlat.MatchingExtension.Pairing.separate,
    `JFlat.MatchingExtension.Pairing.disjoint,
    `JFlat.MatchingExtension.Pairing.same,
    `JFlat.MatchingExtension.Pairing.backwards,
    `JFlat.MatchingExtension.Pairing.join,
    `JFlat.MatchingExtension.Pairing.class_eq,
    `JFlat.MatchingExtension.Pairing.inhabited,
    `JFlat.MatchingExtension.Pairing.anchor_eq,
    `JFlat.MatchingExtension.Pairing.opposite,
    `JFlat.MatchingExtension.Pairing.flip_first,
    `JFlat.MatchingExtension.Pairing.flip_second,
    `JFlat.MatchingExtension.Pairing.two_color,
    `JFlat.MatchingExtension.Triple.rotate,
    `JFlat.MatchingExtension.Triple.swap,
    `JFlat.MatchingExtension.split_triples,
    `JFlat.MatchingExtension.Cover.double,
    `JFlat.MatchingExtension.Double.unique,
    `JFlat.MatchingExtension.Double.pairing,
    `JFlat.MatchingExtension.complement_pairing,
    `JFlat.MatchingExtension.paint_zero,
    `JFlat.MatchingExtension.paint_rest,
    `JFlat.MatchingExtension.paint_proper,
    `JFlat.MatchingExtension.matching_extends,
    `JFlat.MatchingExtension.TaitAt.range,
    `JFlat.MatchingExtension.TaitAt.perfect,
    `JFlat.MatchingExtension.TaitAt.distinct,
    `JFlat.MatchingExtension.ordered_of_distinct,
    `JFlat.MatchingExtension.TaitAt.ordered,
    `JFlat.MatchingExtension.matching_iff,
    `JFlat.MatchingExtension.Grid.assoc,
    `JFlat.MatchingExtension.Grid.comm,
    `JFlat.MatchingExtension.Grid.plus_minus,
    `JFlat.MatchingExtension.Grid.minus_plus,
    `JFlat.MatchingExtension.Grid.inverse,
    `JFlat.MatchingExtension.Grid.port_iff,
    `JFlat.MatchingExtension.Grid.black_slots,
    `JFlat.MatchingExtension.Grid.white_slots,
    `JFlat.MatchingExtension.Grid.black_perfect,
    `JFlat.MatchingExtension.Grid.white_perfect,
    `JFlat.MatchingExtension.Grid.white_iff,
    `JFlat.MatchingExtension.Grid.color_permutation,
    `JFlat.MatchingExtension.Grid.torus_extension,
    `JFlat.Disk.Spherical.Germ.loop,
    `JFlat.Disk.Spherical.Germ.direction,
    `JFlat.Disk.Spherical.Germ.untouched,
    `JFlat.Disk.Spherical.Germ.pulled,
    `JFlat.Disk.Spherical.Germ.recognize,
    `JFlat.Disk.Spherical.Germ.exit,
    `JFlat.Disk.Spherical.Germ.root,
    `JFlat.Disk.Spherical.Germ.step,
    `JFlat.Disk.Spherical.Germ.sound,
    `JFlat.Disk.FaceDegree.palette,
    `JFlat.Disk.FaceDegree.twice,
    `JFlat.Disk.FaceDegree.labels_used,
    `JFlat.Disk.FaceDegree.increment,
    `JFlat.Disk.FaceDegree.euler_cons,
    `JFlat.Disk.FaceDegree.total,
    `JFlat.Disk.FaceDegree.dot_count,
    `JFlat.Disk.FaceDegree.word,
    `JFlat.Disk.Roots.Term.add_weight,
    `JFlat.Disk.Roots.Term.zipped,
    `JFlat.Disk.Roots.Term.word,
    `JFlat.Disk.Roots.scaled_parameters,
    `JFlat.Disk.Roots.scaled_dots,
    `JFlat.Disk.Roots.Term.twice_power,
    `JFlat.Disk.Roots.monomial,
    `JFlat.Disk.Roots.at_weight,
    `JFlat.Disk.Spherical.Fixed.binary_injective,
    `JFlat.Disk.Spherical.Fixed.reads_of_weight,
    `JFlat.Disk.Spherical.Fixed.Slide.empty,
    `JFlat.Disk.Spherical.Fixed.Slide.single,
    `JFlat.Disk.Spherical.Fixed.Slide.from_source,
    `JFlat.Disk.Spherical.Fixed.Slide.turn,
    `JFlat.Disk.Spherical.Fixed.Slide.from_target,
    `JFlat.Disk.Spherical.Fixed.Slide.reflection,
    `JFlat.Disk.Spherical.Fixed.Ordinary.perm,
    `JFlat.Disk.Spherical.Fixed.Ordinary.shift_coeff,
    `JFlat.Disk.Spherical.Fixed.Ordinary.reorder,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Form.no_division,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Form.move,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Form.combine,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Form.pair,
    `JFlat.Disk.Spherical.Fixed.Ordinary.graded_entry,
    `JFlat.Disk.Spherical.Fixed.Ordinary.coeff_gen,
    `JFlat.Disk.Spherical.Fixed.Ordinary.coeff_zero,
    `JFlat.Disk.Spherical.Fixed.Ordinary.recovered,
    `JFlat.Disk.Spherical.Fixed.Ordinary.swap_dots,
    `JFlat.Disk.Spherical.Fixed.Ordinary.swap_map,
    `JFlat.Disk.Spherical.Fixed.Ordinary.swap_coefficient,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Form.symmetric,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewing.slide,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewing.adjoint,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewing.forward_list,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewing.carry,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewing.sum_glue,
    `JFlat.Disk.Spherical.Site.position,
    `JFlat.Disk.Spherical.Site.distinct_positions,
    `JFlat.Disk.Spherical.Site.two_positions,
    `JFlat.Disk.Spherical.Site.wall_directions,
    `JFlat.Disk.Spherical.Site.lengths,
    `JFlat.Disk.Spherical.Site.initial,
    `JFlat.Disk.Spherical.Site.touch_ok,
    `JFlat.Disk.Spherical.Site.pieces,
    `JFlat.Disk.Spherical.Site.valid,
    `JFlat.Disk.Spherical.Site.committed,
    `JFlat.Disk.Spherical.Site.one,
    `JFlat.Disk.Spherical.Site.vertices,
    `JFlat.Disk.Spherical.Site.floor,
    `JFlat.Disk.Spherical.Site.occurrence,
    `JFlat.Disk.Spherical.Site.tetra_iff,
    `JFlat.Disk.Spherical.Site.schedule,
    `JFlat.Disk.Spherical.Site.populated,
    `JFlat.Disk.Spherical.Site.atlas,
    `JFlat.Disk.Spherical.Site.Report.membership,
    `JFlat.Disk.Spherical.Site.atlas_links,
    `JFlat.Disk.Spherical.Site.wall_zip,
    `JFlat.Disk.Spherical.Site.panel_zip,
    `JFlat.Disk.Spherical.Site.all_pairs,
    `JFlat.Disk.Spherical.Site.paired,
    `JFlat.Disk.Spherical.Site.projections,
    `JFlat.Disk.Spherical.Site.atlas_incidence,
    `JFlat.Disk.Spherical.Germ.Bicolor.degree_perm,
    `JFlat.Disk.Spherical.Germ.Bicolor.absent,
    `JFlat.Disk.Spherical.Germ.Bicolor.degree_cons,
    `JFlat.Disk.Spherical.Germ.Bicolor.count_touched,
    `JFlat.Disk.Spherical.Germ.Bicolor.segment,
    `JFlat.Disk.Spherical.Germ.Bicolor.expand,
    `JFlat.Disk.Spherical.Germ.Bicolor.even_shrink,
    `JFlat.Disk.Spherical.Germ.Bicolor.same_degree,
    `JFlat.Disk.Spherical.Germ.Bicolor.insert,
    `JFlat.Disk.Spherical.Germ.Bicolor.part_mem,
    `JFlat.Disk.Spherical.Germ.Bicolor.part_end,
    `JFlat.Disk.Spherical.Germ.Bicolor.part_proper,
    `JFlat.Disk.Spherical.Germ.Bicolor.part_simple,
    `JFlat.Disk.Spherical.Germ.Bicolor.reduce,
    `JFlat.Disk.Spherical.Germ.Bicolor.edge_key,
    `JFlat.Disk.Spherical.Germ.Bicolor.no_parallel,
    `JFlat.Disk.Spherical.Germ.Bicolor.loop_rest,
    `JFlat.Disk.Spherical.Germ.Bicolor.small,
    `JFlat.Disk.Spherical.Germ.Bicolor.terminal,
    `JFlat.Disk.Spherical.Germ.Bicolor.select_first,
    `JFlat.Disk.Spherical.Germ.Bicolor.fresh_parts,
    `JFlat.Disk.Spherical.Germ.Bicolor.lonely,
    `JFlat.Disk.Spherical.Germ.Bicolor.retained_shape,
    `JFlat.Disk.Spherical.Germ.Bicolor.terminal_degree,
    `JFlat.Disk.Spherical.Germ.Bicolor.valences,
    `JFlat.Disk.Spherical.Germ.Bicolor.three_persists,
    `JFlat.Disk.Spherical.Germ.Bicolor.has_three,
    `JFlat.Disk.Spherical.Germ.Bicolor.selected_part,
    `JFlat.Disk.Spherical.Germ.Bicolor.local_count,
    `JFlat.Disk.Spherical.Germ.Bicolor.keeps_two,
    `JFlat.Disk.Spherical.Germ.Bicolor.trivalent,
    `JFlat.Disk.Spherical.Germ.Bicolor.local_degrees,
    `JFlat.Disk.Spherical.Germ.Bicolor.bicolored,
    `JFlat.Disk.Spherical.Germ.Bicolor.from_link,
    `JFlat.Disk.Spherical.SiteColor.thru_append,
    `JFlat.Disk.Spherical.SiteColor.around_eq,
    `JFlat.Disk.Spherical.SiteColor.length_eq,
    `JFlat.Disk.Spherical.SiteColor.to_perm,
    `JFlat.Disk.Spherical.SiteColor.boundary_range,
    `JFlat.Disk.Spherical.SiteColor.sheet_law,
    `JFlat.Disk.Spherical.SiteColor.local_law,
    `JFlat.Disk.Spherical.SiteColor.Covered.mono,
    `JFlat.Disk.Spherical.SiteColor.Covered.line,
    `JFlat.Disk.Spherical.SiteColor.top_line,
    `JFlat.Disk.Spherical.SiteColor.vertex_lines,
    `JFlat.Disk.Spherical.SiteColor.edge_line,
    `JFlat.Disk.Spherical.SiteColor.edge_lines,
    `JFlat.Disk.Spherical.SiteColor.floor_lines,
    `JFlat.Disk.Spherical.SiteColor.dead,
    `JFlat.Disk.Spherical.SiteColor.schedule_lines,
    `JFlat.Disk.Spherical.SiteColor.populated_lines,
    `JFlat.Disk.Spherical.SiteColor.atlas_lines,
    `JFlat.Disk.Spherical.SiteColor.thru_map,
    `JFlat.Disk.Spherical.SiteColor.filter_same,
    `JFlat.Disk.Spherical.SiteColor.only_one,
    `JFlat.Disk.Spherical.SiteColor.wall_side,
    `JFlat.Disk.Spherical.SiteColor.wall_pole,
    `JFlat.Disk.Spherical.SiteColor.position_iff,
    `JFlat.Disk.Spherical.SiteColor.traced_panels,
    `JFlat.Disk.Spherical.SiteColor.panel_side,
    `JFlat.Disk.Spherical.SiteColor.panel_pole,
    `JFlat.Disk.Spherical.SiteColor.directions,
    `JFlat.Disk.Spherical.SiteColor.legal_of_lines,
    `JFlat.Disk.Spherical.SiteColor.atlas_legal,
    `JFlat.Disk.Spherical.SiteColor.atlas_bicolored,
    `JFlat.Disk.Spherical.SiteColor.complement,
    `JFlat.Disk.Spherical.SiteColor.kept,
    `JFlat.Disk.Spherical.SiteColor.site_range,
    `JFlat.Disk.Spherical.SiteColor.circle_nonempty,
    `JFlat.Disk.Spherical.SiteColor.keep_circle,
    `JFlat.Disk.Spherical.SiteColor.count_entry,
    `JFlat.Disk.Spherical.SiteColor.site_count,
    `JFlat.Disk.Spherical.SiteColor.chi_sites,
    `JFlat.Disk.Spherical.Fixed.Common.sheet_iff,
    `JFlat.Disk.Spherical.Fixed.Common.cut_fiber,
    `JFlat.Disk.Spherical.Fixed.Common.half_contract,
    `JFlat.Disk.Spherical.Fixed.Common.face_subset,
    `JFlat.Disk.Spherical.Fixed.Common.half_point,
    `JFlat.Disk.Spherical.Fixed.Common.half_interval,
    `JFlat.Disk.Spherical.Fixed.Aligned.incoming_iff,
    `JFlat.Disk.Spherical.Fixed.Aligned.half_read,
    `JFlat.Disk.Spherical.Fixed.Aligned.half_count,
    `JFlat.Disk.Spherical.Fixed.Aligned.point_mark,
    `JFlat.Disk.Spherical.Fixed.Aligned.mark_ink,
    `JFlat.Disk.Spherical.Fixed.Aligned.marked_interior,
    `JFlat.Disk.Spherical.Fixed.Aligned.separate_marks,
    `JFlat.Disk.Spherical.Fixed.Aligned.all_marks,
    `JFlat.Disk.Spherical.Fixed.Aligned.readHalf_dots,
    `JFlat.Disk.Spherical.Fixed.Aligned.readHalf_eq,
    `JFlat.Disk.Spherical.Fixed.Aligned.halfCards_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.expanded,
    `JFlat.Disk.Spherical.Fixed.owners_map,
    `JFlat.Disk.Spherical.Fixed.Aligned.half_grouped,
    `JFlat.Disk.Spherical.Fixed.Aligned.body_over]

@[noinline] private def independentGroup3 : Array Name := #[
    `JFlat.Disk.Spherical.Fixed.Aligned.edge_open,
    `JFlat.Disk.Spherical.Fixed.Aligned.body_top,
    `JFlat.Disk.Spherical.Fixed.Aligned.body_traced,
    `JFlat.Disk.Spherical.Fixed.Ordinary.TripleDots.cube,
    `JFlat.Disk.Spherical.Fixed.Ordinary.TripleDots.Card.unit,
    `JFlat.Disk.Spherical.Fixed.Ordinary.TripleDots.Card.scaled,
    `JFlat.Disk.Spherical.Fixed.Ordinary.TripleDots.Card.fraction,
    `JFlat.Disk.Spherical.Fixed.Ordinary.TripleDots.Card.value,
    `JFlat.Disk.Spherical.Fixed.Ordinary.TripleDots.Card.power,
    `JFlat.Disk.Spherical.Fixed.Ordinary.TripleDots.Card.shift,
    `JFlat.Disk.Spherical.Fixed.Ordinary.TripleDots.Marking.shift,
    `JFlat.Disk.Spherical.Fixed.Ordinary.TripleDots.regular_fromClosed,
    `JFlat.Disk.Spherical.Fixed.Ordinary.TripleDots.Marking.zero,
    `JFlat.Disk.Spherical.Fixed.Ordinary.TripleDots.Marking.succ,
    `JFlat.Disk.Spherical.Fixed.Ordinary.TripleDots.Marking.monomial,
    `JFlat.Disk.Spherical.Fixed.Ordinary.TripleDots.include_coord,
    `JFlat.Disk.Spherical.Fixed.Ordinary.TripleDots.timesE_coord,
    `JFlat.Disk.Spherical.Fixed.Ordinary.TripleDots.Marking.realize_coord,
    `JFlat.Disk.Spherical.Fixed.Ordinary.TripleDots.Marking.representative,
    `JFlat.Disk.Spherical.Fixed.Ordinary.TripleDots.Marking.multiple,
    `JFlat.Disk.Spherical.Fixed.Ordinary.RawCovers.constant,
    `JFlat.Disk.Spherical.Fixed.Ordinary.RawCovers.testing_generator,
    `JFlat.Disk.Spherical.Fixed.Ordinary.RawCovers.covers_of_lifts,
    `JFlat.Disk.Spherical.Fixed.Ordinary.RawCovers.covers,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.at_lid,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.flat,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.compact,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.contact,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.surface_intersection,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.cover,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.reflect_at,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.ext,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.paste,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.same_trace,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.same_label,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.restriction,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.combined,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.pair_unique,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.every,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.single,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.all_pairs,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.unique_pairs,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.occurs,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.once,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.paint_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.choices_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.perPaint_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.records,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.sites_distinct,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.sites_read,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.term_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.observed_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.graded,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.fresh_height,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.Track.same_slot,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.Track.boundary_color,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.Track.unused,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.Track.fresh,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.Track.below,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.Track.same,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.Track.unchanged,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.Track.length,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.Track.grouped,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.Track.traced,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.Track.cards,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.Track.card_weight,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.Track.term_weight,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.Track.graded,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.weights,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.evaluate,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.size_eq,
    `JFlat.Integral.binary,
    `JFlat.Integral.split,
    `JFlat.Integral.divides,
    `JFlat.Integral.constant_one,
    `JFlat.Integral.square_index,
    `JFlat.Integral.index,
    `JFlat.Integral.onto,
    `JFlat.Integral.faithful,
    `JFlat.Integral.faithful_zero,
    `JFlat.Integral.factor,
    `JFlat.Integral.factors,
    `JFlat.Integral.dual_killed,
    `JFlat.Integral.radical,
    `JFlat.Integral.Replaced.numerator,
    `JFlat.Integral.Replaced.unchanged,
    `JFlat.Integral.Replaced.range,
    `JFlat.Integral.Replaced.proper,
    `JFlat.Integral.Replaced.all_multiples,
    `JFlat.Integral.Replaced.classes,
    `JFlat.Integral.Replaced.generate,
    `JFlat.Integral.Replaced.image,
    `JFlat.Integral.replace,
    `JFlat.Integral.dependency,
    `JFlat.Integral.two_coordinates,
    `JFlat.Integral.singular_column,
    `JFlat.Integral.alternatives,
    `JFlat.Integral.Tests.read,
    `JFlat.Integral.Tests.detect,
    `JFlat.Integral.Tests.support,
    `JFlat.Integral.Tests.separate,
    `JFlat.Integral.Tests.quotient_weight,
    `JFlat.Integral.Tests.kept,
    `JFlat.Integral.Tests.removed,
    `JFlat.Integral.Tests.member,
    `JFlat.Integral.Tests.count,
    `JFlat.Disk.Spherical.Fixed.Ordinary.FreeData.specializes,
    `JFlat.Disk.Spherical.Fixed.Ordinary.FreeData.pullback,
    `JFlat.Disk.Spherical.Fixed.Ordinary.FreeData.reduced,
    `JFlat.Disk.Spherical.Fixed.Ordinary.FreeData.evaluation,
    `JFlat.Disk.Spherical.Fixed.Ordinary.FreeData.graded,
    `JFlat.Disk.Spherical.Fixed.Ordinary.FreeData.zero,
    `JFlat.Disk.Spherical.Fixed.Ordinary.FreeData.plus,
    `JFlat.Disk.Spherical.Fixed.Ordinary.FreeData.shift,
    `JFlat.Disk.Spherical.Fixed.Ordinary.FreeData.times,
    `JFlat.Disk.Spherical.Fixed.Ordinary.FreeData.represent,
    `JFlat.Disk.Spherical.Fixed.Ordinary.FreeData.inE,
    `JFlat.GradedDet.entry,
    `JFlat.GradedDet.permutation_product,
    `JFlat.GradedDet.det_formula,
    `JFlat.GradedDet.det_eq_X_pow_of_isUnit,
    `JFlat.GradedDet.det_eq_X_pow,
    `JFlat.GradedDet.eval_one,
    `JFlat.GradedDet.det_pairing,
    `JFlat.GradedDet.character_block,
    `JFlat.GradedDet.Block.det,
    `JFlat.GradedDet.w4,
    `JFlat.Disk.W4Index.read_mon,
    `JFlat.Disk.W4Index.entry,
    `JFlat.Disk.W4Index.coeff,
    `JFlat.Disk.W4Index.block,
    `JFlat.Disk.W4Index.of_check,
    `JFlat.Disk.W4Index.determinants,
    `JFlat.Disk.W4Index.null,
    `JFlat.Disk.W4Index.graded_alternatives,
    `JFlat.Disk.W4Index.negative,
    `JFlat.Disk.W4Index.twenty,
    `JFlat.Disk.W4Index.upper,
    `JFlat.Disk.W4Index.exhaust,
    `JFlat.Disk.W4Index.constant,
    `JFlat.Disk.W4Index.rank_congruence,
    `JFlat.Disk.W4Index.faithful_columns,
    `JFlat.Disk.W4Index.read_id,
    `JFlat.Disk.W4Index.readAt_total,
    `JFlat.Disk.W4Index.read_column,
    `JFlat.Disk.W4Index.selected_independent,
    `JFlat.Disk.W4Index.gen_eq,
    `JFlat.Disk.W4Index.selected_sub,
    `JFlat.Disk.W4Index.off,
    `JFlat.Disk.W4Index.proj_col,
    `JFlat.Disk.W4Index.generator_grade,
    `JFlat.Disk.W4Index.spans,
    `JFlat.Disk.W4Index.degree_count,
    `JFlat.Disk.W4Index.encode_injective,
    `JFlat.Disk.W4Index.same_lists,
    `JFlat.Disk.W4Index.undivided,
    `JFlat.Disk.W4Index.vanish,
    `JFlat.Disk.W4Index.invariant,
    `JFlat.Disk.W4Index.Evaluations.mono,
    `JFlat.Disk.W4Index.Evaluations.orthogonal,
    `JFlat.Disk.W4Index.Evaluations.disjoint,
    `JFlat.Disk.W4Index.Evaluations.killed,
    `JFlat.Disk.W4Index.Evaluations.transfer,
    `JFlat.Disk.W4Index.Evaluations.generators,
    `JFlat.Disk.W4Index.Evaluations.twoPoint,
    -- General arguments behind the two-point calculation and the two marked geometries.
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.occurs,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.degree,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.onto,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.finite_parts,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.bounded,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.close,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.sheet,
    `JFlat.Disk.Spherical.Radial.VertexLink.isolated,
    `JFlat.Disk.Spherical.Radial.VertexLink.at_corner,
    `JFlat.Disk.Spherical.Radial.VertexLink.point,
    `JFlat.Disk.Spherical.Fixed.Common.contracted,
    `JFlat.Disk.Spherical.Fixed.Common.core,
    `JFlat.Disk.Spherical.Fixed.Common.core_smooth,
    `JFlat.Disk.Spherical.Fixed.Common.collar_smooth,
    `JFlat.Disk.Spherical.Fixed.Common.incident_neighborhood,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.lattice,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.range,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.universal,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.symmetric,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.extend,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.generate,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.expansion,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.coordinates,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.bound,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.detect,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.probe_sum,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.independent,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.solve,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.basis,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.finite_rank,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.minor_formula,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.minor,
    `JFlat.Disk.Spherical.Fixed.Ordinary.allowed,
    `JFlat.Disk.MarkedInput.Grading.of_acyclic,
    `JFlat.Disk.MarkedInput.Grading.k1_zero,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.even_iff,
    `JFlat.Disk.MarkedInput.generated_ok,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.exterior,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.drawing,
    `JFlat.Disk.MarkedInput.bindok,
    `JFlat.Disk.MarkedInput.frameok,
    `JFlat.Disk.MarkedInput.w_input,
    `JFlat.Disk.MarkedInput.c_input,
    `JFlat.Disk.MarkedInput.accepted,
    `JFlat.Disk.MarkedInput.count,
    `JFlat.Disk.MarkedInput.of_test,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.incident,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.real_sign,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.checkVertex,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.depth,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.listed,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.listedEdge,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.read,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.turns,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.edge_image,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.whole,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.linear,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.left_mem,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.right_mem,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.weak,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.endpoint,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.on_edge,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.segment_line,
    `JFlat.Disk.MarkedInput.plane_square,
    `JFlat.Disk.MarkedInput.from_source,
    `JFlat.Disk.Points.tabulate_eq,
    `JFlat.Disk.Points.equal_iff,
    `JFlat.Disk.Points.graded,
    `JFlat.Disk.Points.support,
    `JFlat.Disk.Spherical.Radial.VertexLink.read,
    `JFlat.Disk.Spherical.Radial.VertexLink.exact_flags,
    `JFlat.Disk.Spherical.Radial.VertexLink.diagram,
    `JFlat.Disk.Spherical.Radial.VertexLink.lookup,
    `JFlat.Disk.Spherical.Radial.VertexLink.classify,
    `JFlat.Disk.Spherical.Radial.VertexLink.sub_keys,
    `JFlat.Disk.Spherical.Radial.VertexLink.in_face,
    `JFlat.Disk.Spherical.Radial.VertexLink.all_sides,
    `JFlat.Disk.Spherical.Radial.VertexLink.incident_iff,
    `JFlat.Disk.Spherical.Radial.VertexLink.singular_iff,
    `JFlat.Disk.Spherical.Radial.VertexLink.local_of_check,
    `JFlat.Disk.Spherical.Fixed.Ordinary.terminal_edge,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.track,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.Track.residues,
    `JFlat.Disk.Spherical.Fixed.Ordinary.table_at,
    `JFlat.Disk.Spherical.Fixed.Ordinary.reverse,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.residues,
    `JFlat.Disk.MarkedInput.Geometry.parity,
    `JFlat.Disk.StateDegree.Cycles.exact,
    `JFlat.Disk.StateDegree.represented,
    `JFlat.Disk.StateDegree.gen,
    `JFlat.Disk.StateDegree.test,
    `JFlat.Disk.StateDegree.respects,
    `JFlat.Disk.StateDegree.read,
    `JFlat.Disk.StateDegree.projection,
    `JFlat.Disk.StateDegree.image,
    `JFlat.Disk.StateDegree.member,
    `JFlat.Disk.StateDegree.commute,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Tester.total,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Tester.Cells.degree,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Tester.colorings,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Tester.body,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Tester.graded,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Tester.trace,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Tester.place,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Independent.rotate,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.side_independent,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.same_level,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.distinct,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.independent,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.bary_unique,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.reflected,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.change_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.equal_at,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.extended,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.determined,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.forced,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.restrict_injective,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.attach,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.degree,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.traced,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.at_floor,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.at_roof,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.flat,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.compact_whole,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.limits,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.seam,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.product,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.top,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.cover,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.moved_at,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.finite_whole,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.ext,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.paste,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.token,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.count_tokens,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.census,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.slots_ok,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.regular_locus,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.triangles,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.neighborhoods,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.exhaustive,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.vertices,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.edges,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.faces,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.central,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.attachment,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.fiber,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.footprint,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.propagate,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.atInterior,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.not_regular,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.left_out,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.right_out,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Model.balance,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.patch_check,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.patch_read,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.cells,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.through,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.chained,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.slot_iff,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.inside,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.head_in,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.owned,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.arrival,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.has_slot,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.on_ribbon,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.meets,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.only,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.crossing,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.data_only,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.from_frame,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.owner_present,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.regular_iff,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.at_node,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.at_edge,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.at_interior,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.unordered_perm,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.of_source,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.c30_layout,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.w4_layout,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.c30_model,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.w4_model,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Model.short,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Ratio.pos,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Ratio.range,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Ratio.strict,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Ratio.one_sub,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Ratio.recover,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Ratio.scale,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.cast_gap,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.node_xy,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.node_pos,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.linear_interp,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.interpolates,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.tag_mem,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.tag_exists,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.pos_unique,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.absent,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.located,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.ready,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Ready.sig,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Ready.found,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Ready.both,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Ready.match_ends,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Ready.tile,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.halfspace,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.inside_only,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.point_incident,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.bar_endpoints,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.bar_incident,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.edge_stratum,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.strata,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.reconstruction,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.reconstruct,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.leg_mem,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.mark,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.pages,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.localColor,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.seams,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Plane.linear,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Plane.evaluate,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.atNode,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.center_mem,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Cell.bounds,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.nonneg,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.nonpos,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.wall,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.closed_mix,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Plane.mix,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.center_line,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.edge_line,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.same_key,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.at_rail,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.band_ok,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.first_in]

@[noinline] private def independentGroup4 : Array Name := #[
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.second_in,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Rail.u_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Rail.v_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Rail.p_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Rail.q_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Rail.bottom,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Rail.rectangle,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.links_data_only,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.at_frame,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.triangulation,
    `JFlat.Disk.MarkedInput.realized,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.triangle_compact,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.support_finite,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.support_bounds,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.regular_at,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.along,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.center_regular,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.toward,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.separate,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.outer_kept,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.port_kept,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.retained_pages,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.actual,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.counted,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.order,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.track,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.knot_iff,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.ends_draw,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.ends_pos,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.covers_edge,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.at_rim,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.no_knots,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.support_slice,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.regular_slice,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.contact,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.local_union,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.ends_in_pool,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.arity_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.meets_triple,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.regular_complement,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.linear_depth,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.same_side,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Rail.rows,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Rail.part,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Rail.slice,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.number_inj,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.no_duplicates,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.step_sound,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.key_sound,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.link_checked,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.stars_named,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.stars_key,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.stars_center,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.star_at,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.bar_at,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.diagram,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.finite,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.readings,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.zipped,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.iff_routes,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.equal,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.extend,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.color_class,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.color_key,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.all_three,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.tally_congr,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.local_kept,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.hit,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.source,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.bijective,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.term_of_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.read,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.matched,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.records,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.graded,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.sewing,
    `JFlat.Disk.Notebook.marked_edge,
    `JFlat.Disk.Notebook.faces,
    `JFlat.Disk.Notebook.ports,
    `JFlat.Disk.Notebook.from_source,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.large,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.Weight.variable_one,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.Weight.add,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.Weight.mul,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.Weight.pow,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.Weight.coefficient,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.Weight.sum,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.one,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.two,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.three,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.denom,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.pigment_weight,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.twice,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.total,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.select,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.homogeneous,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Family.uniform_sheet,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.three_interfaces,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.stack_degree,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.uniform,
    `JFlat.Disk.Correspondence.agree,
    `JFlat.Disk.Correspondence.descends,
    `JFlat.Disk.Correspondence.read,
    `JFlat.Disk.Correspondence.back,
    `JFlat.Disk.Correspondence.represents,
    `JFlat.Disk.Correspondence.commute,
    `JFlat.Disk.Correspondence.pieces,
    `JFlat.Disk.Correspondence.dimension,
    `JFlat.Disk.Correspondence.apply_match,
    `JFlat.Disk.Correspondence.range,
    `JFlat.Disk.Correspondence.image_iff,
    `JFlat.Disk.Correspondence.kernel,
    `JFlat.Disk.Correspondence.edges_map,
    `JFlat.Disk.Correspondence.corner,
    `JFlat.Disk.Correspondence.graded_cycles,
    `JFlat.Disk.Correspondence.exact_at,
    `JFlat.Disk.MarkedInput.Presents.ordinary,
    `JFlat.Disk.MarkedInput.Presents.profile,
    `JFlat.Disk.MarkedInput.Presents.c30,
    `JFlat.Disk.MarkedInput.Presents.w4,
    `JFlat.Disk.Spherical.Fixed.Ordinary.across,
    `JFlat.Disk.Spherical.Fixed.Ordinary.joint,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.joint_at_lid,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.joint_at_floor,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.collared,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.Divides,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.factor_ne,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.denominator_ne,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.Divides.unique,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.quotient,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.ordinary,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.quotient_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.elem,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.insertElems,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.bump,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.bump_sum,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.express,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.emb,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.var,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.emb_inj,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.poles,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.cancel,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.rational,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.clear,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.polynomial_iff,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.ClosedFormula,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.standard,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.at_zero,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Segment,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Triangle,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.support,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.star,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.singular,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.regular,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.star_iff,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.covered,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.present,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.compact,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.polyhedral,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.tile_regular,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.owner,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.incident,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.onto,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.finite,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.seams,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.Proper,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.retained,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.closed,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.regular_iff,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.singular_in,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.surface,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.constant,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.label,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.labelled,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.number,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.euler,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.cells,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.singular_closed,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.face_label,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.tiles_map,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.counts,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.alternating,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.total,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.singular_count,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.retained_count,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.subcomplex,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.OnLid,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.directions,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.Sides,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.LinkAt,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.isolate,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.local_star,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.lonely,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Drawing.tester,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Drawing.degree,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Drawing.coloring,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Drawing.count,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.all,
    `JFlat.Disk.Spherical.Fixed.chosen,
    `JFlat.Disk.Spherical.Fixed.closure_chosen,
    `JFlat.Disk.Spherical.Fixed.band_inside,
    `JFlat.Disk.Spherical.Fixed.chosen_moved,
    `JFlat.Disk.Spherical.Fixed.band_join,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.traceSet,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.retained,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.retained_closed,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.contained,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.vertical,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.project,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.intersection,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.retained_union,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Stack.retained_inter,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.retained_union,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.retained_inter,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.midpoint,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.realEuler,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.retained,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.active_iff,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.real_count,
    `JFlat.Disk.Spherical.Fixed.Aligned.keepPages,
    `JFlat.Disk.Spherical.Fixed.Aligned.closed_pages,
    `JFlat.Disk.Spherical.Fixed.Aligned.dense,
    `JFlat.Disk.Spherical.Fixed.Aligned.retained_pages,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.squeeze,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.continuous_squeeze,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.squeeze_zero,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.stationary,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.end_map,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.regular_squeeze,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.preserves,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.preserves_closed,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Body.retract,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.pages,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.core,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.film_count,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Counted,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.initial_count,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.named,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.CountedSheet,
    `JFlat.Disk.Samples.columns,
    `JFlat.Disk.Samples.minor,
    `JFlat.Disk.Samples.extend,
    `JFlat.Disk.StateDegree.raw,
    `JFlat.Disk.StateDegree.asState,
    `JFlat.Disk.StateDegree.testOn,
    `JFlat.Disk.StateDegree.restrictTo,
    `JFlat.Disk.StateDegree.block,
    `JFlat.Disk.StateDegree.column,
    `JFlat.Disk.StateDegree.rank_bound,
    `JFlat.Disk.StateDegree.separate,
    `JFlat.Disk.StateDegree.rep,
    `JFlat.Disk.StateDegree.sample_rank,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Checked,
    `JFlat.Disk.Points.Block.wordsAt,
    `JFlat.Disk.Points.Block.Lists,
    `JFlat.Disk.Points.Block.lists,
    `JFlat.Disk.Points.Block.Pick,
    `JFlat.Disk.Points.Block.propose,
    `JFlat.Disk.Points.Block.cut,
    `JFlat.Disk.Points.Block.liftBits,
    `JFlat.Disk.Points.Block.source,
    `JFlat.Disk.Points.Block.test,
    `JFlat.Disk.Points.Block.sourceIndex,
    `JFlat.Disk.Points.Block.testIndex,
    `JFlat.Disk.Points.Block.extract,
    `JFlat.Disk.Points.Block.witness,
    `JFlat.Disk.Points.Block.Valid,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.A,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.B,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.left,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.right,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.reflect,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.middle,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.three,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.support,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.regular,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.dots,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.onFirst,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.onSecond,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.onBase,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.onStrip,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Together,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Together.bottom,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Together.top,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Together.film,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Together.accept,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.read_pair,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.associate,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Together.ends,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Together.term,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.hues,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.fraction_congr,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.scalar_congr,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Agrees,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.correspondence,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Same,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.same,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Same.fraction,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Same.formula,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Same.scalar,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Shape,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Shape.next,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Ready.pattern,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.shape,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.empty_sheet,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.no_color,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Same.retained,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.zero_of_closed,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Complex,
    `JFlat.Disk.Points.Source.negative,
    `JFlat.Disk.MarkedInput.finite_image,
    `JFlat.Disk.StateDegree.witnesses,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.nearColor,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.near_iff,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.singular_point,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.all_three,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Drawing.intrinsic,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Reembed,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Reembed.parts,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Reembed.pull,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Reembed.at_point,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Reembed.mem,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Reembed.regions,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Reembed.near,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Reembed.retained,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Reembed.legal,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Reembed.reindex,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Signed,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.tally,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.tally_add,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.tally_list,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.signed,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.signed_mem,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.by_cells,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.Strata,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.whole,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.triple,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.colored,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.block,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.invariant,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.SameTerm,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.SameTerm.join,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Reembed.dotted,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.singular,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.degree,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.count,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.term,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Relabel,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Relabel.pairs,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Relabel.whole,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Relabel.compare,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Relabel.rational,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Refines,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Mass,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Mass.unique,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Mass.add,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.nothing,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.singleton,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Jump,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Jump.unique,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Jump.add,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Jump.pt,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Jump.interval,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.height,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.separates,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.level,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Measure,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Measure.unique,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Measure.add,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.zero,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.point,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.char,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.fiber,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.cut,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.open_band,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.line,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.reverse,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.line_cut,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.vertex,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.edge,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.region,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.rotate,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.swap,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.flip,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.ne,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.ordered,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.sectionPoint,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.interpolate,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.ends,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.relative,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.band,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.inside,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.cross_section,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.triangle,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Simplex,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Simplex.weight,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.simple,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.multiplicity]

@[noinline] private def independentGroup5 : Array Name := #[
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.once,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Uncut,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.count_pieces,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.count_union,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.euler_measure,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.independent,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.original,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.image,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.once,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.fixed,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.mapped,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Chart.apply,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Chart.injective,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Chart.line,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Chart.triangle,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Chart.independent,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Chart.simple,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Piecewise,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Piecewise.subdivide,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.stationary,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Motion,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Move,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.change_of_mesh,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.PLClass,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Move.refines,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.PLClass.degree,
    `JFlat.PL.Cone.ray,
    `JFlat.PL.Cone.domain,
    `JFlat.PL.Cone.compact,
    `JFlat.PL.Cone.atParam,
    `JFlat.PL.Cone.cont,
    `JFlat.PL.Cone.image,
    `JFlat.PL.Cone.push,
    `JFlat.PL.Cone.one_side,
    `JFlat.PL.Cone.twice,
    `JFlat.PL.Cone.near,
    `JFlat.PL.Cone.mix,
    `JFlat.PL.Cone.convex,
    `JFlat.PL.Cone.Extends,
    `JFlat.PL.Cone.stretch,
    `JFlat.PL.Cone.uniform,
    `JFlat.PL.Cone.ray_ray,
    `JFlat.PL.Cone.ray_fst,
    `JFlat.PL.Cone.tube,
    `JFlat.PL.Cone.stable,
    `JFlat.PL.Cone.tangent,
    `JFlat.PL.Cone.conical,
    `JFlat.PL.Cone.forward,
    `JFlat.PL.Cone.scaling,
    `JFlat.PL.Cone.box,
    `JFlat.PL.Cone.small_box,
    `JFlat.PL.Cone.radial,
    `JFlat.PL.Cone.closed,
    `JFlat.PL.Cone.expand,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.sector,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Contract,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Contract.scaled,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Contract.distinct,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Contract.tangent_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.unit_mix,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.wire_contract,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.tile_contract,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.spans_sector,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.touches,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.separate_tiles,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.separate_wires,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.star_cone,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Pencil,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.extend_line,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.end_ray,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.wire_ray,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.DirectionLink,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.direction_link,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.Cones,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.cones,
    `JFlat.Disk.Unbounded.rep_iff,
    `JFlat.Disk.Unbounded.change_eq,
    `JFlat.Disk.Unbounded.square_section,
    `JFlat.Disk.Unbounded.completed_coordinate,
    `JFlat.Disk.Unbounded.cube_coordinate,
    `JFlat.Disk.Unbounded.Complete.read_cells,
    `JFlat.Disk.Unbounded.Complete.pieces,
    `JFlat.Disk.Unbounded.Complete.all_outer,
    `JFlat.Disk.Unbounded.Complete.page_extension,
    `JFlat.Disk.Unbounded.Complete.sections,
    `JFlat.Disk.Unbounded.Complete.flat_patches,
    `JFlat.Disk.Unbounded.Complete.propagate,
    `JFlat.Disk.Unbounded.Complete.incidence,
    `JFlat.Disk.Unbounded.path_result,
    `JFlat.PL.Templates.template_flat,
    `JFlat.Disk.MarkedInput.Identification.graded,
    `JFlat.Disk.MarkedInput.Identification.compatible,
    `JFlat.Disk.MarkedInput.Identification.shifts,
    `JFlat.Disk.MarkedInput.Identification.image,
    `JFlat.Disk.MarkedInput.Identifications.presents,
    `JFlat.Disk.MarkedInput.Identifications.stable,
    `JFlat.Disk.MarkedInput.Identifications.glue,
    `JFlat.Disk.MarkedInput.Identifications.reflect,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.solid,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Common.one,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Charts.invariant,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Covered.add,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Straight.closedHull,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.away,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.facets,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.retained,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.triple,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.promote,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.agrees,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.polygonal,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Extension.preserve,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Extension.extend,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Extension.extend_back,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Extension.Relative.padded,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Extension.Relative.charts,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Extension.Relative.collar_charts,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Carrier.finite,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Carrier.counted,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Carrier.graded,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Carrier.trace,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Carrier.mesh_degree,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Carrier.mesh_legal,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Carrier.mesh_relabel,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Change.legal,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Change.reindex,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Change.degree,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Change.count,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Change.relabel,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.surface,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.sites_finite,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.graph_pad,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.collar,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.parts,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.grade,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.base_near,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.high_near,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.legal,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.colors,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.retained,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.count,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.groups,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.normalized,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Match.change,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Match.motion,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Match.dotted,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.obstruction,
    `JFlat.Disk.Unbounded.TrackCover.track_finite,
    `JFlat.Disk.Unbounded.TrackCover.node_eq,
    `JFlat.Disk.Unbounded.TrackCover.closed_region,
    `JFlat.Disk.Unbounded.TrackCover.in_region,
    `JFlat.Disk.Unbounded.TrackCover.injective,
    `JFlat.Disk.Unbounded.TrackCover.surjective,
    `JFlat.Disk.Unbounded.TrackCover.components,
    `JFlat.Disk.Unbounded.TrackCover.components_at,
    `JFlat.Disk.Unbounded.TrackCover.colorings,
    `JFlat.Disk.Unbounded.TrackCover.index,
    `JFlat.Disk.Unbounded.TrackCover.boundary,
    `JFlat.Disk.Unbounded.TrackCover.extension,
    `JFlat.Disk.Unbounded.Weld.closed,
    `JFlat.Disk.Unbounded.Weld.cover,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.dense_except,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.edge_dense,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.vertex_site,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.star_color,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.site,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.colors_at_rim,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.admissible,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.bijection,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.exact_term,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.entries,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.all_tests,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Value.axis,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Value.join,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.triangle_union,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.strip,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.film_cuts,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.ExactCuts.along,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.lifted,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.to_lid,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.from_lid,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.attach_lid,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Perspective.domains,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Perspective.Domain.image,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Perspective.slice,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.perspective_count,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.read_count,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.rational_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.formula_iff,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.use_formula,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.Coords.unique,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.at_node,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.Coords.blend,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.open_coords,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.distinct_nodes,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.bar_ne,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.ordered,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.triple_nodes,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.nodup,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.Part.simple,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.Part.inside,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.Part.local_coords,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.Part.bar_inj,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.Part.unique,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.partition,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.Subcomplex.closed,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.Subcomplex.inside,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.sample_count,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.value,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.strip,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.rail_mem,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.rail_inj,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.vert_mem,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.list_nodup,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.sublist,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.compact_edge,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.compact_cut,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.closure_cut,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.vert_retained,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.point_image,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.cut,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.part_count,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.cut_count,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.signs,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.web_count,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.relevel,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.convex_image,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.Good.sub,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.injective,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.shape,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.node_inj,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.point_in,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.line_in,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.Good.point,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.Good.line,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.Good.face,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.unique,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.to_point,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.side_parts,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.face_parts,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.node_count,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.ends,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.triangle,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.wall,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.cycle,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.apart,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.total,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.remove,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.point_value,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.points_sum,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.disjoint,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.line_value,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.no_side,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.page_value,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.lookup,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.distinct,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.selection,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.vertices_mem,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.edges_mem,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.valid_selection,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.vertex_shape,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.edge_shape,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.all_values,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.alternating,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.count,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.law,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.covered,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.cells,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.retained,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.page_euler,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.local_carrier,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.singular,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.at_point,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.mem,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.near,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.retained,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.local_legal,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.transports,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.relabel,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.count,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.colors,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.pairs,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.whole,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.sites,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.rational,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.local_mark,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.ofCarrier,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.ofCarrier_respects,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.DiskColors.three,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.DiskColors.mem_patches,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.DiskColors.closed,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.DiskColors.seams,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.DiskColors.read,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.DiskColors.near_base,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.DiskColors.above,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.DiskColors.core_rule,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Visibility.interval,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Visibility.endpoint,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Visibility.point,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Visibility.site_in,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Visibility.show_view,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.film_views,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Views.along,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Visible.edge_label,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Visible.hits,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Visible.recover,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Carries.lift,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Carries.bring,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Carries.below,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.restrict_colors,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.ident_carries,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.strip_witness,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.strip_near_iff,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.strip_colors,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.AttachColors.strip_map,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.AttachColors.base_map,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.AttachColors.only_below,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.AttachColors.all_near,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.AttachColors.local_join,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PairColors.lower,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PairColors.higher,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PairColors.bound_left,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PairColors.bound_right,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PairColors.rule,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.finiteColors,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.identify_colors,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.raw_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.raw_iff,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.use_raw,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Nerve.cons,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Nerve.clip,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Nerve.formula,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Nerve.exists_cover,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.from_nerve,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.nerve_pair,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.meet_iff,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.total_iff,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.nerve_sweep,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.exponent_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.weighted_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.external_iff,
    `JFlat.Disk.Unbounded.Shell.OnSphere,
    `JFlat.Disk.Unbounded.Shell.sweep,
    `JFlat.Disk.Unbounded.Shell.level,
    `JFlat.Disk.Unbounded.Shell.OnSphere.mono,
    `JFlat.Disk.Unbounded.Shell.OnSphere.union,
    `JFlat.Disk.Unbounded.Shell.radial,
    `JFlat.Disk.Unbounded.Shell.contact,
    `JFlat.Disk.Unbounded.Shell.bounds,
    `JFlat.Disk.Unbounded.Shell.slice,
    `JFlat.Disk.Unbounded.Shell.joint,
    `JFlat.Disk.Unbounded.Shell.at_level,
    `JFlat.Disk.Unbounded.Shell.lower,
    `JFlat.Disk.Unbounded.Shell.upper,
    `JFlat.Disk.Unbounded.Shell.unite,
    `JFlat.Disk.Unbounded.Shell.void,
    `JFlat.Disk.Unbounded.Shell.compact,
    `JFlat.Disk.Unbounded.Shell.straight,
    `JFlat.Disk.Unbounded.Shell.one,
    `JFlat.Disk.Unbounded.Shell.clip,
    `JFlat.Disk.Unbounded.Shell.value,
    `JFlat.Disk.Unbounded.Shell.scale_value,
    `JFlat.Disk.Unbounded.Shell.flat_level,
    `JFlat.Disk.Unbounded.Shell.coeff,
    `JFlat.Disk.Unbounded.Shell.diagonal,
    `JFlat.Disk.Unbounded.Shell.wall,
    `JFlat.Disk.Unbounded.Shell.Sheet.exact_cut,
    `JFlat.Disk.Unbounded.Shell.Sheet.panel,
    `JFlat.Disk.Unbounded.Shell.Sheet.touch,
    `JFlat.Disk.Unbounded.Shell.Sheet.collar,
    `JFlat.Disk.Unbounded.Shell.attach,
    `JFlat.Disk.Unbounded.Shell.Sheet.attach,
    `JFlat.Disk.Unbounded.Shell.Sheet.change,
    `JFlat.Disk.Unbounded.Shell.cone,
    `JFlat.Disk.Unbounded.Shell.triangle,
    `JFlat.Disk.Unbounded.Shell.pointed,
    `JFlat.Disk.Unbounded.Shell.fan,
    `JFlat.Disk.Unbounded.Shell.cap_value,
    `JFlat.Disk.Unbounded.Shell.seed,
    `JFlat.Disk.Unbounded.Shell.Beam.gain,
    `JFlat.Disk.Unbounded.Shell.Beam.boundary,
    `JFlat.Disk.Unbounded.Shell.Beam.height,
    `JFlat.Disk.Unbounded.Shell.Beam.height_cons,
    `JFlat.Disk.Unbounded.Shell.Beam.height_pos,
    `JFlat.Disk.Unbounded.Shell.Beam.body,
    `JFlat.Disk.Unbounded.Shell.Beam.Fit.result,
    `JFlat.Disk.Unbounded.Shell.Beam.domain,
    `JFlat.Disk.Unbounded.Shell.Beam.place,
    `JFlat.Disk.Unbounded.Shell.Beam.Fit.coordinates,
    `JFlat.Disk.Unbounded.Shell.Beam.Fit.compact,
    `JFlat.Disk.Unbounded.Shell.Beam.image,
    `JFlat.Disk.Unbounded.Shell.Beam.tip,
    `JFlat.Disk.Unbounded.Shell.Beam.Fit.contact,
    `JFlat.Disk.Unbounded.Shell.Beam.Fit.surface,
    `JFlat.Disk.Unbounded.Shell.Beam.Fit.realization,
    `JFlat.Disk.Unbounded.Shell.Sketch,
    `JFlat.Disk.Unbounded.Shell.Ink,
    `JFlat.Disk.Unbounded.Shell.select,
    `JFlat.Disk.Unbounded.Shell.showAt,
    `JFlat.Disk.Unbounded.Shell.shown,
    `JFlat.Disk.Unbounded.Shell.lit]

@[noinline] private def independentGroup6 : Array Name := #[
    `JFlat.Disk.Unbounded.Shell.dark,
    `JFlat.Disk.Unbounded.Shell.Lands,
    `JFlat.Disk.Unbounded.Shell.Lands.seen,
    `JFlat.Disk.Unbounded.Shell.CellTree.count,
    `JFlat.Disk.Unbounded.Shell.separate,
    `JFlat.Disk.Unbounded.Shell.Board.read,
    `JFlat.Disk.Unbounded.Shell.Board.displayed,
    `JFlat.Disk.Unbounded.Shell.Board.Drawn.valid,
    `JFlat.Disk.Unbounded.Shell.retain,
    `JFlat.Disk.Unbounded.Shell.all,
    `JFlat.Disk.Unbounded.Shell.zero,
    `JFlat.Disk.Unbounded.Shell.none_gain,
    `JFlat.Disk.Unbounded.Shell.two,
    `JFlat.Disk.Unbounded.Shell.three,
    `JFlat.Disk.Unbounded.Shell.four,
    `JFlat.Disk.Unbounded.Shell.wings,
    `JFlat.Disk.Unbounded.Shell.last,
    `JFlat.Disk.Unbounded.Shell.Fresh,
    `JFlat.Disk.Unbounded.Shell.Move.full,
    `JFlat.Disk.Unbounded.Shell.Computes,
    `JFlat.Disk.Unbounded.Shell.Bigon.count,
    `JFlat.Disk.Unbounded.Shell.Triangle.count,
    `JFlat.Disk.Unbounded.Shell.loose,
    `JFlat.Disk.Unbounded.Shell.Square.count,
    `JFlat.Disk.Unbounded.Shell.Zip.count,
    `JFlat.Disk.Unbounded.Shell.Move.computes,
    `JFlat.Disk.Unbounded.rep_idem,
    `JFlat.Disk.Unbounded.used_edges,
    `JFlat.Disk.Unbounded.sector_ports,
    `JFlat.Disk.Unbounded.splice_labels,
    `JFlat.Disk.Unbounded.Step.survivors,
    `JFlat.Disk.Unbounded.Step.terminal,
    `JFlat.Disk.Unbounded.Shell.Fused,
    `JFlat.Disk.Unbounded.Shell.Proper.fused,
    `JFlat.Disk.Unbounded.Shell.arrange,
    `JFlat.Disk.Unbounded.Shell.edge,
    `JFlat.Disk.Unbounded.Shell.outside,
    `JFlat.Disk.Unbounded.Shell.push,
    `JFlat.Disk.Unbounded.Shell.Curves,
    `JFlat.Disk.Unbounded.Shell.Uses,
    `JFlat.Disk.Unbounded.Shell.Curves.part,
    `JFlat.Disk.Unbounded.Shell.Curves.arc,
    `JFlat.Disk.Unbounded.Shell.Curves.outside,
    `JFlat.Disk.Unbounded.Shell.Curves.push,
    `JFlat.Disk.Unbounded.Shell.Curves.add,
    `JFlat.Disk.Unbounded.Shell.show_push,
    `JFlat.Disk.Unbounded.Shell.tags,
    `JFlat.Disk.Unbounded.Shell.by_tags,
    `JFlat.Disk.Unbounded.Shell.by_curves,
    `JFlat.Disk.Unbounded.Shell.corners,
    `JFlat.Disk.Unbounded.Shell.Facial.touch,
    `JFlat.Disk.Unbounded.Shell.Facial.bigon,
    `JFlat.Disk.Unbounded.Shell.Facial.triangle,
    `JFlat.Disk.Unbounded.Shell.Facial.square,
    `JFlat.Disk.Unbounded.Shell.removeRim,
    `JFlat.Disk.Unbounded.Shell.remnant,
    `JFlat.Disk.Unbounded.Shell.face_spec,
    `JFlat.Disk.Unbounded.Shell.Curves.tail,
    `JFlat.Disk.Unbounded.Shell.Curves.head,
    `JFlat.Disk.Unbounded.Shell.pairs,
    `JFlat.Disk.Unbounded.Shell.Cut.facts,
    `JFlat.Disk.Unbounded.Shell.Features.available,
    `JFlat.Disk.Unbounded.Shell.Features.next,
    `JFlat.Disk.Unbounded.Shell.Features.last,
    `JFlat.Disk.Unbounded.Shell.relabel,
    `JFlat.Disk.Unbounded.Shell.cap_trace,
    `JFlat.Disk.Unbounded.Shell.no_nil,
    `JFlat.Disk.Unbounded.Shell.CellTree.nonempty,
    `JFlat.Disk.Unbounded.Shell.Move.nonempty,
    `JFlat.Disk.Unbounded.Shell.last_count,
    `JFlat.Disk.Unbounded.Shell.Uses.lift,
    `JFlat.Disk.Unbounded.Shell.MarkedBoard.lift,
    `JFlat.Disk.Unbounded.Shell.Cut.mark,
    `JFlat.Disk.Unbounded.Shell.Tape.core,
    `JFlat.Disk.Unbounded.Shell.Tape.levels,
    `JFlat.Disk.Unbounded.Shell.Tape.top,
    `JFlat.Disk.Unbounded.Shell.Tape.Fits,
    `JFlat.Disk.Unbounded.Shell.plain,
    `JFlat.Disk.Unbounded.Shell.Stamped.add,
    `JFlat.Disk.Unbounded.Shell.region,
    `JFlat.Disk.Unbounded.Shell.sub,
    `JFlat.Disk.Unbounded.Shell.domain_sub,
    `JFlat.Disk.Unbounded.Shell.region_sub,
    `JFlat.Disk.Unbounded.Shell.Run.integral,
    `JFlat.Disk.Unbounded.Shell.weight,
    `JFlat.Disk.Unbounded.Shell.Run.formula,
    `JFlat.Disk.Unbounded.Shell.Respects,
    `JFlat.Disk.Unbounded.Shell.Respects.merge,
    `JFlat.Disk.Unbounded.Shell.Aligned,
    `JFlat.Disk.Unbounded.Shell.Aligned.rim,
    `JFlat.Disk.Unbounded.Shell.single,
    `JFlat.Disk.Unbounded.Shell.one_class,
    `JFlat.Disk.Unbounded.Shell.rimAt,
    `JFlat.Disk.Unbounded.Shell.build_spatial,
    `JFlat.Disk.Unbounded.Shell.assemble,
    `JFlat.Disk.Unbounded.Shell.Realizes,
    `JFlat.Disk.Unbounded.Shell.realize,
    `JFlat.Disk.Unbounded.Shell.realization,
    `JFlat.Disk.Unbounded.Shell.Fill.ringSet,
    `JFlat.Disk.Unbounded.Shell.Fill.standard,
    `JFlat.Disk.Unbounded.Shell.Fill.Base,
    `JFlat.Disk.Unbounded.Shell.Fill.send,
    `JFlat.Disk.Unbounded.Shell.Fill.same,
    `JFlat.Disk.Unbounded.Shell.Fill.realize,
    `JFlat.Disk.Unbounded.Shell.Fill.chart,
    `JFlat.Disk.Unbounded.Shell.Fill.disk,
    `JFlat.Disk.Unbounded.Shell.Fill.radius,
    `JFlat.Disk.Unbounded.Shell.Fill.boundary,
    `JFlat.Disk.Unbounded.Shell.Theta.Xp,
    `JFlat.Disk.Unbounded.Shell.Theta.Xm,
    `JFlat.Disk.Unbounded.Shell.Theta.Yp,
    `JFlat.Disk.Unbounded.Shell.Theta.Ym,
    `JFlat.Disk.Unbounded.Shell.Theta.Zp,
    `JFlat.Disk.Unbounded.Shell.Theta.arc,
    `JFlat.Disk.Unbounded.Shell.Theta.panel,
    `JFlat.Disk.Unbounded.Shell.Theta.segment,
    `JFlat.Disk.Unbounded.Shell.Theta.bind,
    `JFlat.Disk.Unbounded.Shell.Theta.arc_tree,
    `JFlat.Disk.Unbounded.Shell.Theta.wire,
    `JFlat.Disk.Unbounded.Shell.Theta.panel_flat,
    `JFlat.Disk.Unbounded.Shell.Theta.side_y,
    `JFlat.Disk.Unbounded.Shell.Theta.side_z,
    `JFlat.Disk.Unbounded.Shell.Theta.below,
    `JFlat.Disk.Unbounded.Shell.Theta.meet,
    `JFlat.Disk.Unbounded.Shell.Theta.net,
    `JFlat.Disk.Unbounded.Shell.Theta.cap,
    `JFlat.Disk.Unbounded.Shell.Theta.drawing,
    `JFlat.Disk.Unbounded.Shell.Theta.complete,
    `JFlat.Disk.Unbounded.Shell.Theta.curves,
    `JFlat.Disk.Unbounded.Shell.Theta.uses,
    `JFlat.Disk.Unbounded.Shell.Theta.face,
    `JFlat.Disk.Unbounded.Shell.Theta.recipe,
    `JFlat.Disk.Unbounded.Shell.Theta.equator,
    `JFlat.Disk.Unbounded.Shell.Theta.unit,
    `JFlat.Disk.Unbounded.Shell.Theta.horizontal,
    `JFlat.Disk.Unbounded.Shell.Theta.draw,
    `JFlat.Disk.Unbounded.Shell.Theta.circle,
    `JFlat.Disk.Unbounded.Shell.Theta.board,
    `JFlat.Disk.Unbounded.Shell.Theta.terminal,
    `JFlat.Disk.Unbounded.Shell.Theta.filled,
    `JFlat.Disk.Unbounded.Shell.Theta.passes,
    `JFlat.Disk.Unbounded.Shell.Theta.count,
    `JFlat.Disk.Unbounded.Shell.Theta.paintable,
    `JFlat.Disk.Unbounded.Shell.Theta.spatial,
    `JFlat.Disk.Unbounded.Shell.chosen_wire,
    `JFlat.Disk.Unbounded.Shell.either_domain,
    `JFlat.Disk.Unbounded.Shell.sectionSet,
    `JFlat.Disk.Unbounded.Shell.tripleSet,
    `JFlat.Disk.Unbounded.Shell.regular,
    `JFlat.Disk.Unbounded.Shell.pair_cover,
    `JFlat.Disk.Unbounded.Shell.tripleSet_iff,
    `JFlat.Disk.Unbounded.Shell.unique_miss,
    `JFlat.Disk.Unbounded.Shell.Run.layers,
    `JFlat.Disk.Unbounded.Shell.Layers.uniform_miss,
    `JFlat.Disk.Unbounded.Shell.Layers.pigment,
    `JFlat.Disk.Unbounded.Shell.Layers.bounded,
    `JFlat.Disk.Unbounded.Shell.Layers.miss,
    `JFlat.Disk.Unbounded.Shell.Layers.near,
    `JFlat.Disk.Unbounded.Shell.Layers.bands_inside,
    `JFlat.Disk.Unbounded.Shell.Layers.from_components,
    `JFlat.Disk.Unbounded.Shell.Layers.band_eq,
    `JFlat.Disk.Unbounded.Shell.Layers.euler,
    `JFlat.Disk.Unbounded.Shell.Run.degree,
    `JFlat.Disk.Unbounded.Shell.Stamped.tail,
    `JFlat.Disk.Unbounded.Shell.Stamped.flat,
    `JFlat.Disk.Unbounded.Shell.Stamped.closed,
    `JFlat.Disk.Unbounded.Shell.labeled,
    `JFlat.Disk.Unbounded.Shell.locus,
    `JFlat.Disk.Unbounded.Shell.Stamped.source,
    `JFlat.Disk.Unbounded.Shell.patchAt,
    `JFlat.Disk.Unbounded.Shell.Stamped.point,
    `JFlat.Disk.Unbounded.Shell.Stamped.read,
    `JFlat.Disk.Unbounded.Shell.Aligned.locate,
    `JFlat.Disk.Unbounded.Shell.Chain.connected,
    `JFlat.Disk.Unbounded.Shell.site,
    `JFlat.Disk.Unbounded.Shell.endsAt,
    `JFlat.Disk.Unbounded.Shell.footprint,
    `JFlat.Disk.Unbounded.Shell.on_track,
    `JFlat.Disk.Unbounded.Shell.first_track,
    `JFlat.Disk.Unbounded.Shell.foot_iff,
    `JFlat.Disk.Unbounded.Shell.Links.connected,
    `JFlat.Disk.Unbounded.Shell.Stamped.relative,
    `JFlat.Disk.Unbounded.Shell.Links.cover,
    `JFlat.Disk.Unbounded.Shell.Links.at_label,
    `JFlat.Disk.Unbounded.Shell.Adjacent,
    `JFlat.Disk.Unbounded.Shell.pigment_on_ridge,
    `JFlat.Disk.Unbounded.Shell.Links.at_site,
    `JFlat.Disk.Unbounded.Shell.Links.reads,
    `JFlat.Disk.Unbounded.Shell.Links.unique,
    `JFlat.Disk.Unbounded.Shell.Links.valid,
    `JFlat.Disk.Unbounded.Shell.Links.bounded,
    `JFlat.Disk.Unbounded.Shell.Links.near,
    `JFlat.Disk.Unbounded.Shell.openPart,
    `JFlat.Disk.Unbounded.Shell.Legal,
    `JFlat.Disk.Unbounded.Shell.make,
    `JFlat.Disk.Unbounded.Shell.Realization.cover,
    `JFlat.Disk.Unbounded.Shell.Realization.top_label,
    `JFlat.Disk.Unbounded.Shell.Realization.agrees,
    `JFlat.Disk.Unbounded.Shell.Realization.identify,
    `JFlat.Disk.Unbounded.Shell.Realization.extension,
    `JFlat.Disk.Unbounded.Shell.Realization.finite,
    `JFlat.Disk.Unbounded.Shell.Realization.inside,
    `JFlat.Disk.Unbounded.Shell.Realization.retained,
    `JFlat.Disk.Unbounded.Shell.Realization.seams_eq,
    `JFlat.Disk.Unbounded.Shell.Realization.euler,
    `JFlat.Disk.Unbounded.Shell.Realization.degree,
    `JFlat.Disk.Unbounded.Shell.Realization.collar,
    `JFlat.Disk.Unbounded.Shell.Realization.fresh,
    `JFlat.Disk.Unbounded.Shell.expand,
    `JFlat.Disk.Unbounded.Shell.expand_sub,
    `JFlat.Disk.Unbounded.Shell.expand_length,
    `JFlat.Disk.Unbounded.Shell.expand_weight,
    `JFlat.Disk.Unbounded.Shell.dotList,
    `JFlat.Disk.Unbounded.Shell.dot_support,
    `JFlat.Disk.Unbounded.Shell.Realization.place,
    `JFlat.Disk.Unbounded.Shell.evaluate,
    `JFlat.Disk.Unbounded.Shell.Realization.colors,
    `JFlat.Disk.Unbounded.Shell.Realization.value,
    `JFlat.Disk.Unbounded.Shell.Realization.sum,
    `JFlat.Disk.Unbounded.Shell.geometric_result,
    `JFlat.Disk.Unbounded.Shell.Theta.tips,
    `JFlat.Disk.Unbounded.Shell.Theta.spine,
    `JFlat.Disk.Unbounded.Shell.Theta.firstWall,
    `JFlat.Disk.Unbounded.Shell.Theta.secondWall,
    `JFlat.Disk.Unbounded.Shell.Theta.thirdWall,
    `JFlat.Disk.Unbounded.Shell.Theta.tips_in,
    `JFlat.Disk.Unbounded.Shell.Theta.at_peak,
    `JFlat.Disk.Unbounded.Shell.Theta.spine_graph,
    `JFlat.Disk.Unbounded.Shell.Theta.contains,
    `JFlat.Disk.Unbounded.Shell.Theta.included,
    `JFlat.Disk.Unbounded.Shell.Theta.spine_bound,
    `JFlat.Disk.Unbounded.Shell.Theta.arc_param,
    `JFlat.Disk.Unbounded.Shell.Theta.first_properties,
    `JFlat.Disk.Unbounded.Shell.Theta.second_properties,
    `JFlat.Disk.Unbounded.Shell.Theta.lower_properties,
    `JFlat.Disk.Unbounded.Shell.Theta.core_properties,
    `JFlat.Disk.Unbounded.Shell.Theta.Tile.weld,
    `JFlat.Disk.Unbounded.Shell.Theta.tile,
    `JFlat.Disk.Unbounded.Shell.Theta.radial_mix,
    `JFlat.Disk.Unbounded.Shell.Theta.positive,
    `JFlat.Disk.Unbounded.Shell.Theta.negative,
    `JFlat.Disk.Unbounded.Shell.Theta.endpt,
    `JFlat.Disk.Unbounded.Shell.Theta.radial_in,
    `JFlat.Disk.Unbounded.Shell.Theta.radial_at,
    `JFlat.Disk.Unbounded.Shell.Theta.not_y,
    `JFlat.Disk.Unbounded.Shell.Theta.not_z,
    `JFlat.Disk.Unbounded.Shell.Theta.not_m,
    `JFlat.Disk.Unbounded.Shell.Theta.first_tile,
    `JFlat.Disk.Unbounded.Shell.Theta.second_tile,
    `JFlat.Disk.Unbounded.Shell.Theta.estimate,
    `JFlat.Disk.Unbounded.Shell.Theta.at_axis,
    `JFlat.Disk.Unbounded.Shell.Theta.clear,
    `JFlat.Disk.Unbounded.Shell.Theta.cap_tile,
    `JFlat.Disk.Unbounded.Shell.Theta.third_tile,
    `JFlat.Disk.Unbounded.Shell.Theta.pairs_away,
    `JFlat.Disk.Unbounded.Shell.Theta.stack,
    `JFlat.Disk.Unbounded.Shell.Theta.initial,
    `JFlat.Disk.Unbounded.Shell.Theta.parts,
    `JFlat.Disk.Unbounded.Shell.Theta.realization,
    `JFlat.Disk.Unbounded.Shell.Theta.cases_label,
    `JFlat.Disk.Unbounded.Shell.Theta.regular_patches,
    `JFlat.Disk.Unbounded.Shell.Theta.marked,
    `JFlat.Disk.Unbounded.Shell.Theta.separate,
    `JFlat.Disk.Unbounded.Shell.Theta.seams,
    `JFlat.Disk.Unbounded.Shell.Theta.faces,
    `JFlat.Disk.Unbounded.Shell.Theta.spatial_sum,
    `JFlat.PL.Exterior.Edge,
    `JFlat.PL.Exterior.Drawing,
    `JFlat.PL.Exterior.ends,
    `JFlat.PL.Exterior.along,
    `JFlat.PL.Exterior.span,
    `JFlat.PL.Exterior.middle,
    `JFlat.PL.Exterior.trace,
    `JFlat.PL.Exterior.vertices,
    `JFlat.PL.Exterior.tube,
    `JFlat.PL.Exterior.param,
    `JFlat.PL.Exterior.Embedded.restrict,
    `JFlat.PL.Exterior.start,
    `JFlat.PL.Exterior.finish,
    `JFlat.PL.Exterior.along_inj,
    `JFlat.PL.Exterior.endpoint,
    `JFlat.PL.Exterior.middle_eq,
    `JFlat.PL.Exterior.vertex_mem,
    `JFlat.PL.Exterior.trace_insert,
    `JFlat.PL.Exterior.trace_empty,
    `JFlat.PL.Exterior.trace_polygonal,
    `JFlat.PL.Exterior.trace_compact,
    `JFlat.PL.Exterior.at_level,
    `JFlat.PL.Exterior.fiber,
    `JFlat.PL.Exterior.cut,
    `JFlat.PL.Exterior.tube_union,
    `JFlat.PL.Exterior.tube_inter,
    `JFlat.PL.Exterior.tube_empty,
    `JFlat.PL.Exterior.strips,
    `JFlat.PL.Exterior.Embedded.contact,
    `JFlat.PL.Exterior.tube_polyhedral,
    `JFlat.PL.Exterior.param_cont,
    `JFlat.PL.Exterior.param_inj,
    `JFlat.PL.Exterior.param_image,
    `JFlat.PL.Exterior.connected_middle,
    `JFlat.PL.Exterior.connected_open,
    `JFlat.PL.Exterior.surface_range,
    `JFlat.PL.Exterior.surface,
    `JFlat.PL.Exterior.surface_spec,
    `JFlat.PL.Exterior.band,
    `JFlat.PL.Exterior.strip_block,
    `JFlat.PL.Exterior.strip_one,
    `JFlat.PL.Exterior.strip_closure,
    `JFlat.PL.Exterior.covered,
    `JFlat.PL.Exterior.column_one,
    `JFlat.PL.Exterior.columns,
    `JFlat.PL.Exterior.Embedded.cut_old,
    `JFlat.PL.Exterior.Embedded.measure,
    `JFlat.PL.Exterior.incident,
    `JFlat.PL.Exterior.keep,
    `JFlat.PL.Exterior.ports,
    `JFlat.PL.Exterior.tips,
    `JFlat.PL.Exterior.vertices_mono,
    `JFlat.PL.Exterior.incident_nonempty,
    `JFlat.PL.Exterior.Embedded.valences,
    `JFlat.PL.Exterior.Embedded.circles,
    `JFlat.PL.Exterior.keep_incident,
    `JFlat.PL.Exterior.Fan.count,
    `JFlat.PL.Exterior.Tait.count,
    `JFlat.PL.Exterior.Embedded.kept,
    `JFlat.PL.Exterior.Embedded.tip_count,
    `JFlat.PL.Exterior.Embedded.clipped,
    `JFlat.PL.Exterior.Embedded.closed_colors,
    `JFlat.PL.Exterior.regular,
    `JFlat.PL.Exterior.page,
    `JFlat.PL.Exterior.Reads,
    `JFlat.PL.Exterior.tube_closed,
    `JFlat.PL.Exterior.Embedded.no_vertex,
    `JFlat.PL.Exterior.Embedded.middle_page,
    `JFlat.PL.Exterior.Embedded.connected_page,
    `JFlat.PL.Exterior.Embedded.page_closure,
    `JFlat.PL.Exterior.Embedded.same_page,
    `JFlat.PL.Exterior.joint,
    `JFlat.PL.Exterior.Facets,
    `JFlat.PL.Exterior.name,
    `JFlat.PL.Exterior.Embedded.same_name,
    `JFlat.PL.Exterior.region,
    `JFlat.PL.Exterior.region_closed,
    `JFlat.PL.Exterior.Embedded.in_region,
    `JFlat.PL.Exterior.Embedded.same_class,
    `JFlat.PL.Exterior.Embedded.node,
    `JFlat.PL.Exterior.Embedded.node_at,
    `JFlat.PL.Exterior.Embedded.joint_nodes,
    `JFlat.PL.Exterior.Embedded.components,
    `JFlat.PL.Exterior.Embedded.components_at,
    `JFlat.PL.Exterior.Embedded.finite,
    `JFlat.PL.Exterior.Embedded.crosses,
    `JFlat.PL.Exterior.Fan.same,
    `JFlat.PL.Exterior.Tait.tint,
    `JFlat.PL.Exterior.colored,
    `JFlat.PL.Exterior.mem_colored,
    `JFlat.PL.Exterior.colored_keep,
    `JFlat.PL.Exterior.Embedded.same_color,
    `JFlat.PL.Exterior.Embedded.coloring,
    `JFlat.PL.Exterior.Reads.range,
    `JFlat.PL.Exterior.Embedded.closure_colors,
    `JFlat.PL.Exterior.Embedded.component_union,
    `JFlat.PL.Exterior.Fan.surjective,
    `JFlat.PL.Exterior.Embedded.singular_colors,
    `JFlat.PL.Exterior.Embedded.retained,
    `JFlat.PL.Exterior.Proper,
    `JFlat.PL.Exterior.Trivalent,
    `JFlat.PL.Exterior.Embedded.at_vertex,
    `JFlat.PL.Exterior.Embedded.tait_iff,
    `JFlat.PL.Exterior.Embedded.read,
    `JFlat.PL.Exterior.Embedded.reads,
    `JFlat.PL.Exterior.Assignments,
    `JFlat.PL.Exterior.Reads.unique,
    `JFlat.PL.Exterior.Embedded.assignments,
    `JFlat.PL.Exterior.Embedded.port_cut,
    `JFlat.PL.Exterior.Embedded.core_contact,
    `JFlat.PL.Exterior.Embedded.attach,
    `JFlat.Disk.Unbounded.Shell.DensePiece,
    `JFlat.Disk.Unbounded.Shell.strip,
    `JFlat.Disk.Unbounded.Shell.DensePiece.striped,
    `JFlat.Disk.Unbounded.Shell.DensePiece.slice,
    `JFlat.Disk.Unbounded.Shell.Splits,
    `JFlat.Disk.Unbounded.Shell.Splits.mono,
    `JFlat.Disk.Unbounded.Shell.DensePiece.side,
    `JFlat.Disk.Unbounded.Shell.wire_level,
    `JFlat.Disk.Unbounded.Shell.wire_rays,
    `JFlat.Disk.Unbounded.Shell.opposite,
    `JFlat.Disk.Unbounded.Shell.Respects.opposite,
    `JFlat.Disk.Unbounded.Shell.Respects.head,
    `JFlat.Disk.Unbounded.Shell.Respects.tail,
    `JFlat.Disk.Unbounded.Shell.Respects.add,
    `JFlat.Disk.Unbounded.Shell.show_join,
    `JFlat.Disk.Unbounded.Shell.seen_iff,
    `JFlat.Disk.Unbounded.Shell.MeetsOff,
    `JFlat.Disk.Unbounded.Shell.Separated,
    `JFlat.Disk.Unbounded.Shell.Triple,
    `JFlat.Disk.Unbounded.Shell.Strands,
    `JFlat.Disk.Unbounded.Shell.Strands.sphere,
    `JFlat.Disk.Unbounded.Shell.Strands.sep,
    `JFlat.Disk.Unbounded.Shell.waist]

@[noinline] private def independentGroup7 : Array Name := #[
    `JFlat.Disk.Unbounded.Shell.Contacts,
    `JFlat.Disk.Unbounded.Shell.Mosaic,
    `JFlat.Disk.Unbounded.Shell.same_at,
    `JFlat.Disk.Unbounded.Shell.Sides,
    `JFlat.Disk.Unbounded.Shell.Sides.edge_left,
    `JFlat.Disk.Unbounded.Shell.Sides.edge_right,
    `JFlat.Disk.Unbounded.Shell.Contacts.lock,
    `JFlat.Disk.Unbounded.Shell.below,
    `JFlat.Disk.Unbounded.Shell.Always,
    `JFlat.Disk.Unbounded.Shell.Division,
    `JFlat.Disk.Unbounded.Shell.total,
    `JFlat.Disk.Unbounded.Shell.respects_color,
    `JFlat.Disk.Unbounded.Shell.cone_piece,
    `JFlat.Disk.Unbounded.Shell.TraceLabels,
    `JFlat.Disk.Unbounded.Shell.TraceLabels.bottom,
    `JFlat.Disk.Unbounded.Shell.Strands.track,
    `JFlat.Disk.Unbounded.Shell.single_cap,
    `JFlat.Disk.Unbounded.Shell.branch,
    `JFlat.Disk.Unbounded.Shell.addLevel,
    `JFlat.Disk.Unbounded.Shell.Growth,
    `JFlat.Disk.Unbounded.Shell.level_iff,
    `JFlat.Disk.Unbounded.Shell.Sheet.at_top,
    `JFlat.Disk.Unbounded.Shell.Sheet.level_in,
    `JFlat.Disk.Unbounded.Shell.Growth.facts,
    `JFlat.Disk.Unbounded.Shell.Growth.panels,
    `JFlat.Disk.Unbounded.Shell.Growth.fused,
    `JFlat.Disk.Unbounded.Shell.Growth.attach_eq,
    `JFlat.Disk.Unbounded.Shell.Growth.surface,
    `JFlat.Disk.Unbounded.Shell.Growth.lower_sheet,
    `JFlat.Disk.Unbounded.Shell.Growth.waist_unit,
    `JFlat.Disk.Unbounded.Shell.Growth.middle,
    `JFlat.Disk.Unbounded.Shell.Growth.outer_side,
    `JFlat.Disk.Unbounded.Shell.Growth.inner_side,
    `JFlat.Disk.Unbounded.Shell.Growth.rim_in,
    `JFlat.Disk.Unbounded.Shell.Growth.branch_inner,
    `JFlat.Disk.Unbounded.Shell.Growth.branch_mid,
    `JFlat.Disk.Unbounded.Shell.Growth.branch_outer,
    `JFlat.Disk.Unbounded.Shell.Growth.apart,
    `JFlat.Disk.Unbounded.Shell.Growth.inside,
    `JFlat.Disk.Unbounded.Shell.Growth.pigment,
    `JFlat.Disk.Unbounded.Shell.Growth.tricolor,
    `JFlat.Disk.Unbounded.Shell.Growth.tail_sub,
    `JFlat.Disk.Unbounded.Shell.Growth.panel_sub,
    `JFlat.Disk.Unbounded.Shell.Growth.strip_sub,
    `JFlat.Disk.Unbounded.Shell.Growth.split_mid,
    `JFlat.Disk.Unbounded.Shell.Growth.each_sweep,
    `JFlat.Disk.Unbounded.Shell.Growth.sections,
    `JFlat.Disk.Unbounded.Shell.Growth.divide,
    `JFlat.Disk.Unbounded.Shell.Growth.division,
    `JFlat.Disk.Unbounded.Shell.Route,
    `JFlat.Disk.Unbounded.Shell.StackProof,
    `JFlat.Disk.Unbounded.Shell.StackProof.last,
    `JFlat.Disk.Unbounded.Shell.StackProof.above,
    `JFlat.Disk.Unbounded.Shell.Route.stack,
    `JFlat.Disk.Unbounded.Shell.shade,
    `JFlat.Disk.Unbounded.Shell.shade_val,
    `JFlat.Disk.Unbounded.Shell.shade_ok,
    `JFlat.Disk.Unbounded.Shell.Respects.transport,
    `JFlat.Disk.Unbounded.Shell.regularPatch,
    `JFlat.Disk.Unbounded.Shell.StackProof.visible,
    `JFlat.Disk.Unbounded.Shell.StackProof.rim_class,
    `JFlat.Disk.Unbounded.Shell.StackProof.inhabited,
    `JFlat.Disk.Unbounded.Shell.StackProof.pigment_eq,
    `JFlat.Disk.Unbounded.Shell.StackProof.location,
    `JFlat.Disk.Unbounded.Shell.StackProof.locate,
    `JFlat.Disk.Unbounded.Shell.StackProof.dense,
    `JFlat.Disk.Unbounded.Shell.StackProof.connected,
    `JFlat.Disk.Unbounded.Shell.StackProof.cover,
    `JFlat.Disk.Unbounded.Shell.StackProof.node,
    `JFlat.Disk.Unbounded.Shell.StackProof.read,
    `JFlat.Disk.Unbounded.Shell.StackProof.passing,
    `JFlat.Disk.Unbounded.Shell.StackProof.agrees,
    `JFlat.Disk.Unbounded.Shell.StackProof.top_label,
    `JFlat.Disk.Unbounded.Shell.StackProof.identify,
    `JFlat.Disk.Unbounded.Shell.StackProof.extension,
    `JFlat.Disk.Unbounded.Shell.StackProof.finite,
    `JFlat.Disk.Unbounded.Shell.StackProof.retained,
    `JFlat.Disk.Unbounded.Shell.StackProof.seams_eq,
    `JFlat.Disk.Unbounded.Shell.StackProof.euler,
    `JFlat.Disk.Unbounded.Shell.StackProof.degree,
    `JFlat.Disk.Unbounded.Shell.StackProof.fresh,
    `JFlat.Disk.Unbounded.Shell.StackProof.place,
    `JFlat.Disk.Unbounded.Shell.StackProof.colors,
    `JFlat.Disk.Unbounded.Shell.StackProof.value,
    `JFlat.Disk.Unbounded.Shell.StackProof.sum,
    `JFlat.Disk.Unbounded.Shell.Route.geometric,
    `JFlat.Disk.Unbounded.Shell.rails,
    `JFlat.Disk.Unbounded.Shell.lidLabel,
    `JFlat.Disk.Unbounded.Shell.railing,
    `JFlat.Disk.Unbounded.Shell.edge_in,
    `JFlat.Disk.Unbounded.Shell.edge_join,
    `JFlat.Disk.Unbounded.Shell.untouched,
    `JFlat.Disk.Unbounded.Shell.after_push,
    `JFlat.Disk.Unbounded.Shell.DensePiece.enlarge,
    `JFlat.Disk.Unbounded.Shell.points_wire,
    `JFlat.Disk.Unbounded.Shell.planarBoard,
    `JFlat.Disk.Unbounded.Shell.PolygonData,
    `JFlat.Disk.Unbounded.Shell.polygon_data,
    `JFlat.Disk.Unbounded.Shell.Drawing,
    `JFlat.Disk.Unbounded.Shell.Drawing.strands,
    `JFlat.Disk.Unbounded.Shell.FaceDisk,
    `JFlat.Disk.Unbounded.Shell.corner_labels,
    `JFlat.Disk.Unbounded.Shell.FaceDisk.facial,
    `JFlat.Disk.Unbounded.Shell.rail_in,
    `JFlat.Disk.Unbounded.Shell.rail_clear,
    `JFlat.Disk.Unbounded.Shell.rail_follow,
    `JFlat.Disk.Unbounded.Shell.rep_safe,
    `JFlat.Disk.Unbounded.Shell.FaceDisk.contacts,
    `JFlat.Disk.Unbounded.Shell.waist_face,
    `JFlat.Disk.Unbounded.Shell.FaceDisk.separated,
    `JFlat.Disk.Unbounded.Shell.rail_triple,
    `JFlat.Disk.Unbounded.Shell.FaceDisk.mosaic,
    `JFlat.Disk.Unbounded.Shell.Unlooped,
    `JFlat.Disk.Unbounded.Shell.cut_retains,
    `JFlat.Disk.Unbounded.Shell.Mosaic.transfer,
    `JFlat.Disk.Unbounded.Shell.stubs,
    `JFlat.Disk.Unbounded.Shell.Eye,
    `JFlat.Disk.Unbounded.Shell.old_edge,
    `JFlat.Disk.Unbounded.Shell.stub_core,
    `JFlat.Disk.Unbounded.Shell.Eye.cut,
    `JFlat.Disk.Unbounded.Shell.Eye.stub,
    `JFlat.Disk.Unbounded.Shell.Eye.contact_data,
    `JFlat.Disk.Unbounded.Shell.Eye.trace,
    `JFlat.Disk.Unbounded.Shell.Eye.left_match,
    `JFlat.Disk.Unbounded.Shell.Eye.right_match,
    `JFlat.Disk.Unbounded.Shell.Eye.separate,
    `JFlat.Disk.Unbounded.Shell.Eye.mosaic,
    `JFlat.Disk.Unbounded.Shell.openFace,
    `JFlat.Disk.Unbounded.Shell.EmptySector,
    `JFlat.Disk.Unbounded.Shell.EmptySector.disk,
    `JFlat.Disk.Unbounded.Shell.Window,
    `JFlat.Disk.Unbounded.Shell.Window.sheet,
    `JFlat.Disk.Unbounded.Shell.DiagramPath,
    `JFlat.Disk.Unbounded.Shell.DiagramPath.start,
    `JFlat.Disk.Unbounded.Shell.DiagramPath.route,
    `JFlat.Disk.Unbounded.Shell.DiagramPath.realize,
    `JFlat.Disk.Unbounded.Shell.Joint.coneAt,
    `JFlat.Disk.Unbounded.Shell.Joint.test,
    `JFlat.Disk.Unbounded.Shell.Joint.scale,
    `JFlat.Disk.Unbounded.Shell.Joint.short,
    `JFlat.Disk.Unbounded.Shell.Joint.cone_union,
    `JFlat.Disk.Unbounded.Shell.Joint.Moves,
    `JFlat.Disk.Unbounded.Shell.Joint.Moves.stays,
    `JFlat.Disk.Unbounded.Shell.Joint.radialLift,
    `JFlat.Disk.Unbounded.Shell.Joint.project_line,
    `JFlat.Disk.Unbounded.Shell.Joint.lift_in,
    `JFlat.Disk.Unbounded.Shell.Joint.lift_out,
    `JFlat.Disk.Unbounded.Shell.Joint.lift,
    `JFlat.Disk.Unbounded.Shell.Joint.rate,
    `JFlat.Disk.Unbounded.Shell.Joint.speed,
    `JFlat.Disk.Unbounded.Shell.Joint.rate_cont,
    `JFlat.Disk.Unbounded.Shell.Joint.speed_cont,
    `JFlat.Disk.Unbounded.Shell.Joint.rate_shift,
    `JFlat.Disk.Unbounded.Shell.Joint.rate_scale,
    `JFlat.Disk.Unbounded.Shell.Joint.speed_scale,
    `JFlat.Disk.Unbounded.Shell.Joint.speed_shift,
    `JFlat.Disk.Unbounded.Shell.Joint.short_abs,
    `JFlat.Disk.Unbounded.Shell.Joint.velocity,
    `JFlat.Disk.Unbounded.Shell.Joint.stopped,
    `JFlat.Disk.Unbounded.Shell.Joint.Axis,
    `JFlat.Disk.Unbounded.Shell.Joint.encode,
    `JFlat.Disk.Unbounded.Shell.Joint.decode,
    `JFlat.Disk.Unbounded.Shell.Joint.encode_cont,
    `JFlat.Disk.Unbounded.Shell.Joint.decode_cont,
    `JFlat.Disk.Unbounded.Shell.Joint.encode_decode,
    `JFlat.Disk.Unbounded.Shell.Joint.decode_encode,
    `JFlat.Disk.Unbounded.Shell.Joint.decode_scale,
    `JFlat.Disk.Unbounded.Shell.Joint.floorStar,
    `JFlat.Disk.Unbounded.Shell.Joint.unstack,
    `JFlat.Disk.Unbounded.Shell.Joint.floor_zero,
    `JFlat.Disk.Unbounded.Shell.Joint.recover_axis,
    `JFlat.Disk.Unbounded.Shell.Joint.chart,
    `JFlat.Disk.Unbounded.Shell.Joint.same_near,
    `JFlat.Disk.Unbounded.Shell.Joint.wires_sweep,
    `JFlat.Disk.Unbounded.Shell.Joint.cut_near,
    `JFlat.Disk.Unbounded.Shell.Joint.skin,
    `JFlat.Disk.Unbounded.Shell.Joint.continuous_size,
    `JFlat.Disk.Unbounded.Shell.Joint.joint_formula,
    `JFlat.Disk.Unbounded.Shell.Joint.joint_chart,
    `JFlat.Disk.Unbounded.Shell.Joint.below_chart,
    `JFlat.Disk.Unbounded.Shell.Joint.interior,
    `JFlat.Disk.Unbounded.Shell.Joint.Site,
    `JFlat.Disk.Unbounded.Shell.Joint.Star,
    `JFlat.Disk.Unbounded.Shell.Joint.Site.star,
    `JFlat.Disk.Unbounded.Shell.Joint.Star.graph,
    `JFlat.Disk.Unbounded.Shell.Joint.Site.kind,
    `JFlat.Disk.Unbounded.Shell.Joint.Site.graph,
    `JFlat.Disk.Unbounded.Shell.Joint.Site.vertex_iff,
    `JFlat.Disk.Unbounded.Shell.Joint.spoke,
    `JFlat.Disk.Unbounded.Shell.Joint.axis,
    `JFlat.Disk.Unbounded.Shell.Joint.legs,
    `JFlat.Disk.Unbounded.Shell.Joint.angles,
    `JFlat.Disk.Unbounded.Shell.Joint.wedges,
    `JFlat.Disk.Unbounded.Shell.Joint.wedges_join,
    `JFlat.Disk.Unbounded.Shell.Joint.inward,
    `JFlat.Disk.Unbounded.Shell.Joint.outward,
    `JFlat.Disk.Unbounded.Shell.Joint.horizontal,
    `JFlat.Disk.Unbounded.Shell.Joint.Site.bounded,
    `JFlat.Disk.Unbounded.Shell.Joint.Site.trace,
    `JFlat.Disk.Unbounded.Shell.Joint.localRows,
    `JFlat.Disk.Unbounded.Shell.Joint.Rows,
    `JFlat.Disk.Unbounded.Shell.Joint.Rows.apply,
    `JFlat.Disk.Unbounded.Shell.Joint.Rows.undo,
    `JFlat.Disk.Unbounded.Shell.Joint.Rows.inverse,
    `JFlat.Disk.Unbounded.Shell.Joint.Rows.image,
    `JFlat.Disk.Unbounded.Shell.Joint.Rows.onto,
    `JFlat.Disk.Unbounded.Shell.Joint.Rows.chart,
    `JFlat.Disk.Unbounded.Shell.Joint.OrdinaryAt,
    `JFlat.Disk.Unbounded.Shell.Joint.cone_near,
    `JFlat.Disk.Unbounded.Shell.Joint.RowsAt,
    `JFlat.Disk.Unbounded.Shell.Joint.Upright,
    `JFlat.Disk.Unbounded.Shell.Joint.decode_zero,
    `JFlat.Disk.Unbounded.Shell.Joint.Rows.apply_zero,
    `JFlat.Disk.Unbounded.Shell.Joint.joint_ordinary,
    `JFlat.Disk.Unbounded.Shell.Joint.upright,
    `JFlat.Disk.Unbounded.Shell.Joint.wall_ordinary,
    `JFlat.Disk.Unbounded.Shell.Joint.OrdinaryAt.move,
    `JFlat.Disk.Unbounded.Shell.Joint.Sectioned,
    `JFlat.Disk.Unbounded.Shell.Joint.Sectioned.top,
    `JFlat.Disk.Unbounded.Shell.Joint.Sectioned.height,
    `JFlat.Disk.Unbounded.Shell.Joint.Sectioned.edge,
    `JFlat.Disk.Unbounded.Shell.Joint.Sectioned.wall,
    `JFlat.Disk.Unbounded.Shell.Joint.Sectioned.layer,
    `JFlat.Disk.Unbounded.Shell.Joint.Sectioned.center,
    `JFlat.Disk.Unbounded.Shell.Joint.Charted,
    `JFlat.Disk.Unbounded.Shell.Joint.all_points,
    `JFlat.Disk.Unbounded.Shell.Joint.ridges,
    `JFlat.Disk.Unbounded.Shell.Joint.initial_core,
    `JFlat.Disk.Unbounded.Shell.Joint.local_cut,
    `JFlat.Disk.Unbounded.Shell.Joint.PanelRows,
    `JFlat.Disk.Unbounded.Shell.Joint.RingRows,
    `JFlat.Disk.Unbounded.Shell.Joint.Framed,
    `JFlat.Disk.Unbounded.Shell.Joint.Framed.path,
    `JFlat.Disk.Unbounded.Shell.Joint.Framed.stack,
    `JFlat.Disk.Unbounded.Shell.Rotation.flags,
    `JFlat.Disk.Unbounded.Shell.Rotation.arrivals,
    `JFlat.Disk.Unbounded.Shell.Rotation.cross,
    `JFlat.Disk.Unbounded.Shell.Rotation.next,
    `JFlat.Disk.Unbounded.Shell.Rotation.turn_flags,
    `JFlat.Disk.Unbounded.Shell.Rotation.same_flags,
    `JFlat.Disk.Unbounded.Shell.Rotation.no_flags,
    `JFlat.Disk.Unbounded.Shell.Rotation.rim_flags,
    `JFlat.Disk.Unbounded.Shell.Rotation.follow,
    `JFlat.Disk.Unbounded.Shell.Rotation.consecutive,
    `JFlat.Disk.Unbounded.Shell.Rotation.Circuit,
    `JFlat.Disk.Unbounded.Shell.Rotation.corners_list,
    `JFlat.Disk.Unbounded.Shell.Rotation.distinct_vertices,
    `JFlat.Disk.Unbounded.Shell.Rotation.trace_port,
    `JFlat.Disk.Unbounded.Shell.Rotation.face_circuit,
    `JFlat.Disk.Unbounded.Shell.Rotation.Travels,
    `JFlat.Disk.Unbounded.Shell.Rotation.Circuit.step,
    `JFlat.Disk.Unbounded.Shell.Rotation.Circuit.orbit,
    `JFlat.Disk.Unbounded.Shell.Rotation.Circuit.first,
    `JFlat.Disk.Unbounded.Shell.Rotation.occurs,
    `JFlat.Disk.Unbounded.Shell.Rotation.Side,
    `JFlat.Disk.Unbounded.Shell.Rotation.Atlas,
    `JFlat.Disk.Unbounded.Shell.Rotation.Atlas.find,
    `JFlat.Disk.Unbounded.Shell.Rotation.Atlas.polygon,
    `JFlat.Disk.Unbounded.Shell.Joint.Neighborhood,
    `JFlat.Disk.Unbounded.Shell.Joint.Neighborhood.forward,
    `JFlat.Disk.Unbounded.Shell.Joint.Neighborhood.push,
    `JFlat.Disk.Unbounded.Shell.Joint.translate_near,
    `JFlat.Disk.Unbounded.Shell.Joint.StandardPoint,
    `JFlat.Disk.Unbounded.Shell.Joint.OrdinaryAt.standard,
    `JFlat.Disk.Unbounded.Shell.Joint.StandardPoint.forward,
    `JFlat.Disk.Unbounded.Shell.Joint.Sectioned.standard,
    `JFlat.Disk.Unbounded.Shell.Joint.productBand,
    `JFlat.Disk.Unbounded.Shell.Joint.Sectioned.extend,
    `JFlat.Disk.Unbounded.Shell.Joint.Sectioned.longer,
    `JFlat.Disk.Unbounded.Shell.Boundary.solid,
    `JFlat.Disk.Unbounded.Shell.Boundary.compact_solid,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.u,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.v,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.d,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.cap,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.D,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.F,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.map,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.bound,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.positive,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.bounds,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.top,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.cont,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.inj,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.embedding,
    `JFlat.Disk.Unbounded.Shell.Boundary.avoid,
    `JFlat.Disk.Unbounded.Shell.Boundary.scale_wires,
    `JFlat.Disk.Unbounded.Shell.Boundary.Splits,
    `JFlat.Disk.Unbounded.Shell.Boundary.Branch,
    `JFlat.Disk.Unbounded.Shell.Boundary.Branch.constant,
    `JFlat.Disk.Unbounded.Shell.Boundary.Branch.minus,
    `JFlat.Disk.Unbounded.Shell.Boundary.Branch.add,
    `JFlat.Disk.Unbounded.Shell.Boundary.Branch.absolute,
    `JFlat.Disk.Unbounded.Shell.Boundary.Branch.localize,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.horizontal,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.branches,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.charts,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.poly,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.wires,
    `JFlat.Disk.Unbounded.Shell.Boundary.polygon,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.diagram,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.collared,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.below,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.collar_points,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.positive_height,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.sub,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.iff_top,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.polygonal,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.plane_inj,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.plane_embedding,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.roof,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.product,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.surface,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.carrier,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.band,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.straight,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.poly,
    `JFlat.Disk.Unbounded.Shell.Boundary.radius,
    `JFlat.Disk.Unbounded.Shell.Boundary.rim,
    `JFlat.Disk.Unbounded.Shell.Boundary.choose,
    `JFlat.Disk.Unbounded.Shell.Boundary.rim_sub,
    `JFlat.Disk.Unbounded.Shell.Boundary.prepare,
    `JFlat.Disk.Unbounded.Shell.Boundary.transfer,
    `JFlat.Disk.Unbounded.Shell.Boundary.labels,
    `JFlat.Disk.Unbounded.Shell.Boundary.planar_half,
    `JFlat.Disk.Unbounded.Shell.Boundary.affine_cont,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.Preserves,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.block,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.preserve,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.collar_euler,
    `JFlat.Disk.Unbounded.Shell.Boundary.section_count,
    `JFlat.Disk.Unbounded.Shell.Boundary.colored_half,
    `JFlat.Disk.Unbounded.Shell.Boundary.collared_degree,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.grow,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.distance,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.scaled,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.radius_pos,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.along,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.common,
    `JFlat.Disk.Unbounded.Shell.Boundary.mirror,
    `JFlat.Disk.Unbounded.Shell.Boundary.joint,
    `JFlat.Disk.Unbounded.Shell.Boundary.lid,
    `JFlat.Disk.Unbounded.Shell.Boundary.mirror_poly,
    `JFlat.Disk.Unbounded.Shell.Boundary.mirror_euler,
    `JFlat.Disk.Unbounded.Shell.Boundary.Joined,
    `JFlat.Disk.Unbounded.Shell.Boundary.Joined.euler,
    `JFlat.Disk.Unbounded.Shell.Boundary.attach,
    `JFlat.Disk.Unbounded.Shell.Boundary.Clear,
    `JFlat.Disk.Unbounded.Shell.Boundary.Clear.rim,
    `JFlat.Disk.Unbounded.Shell.Boundary.Clear.ready,
    `JFlat.Disk.Unbounded.Shell.Boundary.Clear.glue,
    `JFlat.Disk.Unbounded.Shell.Boundary.double,
    `JFlat.Disk.Unbounded.Shell.Boundary.Clear.sections,
    `JFlat.Disk.Unbounded.Shell.Boundary.Clear.lid_count,
    `JFlat.Disk.Unbounded.Shell.Boundary.Clear.paired_count,
    `JFlat.Disk.Unbounded.Shell.Boundary.Branch.cont,
    `JFlat.Disk.Unbounded.Shell.Boundary.Branch.radial,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.radial,
    `JFlat.Disk.Unbounded.Shell.Boundary.directions,
    `JFlat.Disk.Unbounded.Shell.Boundary.compact_directions,
    `JFlat.Disk.Unbounded.Shell.Boundary.Link.normal,
    `JFlat.Disk.Unbounded.Shell.Boundary.Link.nonzero,
    `JFlat.Disk.Unbounded.Shell.Boundary.Link.recover,
    `JFlat.Disk.Unbounded.Shell.Boundary.Link.unit,
    `JFlat.Disk.Unbounded.Shell.Boundary.Link.member,
    `JFlat.Disk.Unbounded.Shell.Boundary.Link.length,
    `JFlat.Disk.Unbounded.Shell.Boundary.Link.distinct,
    `JFlat.Disk.Unbounded.Shell.Boundary.Link.normal_dir,
    `JFlat.Disk.Unbounded.Shell.Boundary.Link.point_end,
    `JFlat.Disk.Unbounded.Shell.Boundary.Link.on_segment,
    `JFlat.Disk.Unbounded.Shell.Boundary.Link.shorter,
    `JFlat.Disk.Unbounded.Shell.Boundary.Link.connected,
    `JFlat.Disk.Unbounded.Shell.Boundary.Link.shorter_preimage,
    `JFlat.Disk.Unbounded.Shell.Boundary.Link.near,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.links,
    `JFlat.Disk.Unbounded.Shell.Boundary.chart_links,
    `JFlat.Disk.Unbounded.Shell.Boundary.local_eq,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.below_links,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.inside_links,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.sewn_links,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.collar_links,
    `JFlat.Disk.Unbounded.Shell.Boundary.Joined.middle_links,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.parts,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.at_point,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.basic,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.base,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.difference,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.mono,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.near,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.finite,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.source,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.regular,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.finite,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.top_sites,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.wires,
    `JFlat.Disk.Unbounded.Shell.Boundary.Painted,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.pull,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.same]

@[noinline] private def independentGroup8 : Array Name := #[
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.raised,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.lift_point,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.boundary,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.recover,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.high_near,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.agrees,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.colors,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.identify,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.extension,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.retained,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.euler,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.degree,
    `JFlat.Disk.Unbounded.Shell.Boundary.value,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.dot,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.distinct,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.inside,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.dot_color,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.invariant,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.fintype,
    `JFlat.Disk.Unbounded.Shell.Boundary.Lift.sum,
    `JFlat.Disk.Unbounded.Shell.Boundary.RealizedOn,
    `JFlat.Disk.Unbounded.Shell.Boundary.Clear.onTape,
    `JFlat.Disk.Unbounded.Shell.Boundary.Realized,
    `JFlat.Disk.Unbounded.Shell.Boundary.Clear.realized,
    `JFlat.Disk.Unbounded.Shell.Boundary.planar_routes,
    `JFlat.Disk.Unbounded.Shell.Boundary.Clear.slice,
    `JFlat.Disk.Unbounded.Shell.Boundary.Clear.seams,
    `JFlat.Disk.Unbounded.Shell.Boundary.Clear.regular,
    `JFlat.Disk.Unbounded.Shell.Boundary.Clear.contact,
    `JFlat.Disk.Unbounded.Shell.Boundary.Clear.seam_contact,
    `JFlat.Disk.Unbounded.Shell.Boundary.Clear.regular_contact,
    `JFlat.Disk.Unbounded.Shell.Boundary.Clear.agree,
    `JFlat.Disk.Unbounded.Shell.Boundary.wide,
    `JFlat.Disk.Unbounded.Shell.Boundary.foot,
    `JFlat.Disk.Unbounded.Shell.Boundary.foot_core,
    `JFlat.Disk.Unbounded.Shell.Boundary.foot_wall,
    `JFlat.Disk.Unbounded.Shell.Boundary.foot_cont,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.extend,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.extend_core,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.extend_wall,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.foot_in,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.extend_cont,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.extend_lt,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.extend_height,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.restore,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.extend_to,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.extend_inj,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.extend_onto,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.compact_wide,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.homeo,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.homeo_apply,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.foot_mem,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.extend_mem,
    `JFlat.Disk.Unbounded.Shell.Boundary.Camera.extend_regular,
    `JFlat.Disk.Unbounded.Shell.Joint.Neighborhood.local_map,
    `JFlat.Disk.Unbounded.Shell.Joint.StandardPoint.local_map,
    `JFlat.Disk.Unbounded.Shell.Joint.physical,
    `JFlat.Disk.Unbounded.Shell.Joint.Product,
    `JFlat.Disk.Unbounded.Shell.Joint.products,
    `JFlat.Disk.Unbounded.Shell.Joint.west,
    `JFlat.Disk.Unbounded.Shell.Joint.east,
    `JFlat.Disk.Unbounded.Shell.Joint.middle,
    `JFlat.Disk.Unbounded.Shell.Joint.near_lower,
    `JFlat.Disk.Unbounded.Shell.Joint.shift,
    `JFlat.Disk.Unbounded.Shell.Joint.shift_up,
    `JFlat.Disk.Unbounded.Shell.Joint.middle_model,
    `JFlat.Disk.Unbounded.Shell.Joint.reflected,
    `JFlat.Disk.Unbounded.Shell.Joint.half,
    `JFlat.Disk.Unbounded.Shell.Joint.threads,
    `JFlat.Disk.Unbounded.Shell.Joint.Classified,
    `JFlat.Disk.Unbounded.Shell.Joint.mirror_wires,
    `JFlat.Disk.Unbounded.Shell.Joint.close_pair,
    `JFlat.Disk.Unbounded.Shell.Joint.framed_result,
    `JFlat.Disk.Unbounded.Shell.Joint.diagram_result,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.Strand,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.Strand.flip,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.Strand.chain,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.Strand.circle,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.Paired,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.occ_labels,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.terminal_web,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.terminal_count,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.terminal_ports,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.terminal_four,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.terminal_outside,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.Loop,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.four,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.Embedded,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.Ends,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.Ends.swap,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.Ends.contact,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.four_edges,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.corners_drawn,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.two_edges,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.square_edges,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.polygon_loop,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.CutEnds,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.simple_zip,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.zip_edges,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.Smoothing,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.Smoothing.window,
    `JFlat.Disk.Unbounded.Shell.Joint.Terminal.Smoothing.loop,
    `JFlat.Disk.Unbounded.Shell.Joint.at_origin,
    `JFlat.Disk.Unbounded.Shell.Joint.no_cone,
    `JFlat.Disk.Unbounded.Shell.Joint.rename,
    `JFlat.Disk.Unbounded.Shell.Joint.rename_pair,
    `JFlat.Disk.Unbounded.Shell.Joint.line,
    `JFlat.Disk.Unbounded.Shell.Joint.strandSite,
    `JFlat.Disk.Unbounded.Shell.Joint.reindex,
    `JFlat.Disk.Unbounded.Shell.Joint.Rows.wall,
    `JFlat.Disk.Unbounded.Shell.Joint.SectorData,
    `JFlat.Disk.Unbounded.Shell.Joint.SectorData.panel,
    `JFlat.Disk.Unbounded.Shell.Joint.SectorData.cap,
    `JFlat.Disk.Unbounded.Shell.Joint.chosen,
    `JFlat.Disk.Unbounded.Shell.Joint.atlas_select,
    `JFlat.Disk.Unbounded.Shell.Joint.SphereTable,
    `JFlat.Disk.Unbounded.Shell.Joint.PlanarWeb,
    `JFlat.Disk.Unbounded.Shell.Joint.PlanarWeb.paired,
    `JFlat.Disk.Unbounded.Shell.Joint.PlanarWeb.loopless,
    `JFlat.Disk.Unbounded.Shell.Joint.SimpleOrbit,
    `JFlat.Disk.Unbounded.Shell.Joint.SphereTable.identify,
    `JFlat.Disk.Unbounded.Shell.Joint.SphereTable.selected,
    `JFlat.Disk.Unbounded.Shell.Joint.FaceAtlas,
    `JFlat.Disk.Unbounded.Shell.Joint.FaceAtlas.atlas,
    `JFlat.Disk.Unbounded.Shell.Joint.History,
    `JFlat.Disk.Unbounded.Shell.Joint.History.start,
    `JFlat.Disk.Unbounded.Shell.Joint.History.complete,
    `JFlat.Disk.Unbounded.Shell.Joint.PlaneLaws,
    `JFlat.Disk.Unbounded.Shell.Joint.PlaneLaws.polygons,
    `JFlat.Disk.Unbounded.Shell.Joint.PlaneLaws.coordinates,
    `JFlat.Disk.Unbounded.Shell.Joint.PlaneLaws.realization,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.lens,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.sq,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.depth,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.factor,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.mount,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.positive,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.factor_range,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.mount_size,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.distance,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.mount_clear,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.recover,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.small,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.large,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.put,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.FitsBox,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.bound_box,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.interval_wire,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.level_wires,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.compact,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.mount_wires,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.put_wires,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.restore,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.position,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.project,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.membership,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.restore_poly,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.affine,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.restore_euler,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.restore_wires,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Diagram,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.view,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Plan,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.raise,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.panel_trace,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Plan.whole,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Matches,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned.box,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned.clear,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned.exact,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.prepare,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.restore_mirror,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.restore_joint,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.restore_classes,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.restore_product,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned.products,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned.boundary,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.parts,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.parts_at,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.transport_near,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.transport_band,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Pigment,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.core,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned.paint,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.mark,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.mark_inj,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.value_transport,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned.colors,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned.unique,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned.sum,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Coordinates,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned.coordinates,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Half,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned.half,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.prescribed,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.all_polygons,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.after_zip,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.Vector,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.spike,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.pair,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.fan,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.Same,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.Same.then_map,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.Same.back,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.from_maps,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.origin,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.same_graph,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.same_edges,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.newRay,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.splitRay,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.mergeRay,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.continuous_ray,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.Fresh,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.halve,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.pack,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.unpack,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.pack_spike,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.pack_pair,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.Valid,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.pack_undo,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.packed,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.valid,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.edgesMap,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.send,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.send_pair,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.permute,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.Equivalent,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.reorder,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.change_labels,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.expand_edge,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.shrink_edge,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.edgeGraph,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.vertexGraph,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.completeFour,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.normal,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.lower,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.ridge,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.zip_tip,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.reduce,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.normalize,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.tripod,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.pages,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.vertical,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.spine,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.flattenEdge,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.foldEdge,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.fold_mem,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.flat,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.Ordinary,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.carry,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.ordinary,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.ordinary_all,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.unitMap,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.height,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.poly,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.affine,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.wires,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.shrink,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.slab,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.doubled,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.restrict,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.upper,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.lower,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Extension,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.geometry,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.euler,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.covered_band,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.move,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.move_at,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.move_near,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.move_euler,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Color,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.roof,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.move_color,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.colors,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.mark,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.mark_inj,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.sum,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Evaluation,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.evaluate,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Realizes,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.realizes,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.prescribed,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.polygon_paths,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.zip_paths,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.zip_circle,
    `JFlat.Disk.invariant]

@[noinline] private def independentGroup9 : Array Name := #[
    `JFlat.PL.Cuts.Test,
    `JFlat.PL.Cuts.meet,
    `JFlat.PL.Cuts.Region,
    `JFlat.PL.Cuts.Region.inter,
    `JFlat.PL.Cuts.Region.nonneg,
    `JFlat.PL.Cuts.Region.le,
    `JFlat.PL.Cuts.Region.eq,
    `JFlat.PL.Cuts.Region.unit,
    `JFlat.PL.Cuts.Region.union,
    `JFlat.PL.Cuts.slope,
    `JFlat.PL.Cuts.root,
    `JFlat.PL.Cuts.at_height,
    `JFlat.PL.Cuts.at_root,
    `JFlat.PL.Cuts.candidates,
    `JFlat.PL.Cuts.reduce,
    `JFlat.PL.Cuts.shadow,
    `JFlat.PL.Cuts.Region.shadow,
    `JFlat.PL.Cuts.Param,
    `JFlat.PL.Cuts.x₁,
    `JFlat.PL.Cuts.x₂,
    `JFlat.PL.Cuts.x₃,
    `JFlat.PL.Cuts.s,
    `JFlat.PL.Cuts.t,
    `JFlat.PL.Cuts.coord,
    `JFlat.PL.Cuts.at_coord,
    `JFlat.PL.Cuts.page,
    `JFlat.PL.Cuts.ListOfCuts,
    `JFlat.PL.Cuts.signs,
    `JFlat.PL.Cuts.zone,
    `JFlat.PL.Cuts.center,
    `JFlat.PL.Cuts.same,
    `JFlat.PL.Cuts.in_zone,
    `JFlat.PL.Cuts.refine_zone,
    `JFlat.PL.Cuts.zero_on,
    `JFlat.PL.Cuts.dir,
    `JFlat.PL.Cuts.dim,
    `JFlat.PL.Cuts.delta,
    `JFlat.PL.Cuts.translate,
    `JFlat.PL.Cuts.difference,
    `JFlat.PL.Cuts.dir_eq,
    `JFlat.PL.Cuts.weak,
    `JFlat.PL.Cuts.drop,
    `JFlat.PL.Cuts.open_zone,
    `JFlat.PL.Cuts.subspace,
    `JFlat.PL.Cuts.identify,
    `JFlat.PL.Cuts.Fits,
    `JFlat.PL.Cuts.Fits.finer,
    `JFlat.PL.Cuts.Fits.union,
    `JFlat.PL.Cuts.rank_bound,
    `JFlat.PL.Cuts.cut_pages,
    `JFlat.PL.Cuts.cut_line,
    `JFlat.PL.Cuts.cut_wires,
    `JFlat.PL.Cuts.cut_points,
    `JFlat.PL.Cuts.convex_zone,
    `JFlat.PL.Cuts.DiskSpace,
    `JFlat.PL.Cuts.parameters,
    `JFlat.PL.Cuts.Chart,
    `JFlat.PL.Cuts.chart,
    `JFlat.PL.Cuts.Chart.inverse,
    `JFlat.PL.Cuts.Chart.rim,
    `JFlat.PL.Cuts.Index,
    `JFlat.PL.Cuts.whichCell,
    `JFlat.PL.Cuts.Index.point,
    `JFlat.PL.Cuts.Index.contains,
    `JFlat.PL.Cuts.Index.code,
    `JFlat.PL.Cuts.Index.degree,
    `JFlat.PL.Cuts.Index.located,
    `JFlat.PL.Cuts.Index.unique,
    `JFlat.PL.Cuts.Layout,
    `JFlat.PL.Cuts.Layout.limit,
    `JFlat.PL.Cuts.Layout.ends,
    `JFlat.PL.Cuts.Layout.available,
    `JFlat.PL.Cuts.Layout.get,
    `JFlat.PL.Cuts.Layout.separate,
    `JFlat.PL.Cuts.Layout.attaches,
    `JFlat.PL.Cuts.Layout.cover,
    `JFlat.PL.Cuts.Layout.complex,
    `JFlat.PL.Cuts.Regular,
    `JFlat.PL.Cuts.Part,
    `JFlat.PL.Cuts.Layout.regular,
    `JFlat.PL.Cuts.Layout.part,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.lid,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.lid_graph,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.CellularModel,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Extension.cellular,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.RealizesCW,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Realizes.cellular,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.prescribed_cw,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Representative,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Representative.parts,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Representative.compact,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Representative.finite,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Representative.retained,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Representative.inside,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Representative.Painting,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Representative.enumeration,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Representative.value,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Representative.formula,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.regular,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.parts,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.marked,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.pull,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.at_point,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.mem,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.near,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.retained,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.euler,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.paint,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.paints,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.weight,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.invariant,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.RelativeMotion,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.related,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.DottedClass,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.motion_eq,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.coordinate,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.on_class,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Representative.cellular,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.ClassFormula,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.on_quotient,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.prescribed_class,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.from_plane,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Arc,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Arc.ends,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.FitsBox.inj,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.put_segment,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.segment_strand,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.segment_tree,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.point_tree,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Arc.lift,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.trace_interval,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.traceEdge,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.trace_sub,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.PlaneDrawing,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.PlaneDrawing.subset,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.PlaneDrawing.active,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.PlaneDrawing.on_edge,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.PlaneDrawing.run,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.PlaneDrawing.drawing,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.PlaneDrawing.embedded,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.PlaneDrawing.prepare_lift,
    `JFlat.Disk.Unbounded.Shell.Joint.Prescribed.mount_segment]

@[noinline] private def independentGroup10 : Array Name := #[
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.ends_of_strand,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.trace,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Family,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Family.start,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Prefix,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Family.beginAt,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Family.advance,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Family.finish,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Family.join,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.At,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Located,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Net,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.labels_at,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.flag_at,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.flagged,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.flag_valid,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.exact_at,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Net.realize,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Net.embedded,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.lift_net,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.lift,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.recolor,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.CutList,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.cut_list,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.CutList.locate,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.recolor_flag,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.flags_map,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.CutList.down,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Goes,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.group,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.lower,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.active,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.outside_iff,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.rail_unique,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.dest,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.pieces,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Adj,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.rail_adj,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.pair_adj,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.meeting,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Adj.flip,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.grouped,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Hit,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Keeps,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Through,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.keeps_outside,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.keeps_turn,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.simple_hit,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.triangle_hub,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.classify,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.vertices,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.at_lower,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.remains,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.bypass,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.vertex_labels,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.valence,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.cables,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.lower_simple,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.flags_same,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.cyclic_iff,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.hub_origin,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Source,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Source.mapped,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Source.no_cross,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Source.same,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.origin,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.locations,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.run,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.curves,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.uses,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.reduce,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.triple,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Inherited,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Inherited.refl,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Inherited.trans,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.germ,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ordered,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.ordered_hub,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.ordered,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.shift,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.rotation,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.same_lower,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.same_vertices,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Reductions,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.reductions,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.plane_reductions,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Panels,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.framed,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.plane_formula,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.rim,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.rim_cons,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.rim_end,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.two_loop,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.three_loop,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.four_loop,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.rim_loop,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.region,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Outside,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Enters,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.cone_mono,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.region_point,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.on_rim,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.avoids,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.entire,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.rim_vertex,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.reaches_vertex,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.next_arrival,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.no_entry,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.whole_face,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.empty_side,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.keep,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.kept,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.board_read,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.absent,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.trace_cone,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.eq_cones,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.no_wires,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.copy_rows,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.copy_ridge,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Sides,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Angle,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Corners,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Corners.outside,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.legs_append,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Angle.rows,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.choose_side,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Sides.labels_iff,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.angle_trace,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.corner_rows,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.all_directions,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.corner_degree,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.off_degree,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.wallSite,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Wall,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Local,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.vertex_case,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.DiskSide,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.regular_case,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.off_rail,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.inside_case,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.outside_case,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.DiskSide.empty,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.DiskSide.rows,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.wall,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.DiskSide.propagate,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.DiskSide.sectors,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.SidesAvailable,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.lower_subset,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.SidesAvailable.pick,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.SidesAvailable.path,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.SidesAvailable.start,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.drawn_formula,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.zip,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.arcs,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.tag,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.live,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.bundle,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.gates,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.interval,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Trim,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.finite,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.live_out,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.outside,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.parts,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.reaches,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.drawing_data,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.segments,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.cross,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.pair,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.linked,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.core,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.kept,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.away,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.pinned,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.unique,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.degree,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.strands_join,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.pin_map,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.run,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.simple,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.reduce,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.interval.ends,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.gone,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.residual,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.cap,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Strip,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.JointRows,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.JointRows.panel,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.JointRows.lower,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.board,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.beyond,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.charts,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Neighborhood,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Neighborhood.lower,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Neighborhood.path,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Neighborhood.frame,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.prescribed,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.previous,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.same,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.order,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.Order,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.Compatible,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.Compatible.down,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.Marked,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.Compatible.mark,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.flip,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.alignment,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.Marked.one,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.neighbors,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.Marked.arc,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.direction,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.Marked.covers,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.GoesTo,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.Circuit,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.Marked.circuit,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.swap_leg,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.swap_angle,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.swap,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.disk,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.RightSide,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.PolygonLaw,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.Marked.side,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.available,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.zip_order,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.polygon,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.smoothing,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Time,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.clip,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.clip_eq,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.clip_cont,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.cut,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.cut_cont,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.inside,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Boundary,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.outside,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.act,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.act_in,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.act_out,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.both]

@[noinline] private def independentGroup11 : Array Name := #[
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.undo,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.act_cont,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.lift,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.continuous_family,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.lift_out,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.lift_in,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.lift_zero,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.lift_fixed,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.lift_slab,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.ambient,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.support_inside,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.seams_inside,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Restrict.mem,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Restrict.stage,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Restrict.direct,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Restrict.inverse,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Restrict.motion,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.finish,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.lift_finish,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Restrict.finish,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.LinearOn,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Domain,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Piecewise,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.locally_finite,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.charts,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.piecewise,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Motion,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Motion.transport,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Motion.endpoint,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Motion.restrict,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Slide,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Slide.refl,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Slide.symm,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Slide.trans,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Slide.move,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Slide.in_component,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.short,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.reach,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.middle,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.lower_path,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.freely,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Slides,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.slides_iff,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.equivalent,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.compare,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Classes,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.classes,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.classes_mk,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.invariant,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.motion,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.value,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.coordinate_eq,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.half,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.high,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.low,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.half_in,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.affine,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.paste,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.contact,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.scale,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.pair,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.scale_at,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.scale_out,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.left,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.right,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.away,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.slab_iff,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.direct_pair,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.inverse_pair,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.stack,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.lift_stack,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.bottom,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.top,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.interiorPart,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.paste_slab,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.left_part,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.right_part,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.paste_image,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.stack,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Related,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.dot_slab,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.both,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.shift,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Related.stack,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.still,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.same,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Classes,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.compose,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.compose_mk,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.scene,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.scene_map,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.forget,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.forget_mk,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.HomeoEuler,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.full,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.FullClass,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.toFull,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.carrier,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.carrier_full,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.regular,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.parts,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.pull,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.at_point,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.mem,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.near,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.retained,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.paint,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.paints,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.count,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.colorAt,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.dot_lemma,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.along,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.point_value,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.dots,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.invariant,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.full_invariant,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.fullValue,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.factors,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.reverse,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.reverse_lift,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.follow,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.follow_lift,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.inside_map,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.back,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Related.symm,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Related.trans,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.equivalence,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.exact_iff,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.carrier_inj,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.same_scene,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Formula,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.on_full,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.framed,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height.line,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height.ends,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height.rises,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height.level,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height.onto,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height.square,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height.back,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height.undo,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height.redo,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height.replace,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height.rev,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height.joint,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height.motion,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height.end_at,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.exact_move,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.regroup,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.first,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.center,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.third,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.three,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.rebracket,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.assoc,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.depth,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.near,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.far,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.between,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.near_depth,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.far_depth,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.near_xy,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.far_xy,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.bandAt,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Collar,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.joinAt,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.join_hi,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Collar.expand,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.expand,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.mirror,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.grow,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.far_end,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.grow_depth,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.grow_xy,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.grow_at,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Collar.unit,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Collar.contract,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.WebEnd,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.EdgeAt,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.cylinder,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.tube,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.EdgeAt.bottom,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.EdgeAt.top,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.room,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.EdgeAt.unit,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Hom,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ident,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.thenMap,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.left_id,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.right_id,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.then_assoc,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.emptyEnd,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.webEnd,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.collared,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.asArrow,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.carry,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Foam,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.level,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.in_slab,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.actual,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.prism,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.columns,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.slideBy,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.tube_ordinary,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.boundary,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.empty,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.scaled,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.wires_half,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.dot_split,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.mid,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.middle,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.lower,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.upper,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Foam.stack,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Foam.cellular,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Obj,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Arrow,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.arrow,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.identity,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.comp,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.identity_comp,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.comp_identity,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.comp_assoc,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.arrow_eq,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.source,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.target,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.embed,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.embed_eq,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.well_defined,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.from_nerve,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Initial,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.make_frame,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.path_formula,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.plane,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.arrow_coordinate,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.ArrowFormula,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.arrows,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.realization,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.beam,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.weight,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.homo,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.hit,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.miss,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.axes,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.undo,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.scales,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.decode,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.single,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.back,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.rows,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.two,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.three,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.Single,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.Pair,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.Profile,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.unit_beam,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.ray_add,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.ray_cone,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.forward,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.backward,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.segment,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.distinct,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.Profile.glue,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.lift_profile,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.split_edge,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.wall_charts,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.turnOver,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.turn_height,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.doubleSet,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.double_wires,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.low_part,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.slice,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.flip_part,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.double_top,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.top_band,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.double_ordinary,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.close,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.promote,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.extendSet,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.extend_floor,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.extend_roof,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.complete,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.onto,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.arrowEquiv,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.arrowValue,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.arrowValue_mk]

@[noinline] private def independentGroup12 : Array Name := #[
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.extend,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.homogeneous,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.unit_value,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.extend_continuous,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.side,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.cycle,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.compact_cycle,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.unit_cycle,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Loop,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Coordinates,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Loop.coordinates,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.cone,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Loop.span,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Coordinates.fix,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Coordinates.image,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.cone_pair,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.cone_point,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.cone_side,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.angles_join,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.ab,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.bc,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.ca,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.base,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Loop.point,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Loop.arc,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Loop.circle,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.from_unit,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Coordinates.Matches,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Coordinates.on_link,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Coordinates.point,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Coordinates.arc,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Coordinates.circle,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Coordinates.none,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Coordinates.Matches.pair,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Coordinates.Matches.join,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Coordinates.rows,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Loop.angular,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.triangle,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Attachment,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Shelling,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Attachment.tree,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Shelling.faces,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Shelling.panel,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.directions,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.link,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Ray,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.unit_mem,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Ray.restore,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Ray.unique,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Ray.point,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.pair_restore,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.two_points,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.side_ne,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.DiskLinks,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.end_points,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.one_point,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.DiskLinks.interior,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.DiskLinks.boundary,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.DiskLinks.cap,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.DiskLinks.reversed,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.DiskLinks.corner,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.DiskLinks.through,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.DiskLinks.tip,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.finite_contact,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.contained,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.last_ray,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.exterior_ray,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.splice,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Ray.sub,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Ray.either,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Loop.ray,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.pair_eq,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.meet,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Patches,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.square,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Division,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Division.border,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Division.sphere,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Division.component,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.rays,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.compatible,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Follows,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Division.side,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.OrientedCut,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.polygon,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Line,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Line.parts,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Line.ends,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Line.flip,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Line.mounted,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Line.split,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Line.initial,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.PrefixArc,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.PrefixArc.ends,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.PrefixArc.drop,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.middle,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.keep,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.exterior,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Stub,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Wing,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Band,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Ribbon,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Wing.dense,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Wing.noMark,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Wing.touch,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Wing.vertices,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Wing.lands,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Wing.span,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.toe,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Band.chopped,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Band.matching,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Band.drawn,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Band.eye,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Band.trim,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.mountedEnds,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Ribbon.neighborhood,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Ribbon.Shape,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Ribbon.Shape.ribbon,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Ribbon.shape,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Ribbon.Shape.geometry,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Ribbon.Shape.closed,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Ribbon.Shape.points,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Line.profile,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Ribbon.Shape.split,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Ribbon.Shape.remainder,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.ordinary,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.strip,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.differentFlags,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.orderedEnds,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.box,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.border,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Tile,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Tile.patches,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Disks,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Separation,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.cuts,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.horizontal,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.vertical,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Rectangle,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.box_mono,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.edges_of_box,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Rectangle.tile,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Trivalent,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Adapted,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Collars,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Cyclic,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.in_box,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.column_in,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.row_in,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.square_image,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Adapted.vertex,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Adapted.stub,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Adapted.wing,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.top,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.bottom,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.sides,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.ends,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.full_box,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.full_border,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.midline,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.disjoint_columns,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.make_ribbon,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.three_arcs,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Circle,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Interval,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.OrdinaryLinks,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Ray.direction,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.ray_neq,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.pair_marks,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.unit_link,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Interval.flip,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.inside_point,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Three,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Three.rotate,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Interval.insert,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Interval.append,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Interval.refine,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Three.realize,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Circle.number,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.ordered_interval,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.OrdinaryLinks.mark,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Tile.sub,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Triangulation,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Triangulation.disks,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.assigned,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.ordered_line,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.arc_open,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.zip_shape,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.short_patch,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.neighborhood,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.same_order,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.realization,
    `JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.plane]

@[noinline] private def independentGroup13 : Array Name := #[
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Word,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Chains,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Op,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.pt,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.extend,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.run,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.atom,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.expand,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.spread,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.agree,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.diff,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.cone,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.attach,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.tip,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.faces,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.d,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.blank,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.remove,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.contraction,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.square,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.face,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Graded,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Commutes,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Graded.comp,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Commutes.comp,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.stage,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.build,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.stable,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.build_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.by_faces,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.commutes,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.cycle,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.fan,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.fan_nil,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.fan_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.fan_map,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.fan_face,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.fan_grade,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.hom,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.hom_nil,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.hom_cons,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.hom_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.InSet,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.InSet.sub,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.hom_image,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.fan_image,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.front,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.front_of_mem,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.front_of_not,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.front_plain,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.front_cone,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.front_d,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.front_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.front_sub,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.seen,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.member,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.seen_mono,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.seen_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.order,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.order_nil,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.order_step,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.order_sub,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.external_order,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.order_map,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.order_fixed,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.order_grade,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Base,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Maps,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.tr,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Maps.comp,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.unfold_at,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.rotate,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.trace_swap,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.trace_homotopy,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.tr_id,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Together,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.base,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.simplex,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.base_face,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.maps_d,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Hits,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.alt,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.simplex_sum,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.sectionIn,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.add_sample,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.sample_count,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.euler_trace,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.MeshBound,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Small,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.MeshBound.sub,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Small.sub,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Small.mono,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.ball,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.center,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.center_mem,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.half_dist,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.rate,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.rate_mono,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.rate_nonneg,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.center_bound,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.subdiv,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.subdiv_inside,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.smaller,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.refineMesh,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.refine_grade,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.refine_map,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.refine_nil,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.refine_inside,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.refine_bound,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.fine,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Blocks,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.compact_total,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.star,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.open_star,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.star_self,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.star_mem,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.centers,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Choice,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.choose_radius,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Choice.hits,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.sample,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.carried,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Choice.chain,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Choice.vertices,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Choice.same_piece,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Choice.nearby,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Model,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.whole,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.model,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Model.trace_id,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Close,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Model.trace_loop,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.push,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.push_pt,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.push_grade,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.push_map,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Bound,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.radius,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Bound.shrink,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.image_small,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.across,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.cross_maps,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.roundTrip,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.trip_close,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.cross_trace,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.compare,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.act,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.act_mem,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.act_left,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.act_cont,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.homeomorphic]

@[noinline] private def independentGroup14 : Array Name := #[
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.still,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.trans,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.slides,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.clear,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.vacant,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.same_pair,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.Exchange,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.close,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.map_mem,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.Exchange.trans,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.exchange,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.domain,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.shift,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.route,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.of_slides,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.perm,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.iff_slides,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.open_slab,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.image_part,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.Tracks,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.track,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.slide_back,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.tracks_iff,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Simultaneous,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.related_iff_simultaneous,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.arrow_eq_simultaneous,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.embed_eq_simultaneous,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.lift,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.injective,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.segment,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.plane,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.profile,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.rays,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.horizontal,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.wall,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.wall_chart,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.wall_near,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Trivalent,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Trivalent.cylinder,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Boundary,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.object,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.objects,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.object_injective,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.rays_mono,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.trace,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Directed,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Directed.vertex,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Directed.tip,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Directed.separate,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Directed.node,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Directed.edge,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Directed.trivalent,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.orient,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.drawing,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Orients,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.along,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Carries,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.outgoing,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Oriented,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.present,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.realized,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.empty,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Oriented.trivalent,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Oriented.boundary,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Oriented.forget,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Oriented.ext,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.source_eq,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.target_eq,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.cut,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.at_cut,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.boundary_cut,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.forget,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.identity,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.comp,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.identity_comp,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.comp_identity,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.comp_assoc,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.Represents,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.represented,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.cylinder,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.stack,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.cuts,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.toArrow,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.surjective,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.boundaryEquiv,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.agrees,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.classes,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.classes_mk,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.drawingEquiv,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Product,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.GenericAt,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.point,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.point_xy,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.point_depth,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.point_self,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.coord,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.depth_cont,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.zero_mem,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.affine,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.aff_depth,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.rate,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.positive,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.stretch,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.stretch_cont,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.squeeze_cont,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.stretch_depth,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.stretch_start,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.stretch_finish,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.exterior,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.extended,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.closed_exterior,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.extended_eq,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.zone,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.zone_closed,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.fromChart,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.toChart,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.outside_to,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.outside_from,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.from_mem,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.to_mem,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.from_maps,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.to_maps,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.from_to,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.to_from,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.from_cont,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.to_cont,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.inner,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Preserves,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.preserve,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.preserve_inv,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.changeDepth,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.on_zone,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.off_zone,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.undo,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.change_cont,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.shift,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.travel,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.forward,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.backward,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.initial,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.no_zone,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.stationary,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.below_iff,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.slab_iff,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.motion,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.finish,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.far_stretch,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.near_mem,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.far_mem,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.depth_finish,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.end_off,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.end_on,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.image,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.GenericAt.unit,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.transfer,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.insertBoth,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.inserted,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.insert_foam,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.straighten,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.generic,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.reframe,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.strip,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.strip_open,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.strip_mem,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.point_distance,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.point_zero,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.good,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.good_open,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.good_zero,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.bad_nonempty,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.width,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.width_pos,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.width_cont,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.shrink_mem,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.closed_displaced,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.width_point,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.shrink,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.shrink_depth,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.shrink_fixed,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.fitted,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.fitted_zero,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.fitted_not_zero,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.horizontal_side,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.sidewise,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.side_neighborhood,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.separate_signs,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.witness,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.reflect,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.chooseSide,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.side_depth,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.side_xy,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.side_fixed,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.side_strip,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.aligned,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.aligned_zero,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.Correct,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.orient,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.aligned_bound,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.inner,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.genericAt,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.tubular_iff,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.plane,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.PairChart,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.PairChart.maps,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.PairChart.target,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.PairChart.back,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.PairChart.drop,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.PairChart.set_depth,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.PairChart.reset,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.PairChart.reset_on,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.PairChart.reset_base,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.PairChart.normalized,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.pairChart_iff,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.straighten_pair,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.sign,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.side,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.high,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.cross,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.sign_neg,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.side_neg,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.high_neg,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.cross_neg,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.near_sign,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.cell,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.square,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.compact,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.Clear,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.control,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.part,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.first,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.last,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.part_mem,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.step,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.row,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.edge,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.Small,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.common,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.balance,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.invariant,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.final_row,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.first_row,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.obstruction,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.pin,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.Planar,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.loop,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.loop_ne,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.outer,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.inner,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.outer_mem,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.inner_mem,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.apart,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.pattern,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.clear_small,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.nonplanar,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.pull,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.chart,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.neighborhood,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.planar,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.chart_back,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.three,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.three_inj,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.three_maps,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.no_pages,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.four,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.read,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.four_inj,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.four_cont,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.spike_zero,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.four_maps,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.no_four,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.ordinary_mem,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.singular,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.ambient_pull,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.intrinsic,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.column,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.product,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.coordinates,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.product_setwise,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.SupportPlane,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.GenericPlane.support,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.SupportPlane.generic,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.SupportCut,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.support,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.SupportCut.closed,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.supportCut_iff,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.internal,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.nodup,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.inside,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.boundary,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.moving_seam,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.seams,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.openRegular,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.open_regular,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.SupportMotion,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.motion,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.SupportCut.related]

@[noinline] private def independentGroup15 : Array Name := #[
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.homeoEuler,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.image_count,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.degree,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.counts,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.degree_eq,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.band_eq,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.isotopy_invariant,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.simultaneous,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.classValue,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.classValue_mk,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.degree,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.degree_mk,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.evaluation,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.evaluation_mk,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.evaluation_at,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.isotopy_formula,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.stretch,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.stretch_wires,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.enclosure,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.in_image,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.split_enclosure,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Slices,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.slices,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedOn,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.StraightCut,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.floor_pos,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.stack_pos,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.cap,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.closed,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.half_closed,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.InSlab,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.Represents.inSlab,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.ext,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.InSlab.arrow,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.InSlab.marked,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.InSlab.degree,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.InSlab.concat,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.InSlab.stack_foam,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.InSlab.comp_degree,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Family,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Family.marked,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Family.Classes,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Family.map,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Family.injective,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Family.exact,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Family.comparison,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.genericClasses,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.LocallyPL,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.identityPL,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.GenericPlane,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.FlatAt,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Slices.flat,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.straight_plane,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.StraightCut.closed,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.GenericPlane.genericAt,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.charts,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.foam,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.keep,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.affine,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.directed,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.segment,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.wires,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.positive,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.remove_vertex,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.negative,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.through,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.across,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.triangle,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.poly,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.up,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.poly_slab,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.wires_slab,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.actual,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Incoming.raise,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Incoming.wires,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Incoming.below,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Incoming.part,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Incoming.foam,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Incoming.bound,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Incoming.shift,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Incoming.planeDown,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Incoming.planeUp,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Incoming.planeSlide,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Incoming.section_at,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Incoming.top,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Incoming.floor,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Admits,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.incoming,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.admit_empty,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Admits.next,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.closed_iff,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Actual,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Actual.inSlab,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.Piece,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.Hom,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.mk,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.representative,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.exact,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.forget,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.injective,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.raw,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.source,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.equivalence,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.image,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.comparison,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.fromEmpty,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.half,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.forget_half,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.half_mk,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.model,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.identity,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.forget_identity,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.cylinder,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.admits_iff,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.comp,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.forget_comp,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.identity_comp,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.comp_identity,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.assoc,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.stack,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.stack_exact,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.degree,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.degree_mk,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.degree_comp,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.dots,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.read,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.onScene,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.onScene_dots,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.finite,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.covered_band,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Painting,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.enumeration,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.value,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.formula,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.regular,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.parts,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.pull,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.at_point,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.mem,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.near,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.retained,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.paint,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.paints,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.count,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.colorAt,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.dot_lemma,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.along,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.point_value,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.dots,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.invariant,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.read_value,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.invariant,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.value_at,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.support_iff,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.equal_iff,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.Generic,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.isotopic,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.GenericClass,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.identify,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.genericHalf,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.coordinate,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.coordinate_half,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.coordinate_mk,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.genericCoordinate,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.on_support,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.on_half,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.Result,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.result,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.realization,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.proposition_5_1,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.word_exists,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.Result.admits,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.Result.all_arrows,
    `JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.plane_realization]

@[noinline] private def independentGroup16 : Array Name := #[
    `JFlat.Disk.MarkedInput.CutTests.Matches,
    `JFlat.Disk.MarkedInput.CutTests.Matches.gram,
    `JFlat.Disk.MarkedInput.CutTests.ImageEntries,
    `JFlat.Disk.MarkedInput.CutTests.Matches.images,
    `JFlat.Disk.MarkedInput.CutTests.Matches.basis,
    `JFlat.Disk.MarkedInput.CutTests.unit,
    `JFlat.Disk.MarkedInput.CutTests.same_state,
    `JFlat.Disk.MarkedInput.CutTests.enumerated,
    `JFlat.Disk.MarkedInput.CutTests.replace_left,
    `JFlat.Disk.MarkedInput.CutTests.replace_right,
    `JFlat.Boundary.restrictTo,
    `JFlat.Boundary.Restriction.extend,
    `JFlat.Boundary.Restriction.extend_gen,
    `JFlat.Boundary.Restriction.read,
    `JFlat.Boundary.Restriction.onto,
    `JFlat.Boundary.Restriction.of_sample,
    `JFlat.Boundary.Restriction.Full,
    `JFlat.Boundary.Restriction.inspect_test,
    `JFlat.Boundary.Restriction.descends,
    `JFlat.Boundary.Restriction.send,
    `JFlat.Boundary.Restriction.pair,
    `JFlat.Boundary.Restriction.bijective,
    `JFlat.Boundary.Restriction.equiv,
    `JFlat.Boundary.Restriction.entry,
    `JFlat.Boundary.Restriction.grading,
    `JFlat.Boundary.Restriction.homogeneous,
    `JFlat.Disk.MarkedInput.CutTests.projection,
    `JFlat.Disk.MarkedInput.CutTests.Shifts,
    `JFlat.Disk.MarkedInput.CutTests.shifts,
    `JFlat.Disk.MarkedInput.CutTests.Sites,
    `JFlat.Disk.MarkedInput.CutTests.Sites.RealizedWords,
    `JFlat.Boundary.Restriction.middle,
    `JFlat.Boundary.Restriction.commute,
    `JFlat.Boundary.Restriction.inverse,
    `JFlat.Boundary.Restriction.middle_test,
    `JFlat.Boundary.Restriction.unique,
    `JFlat.Boundary.Restriction.range_iff,
    `JFlat.Boundary.Restriction.kernel,
    `JFlat.Boundary.Restriction.cycles,
    `JFlat.Boundary.Restriction.boundaries,
    `JFlat.Boundary.Restriction.edge_map,
    `JFlat.Boundary.Restriction.homology,
    `JFlat.Boundary.Restriction.corner,
    `JFlat.Boundary.Restriction.ProfileAt,
    `JFlat.Boundary.Restriction.profile,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.relabel,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.renamed,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.lengths,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.counts,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.degree,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.descendAt,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.descend_spec,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.walk,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.walk_sound,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.compare,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.checkCorner,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.checkMarked,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.Matched,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.of_check,
    `JFlat.Disk.MarkedInput.CutTests.Rep,
    `JFlat.Disk.MarkedInput.CutTests.Site,
    `JFlat.Disk.MarkedInput.CutTests.Site.Realizes,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.countsAt,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.census,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.statistics,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.markedData,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.words,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.prescription,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.vertexSet,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.prescription_view,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.prescription_mem,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.prescription_edge,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.rim_iff,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.at_vertex,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.segment_interval,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.arc,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.plane,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.toHalf_top,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.halfMark,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.castPainting,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.castPainting_value,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.collar_contribution,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.on_bar,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.at_strip,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.at_index,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.at_corner,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.node_in,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.cycle,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.cycle_spec,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.orbit,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.Face,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.orbit_spec,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.adjacent,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.joined,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.Route,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.follow,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.turn_back,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.contact,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.joined_spec,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.verify,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.verify_sound,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.run,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.propose,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.sphere,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.planar,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.same_record,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.same_value,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.Reads,
    `JFlat.Disk.MarkedInput.CutTests.Oblique.piece_rank,
    `JFlat.Disk.MarkedInput.CutTests.Oblique.degree_zero,
    `JFlat.Disk.MarkedInput.CutTests.Oblique.census,
    `JFlat.Disk.MarkedInput.CutTests.Oblique.gapAt,
    `JFlat.Disk.MarkedInput.CutTests.Oblique.verify,
    `JFlat.Disk.MarkedInput.CutTests.Oblique.span_le,
    `JFlat.Disk.MarkedInput.CutTests.Oblique.forward_zero,
    `JFlat.Disk.MarkedInput.CutTests.Oblique.back_zero,
    `JFlat.Disk.MarkedInput.CutTests.Oblique.spanOf,
    `JFlat.Disk.MarkedInput.CutTests.Oblique.in_span]

@[noinline] private def independentGroup17 : Array Name := #[
    `JFlat.Disk.MarkedInput.CutTests.Stage.Alignment,
    `JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.smooth,
    `JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.parts,
    `JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.pull,
    `JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.at_point,
    `JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.mem,
    `JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.near,
    `JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.retained,
    `JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.count,
    `JFlat.Disk.MarkedInput.CutTests.Stage.slice,
    `JFlat.Disk.MarkedInput.CutTests.Stage.singular,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.SimpleLink.target,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.SimpleLink.standard,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.SimpleLink.short,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.SimpleLink.contraction,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.SimpleLink.finish,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.SimpleLink.simplify,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.SimpleLink.rename,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.SimpleLink.verify,
    `JFlat.Disk.Unbounded.Shell.Joint.Local.SimpleLink.sound,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.fansAt,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.allFans,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.data_fans,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.fan_input,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.fan_models,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.inner_node,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.inner_bar,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.sheet,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.ordinary_vertex,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.ordinaryOfLinks,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.no_third,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.tri_zero,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.shared_edge,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.pageCoord,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.rays_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.pageCoord_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.bar_iff,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.radial,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.radial_axis,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.sheets,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.reaches,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.bar_chart,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.open_part,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.chart,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Param,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.simplex,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.compact_simplex,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.tri,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.on_page,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.param_chart,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.coord,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.coord_continuous,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.coord_zero,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.different_numbers,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.coord_at,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.coord_injective,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.coord_contact,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.offset,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.tri_offset,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.offset_add,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.coord_add,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.share_ray,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.shared,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.coord_iff,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.ordered,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.rotate,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.flip,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.diff,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.mem,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.pool_of_mem,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.in_pool,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.one_to_one,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.inside,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.contact,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.others,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.vertex_order,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.third,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.bar_order,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.pair_eq,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.vertex_chart,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.face_chart,
    `JFlat.Disk.MarkedInput.CutTests.Stage.spread,
    `JFlat.Disk.MarkedInput.CutTests.Stage.first,
    `JFlat.Disk.MarkedInput.CutTests.Stage.second,
    `JFlat.Disk.MarkedInput.CutTests.Stage.sections,
    `JFlat.Disk.MarkedInput.CutTests.Stage.axes,
    `JFlat.Disk.MarkedInput.CutTests.Stage.third,
    `JFlat.Disk.MarkedInput.CutTests.Stage.wires,
    `JFlat.Disk.MarkedInput.CutTests.Stage.bounds,
    `JFlat.Disk.MarkedInput.CutTests.Stage.slabFilm,
    `JFlat.Disk.MarkedInput.CutTests.Stage.Models,
    `JFlat.Disk.MarkedInput.CutTests.Stage.foam,
    `JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.colors,
    `JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.expand,
    `JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.contribution]

@[noinline] private def independentGroup18 : Array Name := #[
    `JFlat.Disk.Transfer.includeBit,
    `JFlat.Disk.Transfer.BasisData,
    `JFlat.Disk.Transfer.BasisData.bijective,
    `JFlat.Disk.Transfer.Arrow,
    `JFlat.Disk.Transfer.Arrow.one,
    `JFlat.Disk.Transfer.Arrow.integral,
    `JFlat.Disk.Transfer.Arrow.zero,
    `JFlat.Disk.Transfer.Arrow.pairedZero,
    `JFlat.Disk.Transfer.Arrow.graded,
    `JFlat.Disk.Transfer.Arrow.at_both,
    `JFlat.Disk.Transfer.Arrow.ranks,
    `JFlat.Disk.Transfer.Arrow.paired_map,
    `JFlat.Disk.Transfer.Arrow.coordinates,
    `JFlat.Disk.Transfer.Arrow.apply,
    `JFlat.Disk.Transfer.Arrow.exact_one,
    `JFlat.Disk.Transfer.Arrow.at_corner,
    `JFlat.Disk.Transfer.Arrow.paired_corner,
    `JFlat.Disk.Transfer.central_unique,
    `JFlat.Disk.Transfer.two_pairs,
    `JFlat.Disk.Transfer.Active,
    `JFlat.Disk.Transfer.four,
    `JFlat.Disk.Transfer.split_at,
    `JFlat.Disk.Transfer.unique_edge,
    `JFlat.Disk.Transfer.local_edge,
    `JFlat.Disk.Transfer.plus,
    `JFlat.Disk.Transfer.shared,
    `JFlat.Disk.Transfer.occurs,
    `JFlat.Disk.Transfer.ClosedFamily,
    `JFlat.Disk.Transfer.ClosedFamily.table,
    `JFlat.Disk.Transfer.ClosedFamily.unitTable,
    `JFlat.Disk.Transfer.ClosedFamily.columns,
    `JFlat.Disk.Transfer.ClosedFamily.dot,
    `JFlat.Disk.Transfer.ClosedFamily.read_table,
    `JFlat.Disk.Transfer.ClosedFamily.read_zero,
    `JFlat.Disk.Transfer.Selection,
    `JFlat.Disk.Transfer.Selection.basis,
    `JFlat.Disk.Transfer.Selection.coeffs,
    `JFlat.Disk.Transfer.Selection.grades,
    `JFlat.Disk.Transfer.Selection.recover,
    `JFlat.Disk.Transfer.Selection.factor_one,
    `JFlat.Disk.Transfer.Graded.dual,
    `JFlat.Disk.Transfer.dual_polynomial,
    `JFlat.Disk.Transfer.Selection.integralGram,
    `JFlat.Disk.Transfer.Selection.coordinates,
    `JFlat.Disk.Transfer.Selection.factor,
    `JFlat.Disk.Transfer.Selection.sample,
    `JFlat.Disk.Transfer.Selection.ordinaryGram,
    `JFlat.Disk.Transfer.Selection.ordinaryGram_eq,
    `JFlat.Disk.Transfer.Selection.gram,
    `JFlat.Disk.Transfer.Selection.pullback,
    `JFlat.Disk.Transfer.Selection.complete,
    `JFlat.Disk.Transfer.Exterior.Color,
    `JFlat.Disk.Transfer.Exterior.reindex,
    `JFlat.Disk.Transfer.Exterior.transfer,
    `JFlat.Disk.Transfer.Exterior.act,
    `JFlat.Disk.Transfer.Exterior.exact,
    `JFlat.Disk.Transfer.Exterior.chain,
    `JFlat.Disk.Transfer.Exterior.entry,
    `JFlat.Disk.Transfer.Exterior.entry_key,
    `JFlat.Disk.Transfer.Allowed,
    `JFlat.Disk.Transfer.Allowed.trans,
    `JFlat.Disk.Transfer.Graded,
    `JFlat.Disk.Transfer.specialize,
    `JFlat.Disk.Transfer.Saturated,
    `JFlat.Disk.Transfer.Saturated.unit_zero,
    `JFlat.Disk.Transfer.Saturated.support,
    `JFlat.Disk.Transfer.retract,
    `JFlat.Disk.Transfer.descend,
    `JFlat.Disk.Transfer.binary_exact,
    `JFlat.Disk.Transfer.Slot,
    `JFlat.Disk.Transfer.flow,
    `JFlat.Disk.Transfer.disjoint,
    `JFlat.Disk.Transfer.flow_chain,
    `JFlat.Disk.Transfer.flow_exact,
    `JFlat.Disk.Transfer.Gluing,
    `JFlat.Disk.Transfer.Gluing.move,
    `JFlat.Disk.Transfer.Gluing.unit_column,
    `JFlat.Disk.Transfer.Gluing.integral_column,
    `JFlat.Disk.Transfer.Gluing.induced,
    `JFlat.Disk.Transfer.Gluing.on_class,
    `JFlat.Disk.Transfer.Gluing.chain,
    `JFlat.Disk.Transfer.exponent,
    `JFlat.Disk.Transfer.exponent_eq,
    `JFlat.Disk.Transfer.polynomial,
    `JFlat.Disk.Transfer.reconstruct,
    `JFlat.Disk.Transfer.at_one,
    `JFlat.Disk.Transfer.Graded.at_zero,
    `JFlat.Disk.Transfer.polynomial_zero,
    `JFlat.Disk.Transfer.polynomial_id,
    `JFlat.Disk.Transfer.Move,
    `JFlat.Disk.Transfer.Move.arrow,
    `JFlat.Disk.Transfer.Move.polynomial_image,
    `JFlat.Disk.Transfer.Move.images,
    `JFlat.Disk.Transfer.Move.recover,
    `JFlat.Disk.Transfer.Move.rank,
    `JFlat.Disk.Transfer.Move.chain,
    `JFlat.Disk.Transfer.Move.state_corner,
    `JFlat.Disk.Transfer.Ports,
    `JFlat.Disk.Transfer.triple,
    `JFlat.Disk.Transfer.Fits,
    `JFlat.Disk.Transfer.Ports.colors,
    `JFlat.Disk.Transfer.Graded.comp,
    `JFlat.Disk.Transfer.polynomial_mul,
    `JFlat.Disk.Transfer.specialize_mul,
    `JFlat.Disk.Transfer.compositions,
    `JFlat.Disk.Transfer.Saturated.unit_polynomial,
    `JFlat.Disk.Transfer.Saturated.solve_polynomial,
    `JFlat.Disk.Transfer.Saturated.solve_zero,
    `JFlat.Disk.Transfer.Saturated.ranks,
    `JFlat.Disk.Transfer.ClosedFamily.Words,
    `JFlat.Disk.Transfer.ClosedFamily.test,
    `JFlat.Disk.Transfer.ClosedFamily.State,
    `JFlat.Disk.Transfer.ClosedFamily.classOf,
    `JFlat.Disk.Transfer.Selection.identity,
    `JFlat.Disk.Transfer.Selection.test_columns,
    `JFlat.Disk.Transfer.Selection.vector,
    `JFlat.Disk.Transfer.Selection.vector_eq,
    `JFlat.Disk.Transfer.Selection.unit_vector,
    `JFlat.Disk.Transfer.Selection.project,
    `JFlat.Disk.Transfer.Selection.onto,
    `JFlat.Disk.Transfer.Selection.pairing,
    `JFlat.Disk.Transfer.Selection.radical,
    `JFlat.Disk.Transfer.Selection.equiv,
    `JFlat.Disk.Transfer.Selection.equiv_class,
    `JFlat.Disk.Transfer.principal,
    `JFlat.Disk.Transfer.ClosedFamily.select,
    `JFlat.Disk.Transfer.Shared,
    `JFlat.Disk.Transfer.restrictRange,
    `JFlat.Disk.Transfer.flow_rank,
    `JFlat.Disk.Transfer.Arrow.count,
    `JFlat.Disk.Transfer.Saturated.unit_one,
    `JFlat.Disk.Transfer.solve,
    `JFlat.Disk.Transfer.Saturated.solve_eq,
    `JFlat.Disk.Transfer.Saturated.graded_solution,
    `JFlat.Disk.Transfer.Saturated.inverse_grades,
    `JFlat.Disk.Transfer.shifts,
    `JFlat.Disk.Transfer.four_corners,
    `JFlat.Disk.Transfer.Exterior.exteriorFintype,
    `JFlat.Disk.Transfer.Exterior.tait,
    `JFlat.Disk.Transfer.Exterior.count,
    `JFlat.Disk.Transfer.Exterior.section_five,
    `JFlat.Disk.Transfer.store,
    `JFlat.Disk.Transfer.recover_store,
    `JFlat.Disk.Transfer.weighted_dot,
    `JFlat.Disk.Transfer.powerStored,
    `JFlat.Disk.Transfer.power_eq,
    `JFlat.Disk.Transfer.storedFlow,
    `JFlat.Disk.Transfer.conjugate,
    `JFlat.Disk.Transfer.Exterior,
    `JFlat.Disk.Transfer.Exterior.X,
    `JFlat.Disk.Transfer.Exterior.ports,
    `JFlat.Disk.Transfer.Exterior.read,
    `JFlat.Disk.Transfer.Exterior.expand,
    `JFlat.Disk.Transfer.Exterior.corner,
    `JFlat.Disk.Transfer.Exterior.in_corner,
    `JFlat.Disk.Transfer.Exterior.pull,
    `JFlat.Disk.Transfer.Exterior.determine,
    `JFlat.Disk.Transfer.Exterior.lift,
    `JFlat.Disk.Transfer.Exterior.restrict,
    `JFlat.Disk.Transfer.Exterior.restrict_ink,
    `JFlat.Disk.Transfer.Exterior.restrict_bijective,
    `JFlat.Disk.Transfer.Exterior.identify,
    `JFlat.Disk.Transfer.Exterior.identify_ink,
    `JFlat.Disk.Transfer.Exterior.identify_read,
    `JFlat.Disk.Transfer.Exterior.identify_symm_ink,
    `JFlat.Disk.Transfer.Colored,
    `JFlat.Disk.Transfer.colored_iff,
    `JFlat.Disk.Transfer.active_iff,
    `JFlat.Disk.Transfer.active,
    `JFlat.Disk.Transfer.colored_congr,
    `JFlat.Disk.Transfer.ink,
    `JFlat.Disk.Transfer.ink_key,
    `JFlat.Disk.Transfer.ink_eq,
    `JFlat.Disk.Transfer.ink_colored,
    `JFlat.Disk.Transfer.ink_ext,
    `JFlat.Disk.Transfer.pack,
    `JFlat.Disk.Transfer.ink_pack,
    `JFlat.Disk.Transfer.finiteColoring,
    `JFlat.Disk.Transfer.Exterior.fresh_of_cut,
    `JFlat.Disk.Transfer.Exterior.ofCut,
    `JFlat.Disk.Transfer.Exterior.IsCut,
    `JFlat.Disk.Transfer.Exterior.webs,
    `JFlat.Disk.Transfer.Exterior.labelsAtCut,
    `JFlat.Disk.Transfer.Exterior.same,
    `JFlat.Disk.Transfer.Exterior.identifyCut,
    `JFlat.Disk.Transfer.Exterior.identifyCut_ink,
    `JFlat.Disk.Transfer.Exterior.identifyCut_read,
    `JFlat.Disk.Transfer.Exterior.corners_eq,
    `JFlat.Disk.Transfer.Exterior.same_corners,
    `JFlat.Disk.Transfer.Exterior.identifyCorners,
    `JFlat.Disk.Transfer.Exterior.identifyCorners_ink,
    `JFlat.Disk.Transfer.joinPair,
    `JFlat.Disk.Transfer.fuse,
    `JFlat.Disk.Transfer.weld,
    `JFlat.Disk.Transfer.relabel,
    `JFlat.Disk.Transfer.join_iff,
    `JFlat.Disk.Transfer.in_join,
    `JFlat.Disk.Transfer.join_ext,
    `JFlat.Disk.Transfer.join_lift,
    `JFlat.Disk.Transfer.fuse_pair,
    `JFlat.Disk.Transfer.fuse_const,
    `JFlat.Disk.Transfer.weld_const,
    `JFlat.Disk.Transfer.weld_pair,
    `JFlat.Disk.Transfer.relabel_iff,
    `JFlat.Disk.Transfer.in_relabel,
    `JFlat.Disk.Transfer.relabel_ext,
    `JFlat.Disk.Transfer.weld_lift,
    `JFlat.Disk.Transfer.weld_disjoint,
    `JFlat.Disk.Transfer.weld_other,
    `JFlat.Disk.Transfer.Exterior.legs,
    `JFlat.Disk.Transfer.Exterior.outer,
    `JFlat.Disk.Transfer.Exterior.listed,
    `JFlat.Disk.Transfer.Exterior.exteriorKey,
    `JFlat.Disk.Transfer.Exterior.old_edges,
    `JFlat.Disk.Transfer.Exterior.outer_iff,
    `JFlat.Disk.Transfer.Exterior.listed_iff,
    `JFlat.Disk.Transfer.Exterior.exteriorKey_injective,
    `JFlat.Disk.Transfer.Exterior.first_four,
    `JFlat.Disk.Transfer.Exterior.portsAt_eq,
    `JFlat.Disk.Transfer.Exterior.expand_outer,
    `JFlat.Disk.Transfer.Exterior.listed_eq,
    `JFlat.Disk.Transfer.Exterior.match_iff,
    `JFlat.Disk.Transfer.Table.step,
    `JFlat.Disk.Transfer.Table.read_step,
    `JFlat.Disk.Transfer.Table.read_range,
    `JFlat.Disk.Transfer.Table.pair,
    `JFlat.Disk.Transfer.Table.read_pair,
    `JFlat.Disk.Transfer.Table.splice_form,
    `JFlat.Disk.Transfer.splice_eq,
    `JFlat.Disk.Transfer.SameKeys,
    `JFlat.Disk.Transfer.SameKeys.refl,
    `JFlat.Disk.Transfer.SameKeys.symm,
    `JFlat.Disk.Transfer.SameKeys.move,
    `JFlat.Disk.Transfer.SameKeys.move_ink,
    `JFlat.Disk.Transfer.SameKeys.cancel,
    `JFlat.Disk.Transfer.SameKeys.equiv,
    `JFlat.Disk.Transfer.SameKeys.equiv_ink,
    `JFlat.Disk.Transfer.CutPair.rotate,
    `JFlat.Disk.Transfer.CutPair.rotate_first,
    `JFlat.Disk.Transfer.CutPair.rotate_labels,
    `JFlat.Disk.Transfer.CutPair.atTriple,
    `JFlat.Disk.Transfer.CutPair.rotate_colors,
    `JFlat.Disk.Transfer.CutPair.cut_form,
    `JFlat.Disk.Transfer.CutPair.Split,
    `JFlat.Disk.Transfer.CutPair.split_of_cut,
    `JFlat.Disk.Transfer.CutPair.Split.edges_iff,
    `JFlat.Disk.Transfer.CutPair.Split.colored_iff,
    `JFlat.Disk.Transfer.CutPair.same_keys,
    `JFlat.Disk.Transfer.stepDegree,
    `JFlat.Disk.Transfer.index,
    `JFlat.Disk.Transfer.layout_of,
    `JFlat.Disk.Transfer.code_layout,
    `JFlat.Disk.Transfer.code_iff,
    `JFlat.Disk.Transfer.tile,
    `JFlat.Disk.Transfer.weight,
    `JFlat.Disk.Transfer.nonzero,
    `JFlat.Disk.Transfer.colorRoot,
    `JFlat.Disk.Transfer.local_weight]

@[noinline] private def independentGroup19 : Array Name := #[
    `JFlat.Integral.Tests.away,
    `JFlat.Integral.Tests.read_sum,
    `JFlat.Integral.Tests.missing_coordinate,
    `JFlat.Integral.Tests.intrinsic,
    `JFlat.Integral.same_lattice,
    `JFlat.Disk.W4Index.independent_mod_radical,
    `JFlat.Disk.W4Index.binary_line_eq,
    `JFlat.Disk.W4Index.pairing_quotient,
    `JFlat.Disk.W4Index.incoming_spans,
    `JFlat.Disk.W4Index.KernelComparison,
    `JFlat.Disk.W4Index.kernel_radical,
    `JFlat.Disk.W4Index.Slice.slot,
    `JFlat.Disk.W4Index.Slice.pick,
    `JFlat.Disk.W4Index.Slice.includeOne,
    `JFlat.Disk.W4Index.Slice.incoming,
    `JFlat.Disk.W4Index.Slice.observed,
    `JFlat.Disk.W4Index.Slice.weights,
    `JFlat.Disk.W4Index.Slice.check,
    `JFlat.Disk.W4Index.Slice.shifts,
    `JFlat.Disk.W4Index.Slice.run,
    `JFlat.Disk.W4Index.Slice.Space,
    `JFlat.Disk.W4Index.Slice.extendOne,
    `JFlat.Disk.W4Index.Slice.out,
    `JFlat.Disk.W4Index.Slice.reduced,
    `JFlat.Disk.W4Index.Slice.tests,
    `JFlat.Disk.W4Index.Slice.cols,
    `JFlat.Disk.W4Index.Slice.rOne,
    `JFlat.Disk.W4Index.Slice.cycles,
    `JFlat.Disk.W4Index.Slice.fiberCycles,
    `JFlat.Disk.W4Index.Slice.rad,
    `JFlat.Disk.W4Index.Slice.picked,
    `JFlat.Disk.W4Index.Slice.included,
    `JFlat.Disk.W4Index.Slice.restrict,
    `JFlat.Disk.W4Index.Slice.include_rOne,
    `JFlat.Disk.W4Index.Slice.nonzero,
    `JFlat.Disk.W4Index.Slice.Facts,
    `JFlat.Disk.W4Index.Slice.of_check,
    `JFlat.Disk.W4Index.Slice.grading,
    `JFlat.Disk.W4Index.Slice.skip,
    `JFlat.Disk.W4Index.Slice.degree_one,
    `JFlat.Disk.W4Index.Slice.nullity,
    `JFlat.Disk.W4Index.Slice.dims,
    `JFlat.Disk.W4Index.Slice.independent,
    `JFlat.Disk.W4Index.Slice.vanishes,
    `JFlat.Disk.W4Index.Slice.split_kernel,
    `JFlat.Disk.W4Index.Slice.compare,
    `JFlat.Disk.W4Index.Slice.Piece,
    `JFlat.Disk.W4Index.Slice.empty_piece,
    `JFlat.Disk.W4Index.Slice.slot_injective,
    `JFlat.Disk.W4Index.Slice.read_slot,
    `JFlat.Disk.W4Index.Slice.extend_injective,
    `JFlat.Disk.W4Index.Slice.off_slot,
    `JFlat.Disk.W4Index.Slice.coordinates,
    `JFlat.Disk.W4Index.Slice.polyOut,
    `JFlat.Disk.W4Index.Slice.row,
    `JFlat.Disk.W4Index.Slice.integral_kernel,
    `JFlat.Disk.W4Index.Slice.shift_entry,
    `JFlat.Disk.W4Index.Slice.recover,
    `JFlat.Disk.W4Index.Intrinsic,
    `JFlat.Disk.W4Index.characterize,
    `JFlat.Disk.W4Index.smaller_quotient,
    `JFlat.Disk.W4Index.specialize_unit,
    `JFlat.Disk.W4Index.Slice.gramZero,
    `JFlat.Disk.W4Index.Slice.Smaller,
    `JFlat.Disk.W4Index.Slice.smallerOne,
    `JFlat.Disk.W4Index.Slice.reduce_member,
    `JFlat.Disk.W4Index.Slice.faithful_one,
    `JFlat.Disk.W4Index.Slice.smaller_dimension,
    `JFlat.Disk.W4Index.weightPart,
    `JFlat.Disk.W4Index.weight_coeff,
    `JFlat.Disk.W4Index.weight_product,
    `JFlat.Disk.W4Index.graded_solution,
    `JFlat.Disk.W4Index.Presented,
    `JFlat.Disk.W4Index.pair_list,
    `JFlat.Disk.W4Index.disk_coordinates,
    `JFlat.Disk.W4Index.shorter,
    `JFlat.Disk.W4Index.shorter_mul]

@[noinline] private def independentGroup20 : Array Name := #[
    `JFlat.Disk.MarkedInput.CutTests.Seam.Full,
    `JFlat.Disk.MarkedInput.CutTests.Seam.three,
    `JFlat.Disk.MarkedInput.CutTests.Seam.unique,
    `JFlat.Disk.MarkedInput.CutTests.Seam.around,
    `JFlat.Disk.MarkedInput.CutTests.Seam.full,
    `JFlat.Disk.MarkedInput.CutTests.Seam.Segment,
    `JFlat.Disk.MarkedInput.CutTests.Seam.Segment.same,
    `JFlat.Disk.MarkedInput.CutTests.Seam.agrees,
    `JFlat.Disk.MarkedInput.CutTests.Seam.Node,
    `JFlat.Disk.MarkedInput.CutTests.Seam.Node.stars,
    `JFlat.Disk.MarkedInput.CutTests.Seam.Node.opposite,
    `JFlat.Disk.MarkedInput.CutTests.Seam.Node.even,
    `JFlat.Disk.MarkedInput.CutTests.Seam.nodes,
    `JFlat.Disk.MarkedInput.CutTests.Seam.border,
    `JFlat.Disk.MarkedInput.CutTests.Seam.Visible,
    `JFlat.Disk.MarkedInput.CutTests.Seam.border_iff,
    `JFlat.Disk.MarkedInput.CutTests.Seam.Segment.left,
    `JFlat.Disk.MarkedInput.CutTests.Seam.Segment.right,
    `JFlat.Disk.MarkedInput.CutTests.Seam.Incidence,
    `JFlat.Disk.MarkedInput.CutTests.Seam.Incidence.right_eq,
    `JFlat.Disk.MarkedInput.CutTests.Seam.Incidence.complete,
    `JFlat.Disk.MarkedInput.CutTests.Seam.Incidence.parity,
    `JFlat.Disk.MarkedInput.CutTests.SeamAtlas,
    `JFlat.Disk.MarkedInput.CutTests.SeamAtlas.even,
    `JFlat.Disk.MarkedInput.CutTests.SeamAtlas.no_triple,
    `JFlat.Disk.W4Index.Stars.a,
    `JFlat.Disk.W4Index.Stars.b,
    `JFlat.Disk.W4Index.Stars.c,
    `JFlat.Disk.W4Index.Stars.paint,
    `JFlat.Disk.W4Index.Stars.commonStars,
    `JFlat.Disk.W4Index.Stars.test,
    `JFlat.Disk.W4Index.Stars.run,
    `JFlat.Disk.W4Index.Stars.Facts,
    `JFlat.Disk.W4Index.Stars.dot,
    `JFlat.Disk.MarkedInput.CutTests.Oblique.zero_piece,
    `JFlat.Disk.MarkedInput.CutTests.Oblique.primitive,
    `JFlat.Disk.MarkedInput.CutTests.Oblique.indivisible,
    `JFlat.Disk.MarkedInput.CutTests.Oblique.no_lift,
    `JFlat.ShortFacet.Facet.even,
    `JFlat.ShortFacet.Facet.classify,
    `JFlat.ShortFacet.Counts.total,
    `JFlat.ShortFacet.Counts.identity,
    `JFlat.ShortFacet.Counts.positive,
    `JFlat.ShortFacet.Counts.short,
    `JFlat.ShortFacet.collect,
    `JFlat.ShortFacet.reduce,
    `JFlat.Negative.image,
    `JFlat.Negative.bound,
    `JFlat.Dodecahedron.source_span,
    `JFlat.Dodecahedron.collars_le,
    `JFlat.Dodecahedron.upper,
    `JFlat.Dodecahedron.lattice]

-- Audit declarations by defining module, including private helpers.
set_option maxHeartbeats 0 in
run_cmd do
  let native : Array Name := #[
    `JFlat.Dodecahedron.checked._native.native_decide.ax_1_1,
    `JFlat.c30_replay._native.native_decide.ax_1_1,
    `JFlat.w4_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.W4Index.checked._native.native_decide.ax_1_1,
    `JFlat.Disk.W4Index.Slice.checked._native.native_decide.ax_1_1,
    `JFlat.Disk.W4Index.Stars.checked._native.native_decide.ax_1_1,
    `JFlat.Disk.Points.checked._native.native_decide.ax_1_1,
    `JFlat.Disk.Points.Block.checked._native.native_decide.ax_1_1,
    `JFlat.Disk.Points.parameters._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Radial.VertexLink.all_stars._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.eight_movies._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.eight_links._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.eight_fans._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.all_drawings._native.native_decide.ax_1_1,
    `JFlat.eval_replay._native.native_decide.ax_1_1,
    `JFlat.surface_examples._native.native_decide.ax_1_1,
    `JFlat.torus_witnesses._native.native_decide.ax_1_1,
    `JFlat.kempe_census._native.native_decide.ax_1_1,
    `JFlat.recorded_census._native.native_decide.ax_1_1,
    `JFlat.k33_calculation._native.native_decide.ax_1_1,
    `JFlat.Disk.disk_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.four_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Dart.printed_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Exhaust.exhaust_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Cells.cells_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.cycles_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Interface.interface_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Parity.parity_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.globe_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.polygon_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.charts_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Rays.fans_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Radial.grids_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Radial.stars_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.fixed_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.rims_replay._native.native_decide.ax_1_1,
    `JFlat.Scalar64.scalar_replay._native.native_decide.ax_1_1,
    `JFlat.KCert.rank_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.pairs_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.border_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.double_checked._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.sampled_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.views_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Unbounded.Shell.Joint.Tables.replay._native.native_decide.ax_1_1,
    `JFlat.Disk.MarkedInput.CutTests.Oblique.replay._native.native_decide.ax_1_1]
  let mut nativeFound := 0
  let allowed := native ++ #[`propext, `Classical.choice, `Quot.sound]
  let header := (← getEnv).header
  let mut used : Array Name := #[]
  let mut total : Nat := 0
  let mut proofs : Nat := 0
  let mut modules : Nat := 0
  for modName in header.moduleNames, data in header.moduleData do
    if (`JFlat).isPrefixOf modName then
      modules := modules + 1
      let mut num : Nat := 0
      for ci in data.constants do
        total := total + 1
        if let .axiomInfo _ := ci then
          unless native.contains ci.name do throwError "Unexpected project axiom {ci.name}"
          nativeFound := nativeFound + 1
        if let .thmInfo _ := ci then
          proofs := proofs + 1
          num := num + 1
        for ax in ← collectAxioms ci.name do
          unless allowed.contains ax do throwError "{ci.name} depends on {ax}"
          unless used.contains ax do used := used.push ax
      logInfo m!"{modName} has {num} theorem declarations."
  unless nativeFound == native.size do throwError "Unexpected native check count."
  unless modules == 605 && proofs > 0 do throwError "Unexpected project module or theorem count."
  -- Refuse accidental native dependencies in the general arguments.
  let independent := independentGroup1 ++
    independentGroup2 ++
    independentGroup3 ++
    independentGroup4 ++
    independentGroup5 ++
    independentGroup6 ++
    independentGroup7 ++
    independentGroup8 ++
    independentGroup9 ++
    independentGroup10 ++
    independentGroup11 ++
    independentGroup12 ++
    independentGroup13 ++
    independentGroup14 ++
    independentGroup15 ++
    independentGroup16 ++
    independentGroup17 ++
    independentGroup18 ++
    independentGroup19 ++
    independentGroup20
  for n in independent do
    unless (← getEnv).contains n do throwError "Missing declaration {n}"
    for ax in ← collectAxioms n do
      if native.contains ax then throwError "{n} unexpectedly uses native computation {ax}"
  logInfo m!"Checked {independent.size} named declarations without native dependencies."
  -- Identifying the open marked edges uses the checked drawings.
  -- Enforce the exact dependency set separately from the parity lemma.
  let drawings : Array Name := #[
    `JFlat.Disk.disk_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.charts_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.globe_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.polygon_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.fixed_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.rims_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Radial.grids_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Radial.stars_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Rays.fans_replay._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.eight_links._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.eight_movies._native.native_decide.ax_1_1,
    `JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.all_drawings._native.native_decide.ax_1_1]
  for n in #[`JFlat.Disk.MarkedInput.CutTests.Seam.visible,
             `JFlat.Disk.MarkedInput.CutTests.SeamAtlas.ofSite] do
    unless (← getEnv).contains n do throwError "Missing declaration {n}"
    let required := (← collectAxioms n).filter fun ax => native.contains ax
    unless required.size == drawings.size && drawings.all (fun ax => required.contains ax) do
      throwError "Unexpected marked drawing dependencies for {n}: {required}"
  logInfo m!"Checked the exact set of {drawings.size} marked drawing dependencies for both visibility steps."
  logInfo m!"Checked {modules} modules, {total} declarations, {proofs} theorems. Axioms used {used}."

open JFlat
#print axioms JFlat.rank_sound
#print axioms JFlat.homDim_eq
#print axioms JFlat.chain_sound
#print axioms JFlat.obstruction
#print axioms JFlat.c30_of_check
#print axioms JFlat.c30_certificate
#print axioms JFlat.c30_unit_of_check
#print axioms JFlat.c30_unit
#print axioms JFlat.w4_degree
#print axioms JFlat.extension_line
#print axioms JFlat.ordinary_alternatives
#print axioms JFlat.Matching.fixed_matching
#print axioms JFlat.Matching.exactly_two
#print axioms JFlat.Matching.crossing_charge
#print axioms JFlat.c30_obstruction
#print axioms JFlat.w4_of_check
#print axioms JFlat.w4_certificate
#print axioms JFlat.w4_two_cases
#print axioms JFlat.arbitrary_testers
#print axioms JFlat.ordinary_quotient
#print axioms JFlat.evaluation_injective
#print axioms JFlat.lattice_monotonicity
#print axioms JFlat.pure_exponents
#print axioms JFlat.index_one
#print axioms JFlat.lift_injective
#print axioms JFlat.unique_extension
#print axioms JFlat.radical_alternatives
#print axioms JFlat.completeIntersection
#print axioms JFlat.flip_parity
#print axioms JFlat.k33_rank
#print axioms JFlat.c30_replay
#print axioms JFlat.w4_replay
#print axioms JFlat.eval_replay
#print axioms JFlat.surface_examples
#print axioms JFlat.torus_witnesses
#print axioms JFlat.kempe_census
#print axioms JFlat.recorded_census
#print axioms JFlat.k33_calculation
#print axioms JFlat.Boundary.class_eq
#print axioms JFlat.Boundary.pullback_bound
#print axioms JFlat.Boundary.saturation
#print axioms JFlat.Boundary.gram_pullback
#print axioms JFlat.Saddle.respects
#print axioms JFlat.Saddle.recover
#print axioms JFlat.transport_corner
#print axioms JFlat.Diagram.descend_chain
#print axioms JFlat.Disk.sound
#print axioms JFlat.Disk.consume
#print axioms JFlat.Disk.support_of_descend
#print axioms JFlat.Disk.assembly_collars
#print axioms JFlat.Disk.extension_iff
#print axioms JFlat.Disk.extension_unique
#print axioms JFlat.Disk.audit_sound
#print axioms JFlat.Disk.constant_term
#print axioms JFlat.Disk.construct
#print axioms JFlat.Disk.block_read
#print axioms JFlat.Disk.identify
#print axioms JFlat.Disk.no_zero_cycles
#print axioms JFlat.Disk.piece_eq
#print axioms JFlat.Disk.Roots.parameters
#print axioms JFlat.Disk.Roots.exponent
#print axioms JFlat.Disk.Roots.add
#print axioms JFlat.Disk.Roots.mul
#print axioms JFlat.Disk.Roots.dot
#print axioms JFlat.Disk.Roots.recover_bit
#print axioms JFlat.Disk.Roots.Law.character
#print axioms JFlat.Disk.free_reduction
#print axioms JFlat.Disk.integral_raw
#print axioms JFlat.Disk.invariant
#print axioms JFlat.Disk.marked_assembly
#print axioms JFlat.Disk.marked_coloring
#print axioms JFlat.Disk.disk_replay
#print axioms JFlat.Disk.four_replay
#print axioms JFlat.Disk.actual_frames
#print axioms JFlat.Disk.c30_ordinary
#print axioms JFlat.Disk.c30_no_intertwining
#print axioms JFlat.Disk.w4_ordinary_cases
#print axioms JFlat.Disk.w4_zero_slice
#print axioms JFlat.Disk.Dart.printed_replay
#print axioms JFlat.Disk.Dart.orientation
#print axioms JFlat.Disk.Dart.realizes
#print axioms JFlat.Disk.Dart.w4_printed
#print axioms JFlat.Disk.Exhaust.local_iff
#print axioms JFlat.Disk.Exhaust.walk_complete
#print axioms JFlat.Disk.Exhaust.verify_sound
#print axioms JFlat.Disk.Exhaust.key_iff
#print axioms JFlat.Disk.Exhaust.number_bijective
#print axioms JFlat.PL.disk_inj
#print axioms JFlat.PL.disk_boundary
#print axioms JFlat.PL.theta_boundary
#print axioms JFlat.PL.theta_contact
#print axioms JFlat.PL.square_boundary
#print axioms JFlat.PL.square_contact
#print axioms JFlat.PL.Tetra.in_tetrahedron
#print axioms JFlat.PL.Tetra.boundary
#print axioms JFlat.PL.Tetra.unique
#print axioms JFlat.PL.Tetra.intersection
#print axioms JFlat.PL.Tetra.apex
#print axioms JFlat.PL.Tetra.projection
#print axioms JFlat.PL.sew
#print axioms JFlat.PL.placement
#print axioms JFlat.PL.placement_height
#print axioms JFlat.PL.consecutive
#print axioms JFlat.PL.Stack.exact_gluing
#print axioms JFlat.PL.Stack.stack_injective
#print axioms JFlat.PL.Triod.injective
#print axioms JFlat.PL.Triod.image
#print axioms JFlat.PL.Triod.boundary_strip
#print axioms JFlat.PL.Triod.colored_strip
#print axioms JFlat.PL.Tetra.diamond_injective
#print axioms JFlat.PL.Tetra.diamond_range
#print axioms JFlat.PL.Tetra.boundary_diamond
#print axioms JFlat.PL.Tetra.four_pages
#print axioms JFlat.PL.Tetra.retained_pages
#print axioms JFlat.PL.Tetra.colored_diamond
#print axioms JFlat.Disk.Roots.power
#print axioms JFlat.Disk.Roots.inverse_squares
#print axioms JFlat.Disk.Roots.weight
#print axioms JFlat.Disk.quotient_basis
#print axioms JFlat.Disk.homogeneous_cycle
#print axioms JFlat.Disk.graded_corner
#print axioms JFlat.Disk.profile_of_data
#print axioms JFlat.Disk.Interface.move_eq
#print axioms JFlat.Disk.Roots.factor
#print axioms JFlat.Disk.Roots.folded
#print axioms JFlat.Disk.Roots.saddle_action
#print axioms JFlat.Disk.Roots.full_eq
#print axioms JFlat.Disk.Roots.compatible
#print axioms JFlat.Disk.Roots.law
#print axioms JFlat.Disk.Roots.expression
#print axioms JFlat.Disk.Roots.observe
#print axioms JFlat.Disk.Roots.Glue.rules
#print axioms JFlat.Disk.Roots.RealizesField.geometric
#print axioms JFlat.Disk.Exhaust.exhaust_replay
#print axioms JFlat.Disk.Cells.cells_replay
#print axioms JFlat.Disk.cycles_replay
#print axioms JFlat.Disk.Interface.interface_replay
#print axioms JFlat.Disk.Exhaust.marked_counts
#print axioms JFlat.Disk.Exhaust.color_reduction
#print axioms JFlat.Disk.Cells.arbitrary_boundary
#print axioms JFlat.PL.marked_placement
#print axioms JFlat.Disk.Roots.all_weights
#print axioms JFlat.Disk.c30_degrees
#print axioms JFlat.Disk.w4_degrees
#print axioms JFlat.Disk.Roots.field_c30
#print axioms JFlat.Disk.Roots.field_w4
#print axioms JFlat.Disk.Spherical.globe_replay
#print axioms JFlat.Disk.Spherical.polygon_replay
#print axioms JFlat.Disk.Spherical.charts_replay
#print axioms JFlat.Disk.Spherical.Rays.fans_replay
#print axioms JFlat.Disk.Spherical.Radial.grids_replay
#print axioms JFlat.Disk.Spherical.Radial.stars_replay
#print axioms JFlat.Disk.Spherical.marked_atlas
#print axioms JFlat.Disk.Spherical.extra_atlas
#print axioms JFlat.Disk.Spherical.marked_placement
#print axioms JFlat.Disk.Spherical.extra_placement
#print axioms JFlat.Disk.Spherical.marked_incidence
#print axioms JFlat.Disk.Spherical.marked_evaluation
#print axioms JFlat.Disk.Spherical.Atlas.Placed.counts
#print axioms JFlat.Disk.Spherical.Radial.Spatial.bijective
#print axioms JFlat.Disk.Spherical.Radial.Spatial.embedded
#print axioms JFlat.Disk.Spherical.spatial_evaluation
#print axioms JFlat.Disk.Spherical.Radial.Spatial.complement
#print axioms JFlat.Disk.Spherical.marked_spatial_atlas
#print axioms JFlat.PL.closed_sew
#print axioms JFlat.PL.Tetra.page_compact
#print axioms JFlat.PL.template_embedding
#print axioms JFlat.PL.Surface.join_point
#print axioms JFlat.PL.Surface.embedded
#print axioms JFlat.PL.Band.contact
#print axioms JFlat.PL.Band.entire_join
#print axioms JFlat.PL.Band.stack
#print axioms JFlat.PL.Chart.overlap
#print axioms JFlat.PL.Chart.collar
#print axioms JFlat.PL.Cap.contact
#print axioms JFlat.PL.Cap.filling
#print axioms JFlat.PL.Circle.homeo
#print axioms JFlat.PL.Cap.diskHomeo
#print axioms JFlat.PL.Cap.cap_boundary
#print axioms JFlat.PL.Plan.build
#print axioms JFlat.PL.Plan.embedding
#print axioms JFlat.PL.Atlas.realize
#print axioms JFlat.PL.Band.product_near_roof
#print axioms JFlat.PL.Plan.closed_double
#print axioms JFlat.PL.Polyhedral.axis_image
#print axioms JFlat.PL.prism
#print axioms JFlat.PL.fan
#print axioms JFlat.PL.Move.flat
#print axioms JFlat.PL.Band.stack_flat
#print axioms JFlat.PL.Plan.built_flat
#print axioms JFlat.PL.Plan.polyhedral_double
#print axioms JFlat.PL.PolygonAtlas.realize
#print axioms JFlat.PL.BallMap.model
#print axioms JFlat.PL.BallMap.extend
#print axioms JFlat.PL.BallMap.on_ray
#print axioms JFlat.PL.BallMap.on_sphere
#print axioms JFlat.PL.BallMap.on_sector
#print axioms JFlat.PL.BallMap.transport
#print axioms JFlat.PL.BallMap.bounded
#print axioms JFlat.PL.BallMap.extent
#print axioms JFlat.PL.BallMap.inside
#print axioms JFlat.PL.BallMap.exact_trace
#print axioms JFlat.PL.BallMap.in_ball
#print axioms JFlat.PL.BallMap.common
#print axioms JFlat.PL.BallMap.marked
#print axioms JFlat.Disk.Roots.undo
#print axioms JFlat.Disk.Roots.closed_formula
#print axioms JFlat.Disk.Roots.join_term
#print axioms JFlat.Disk.Roots.gluing
#print axioms JFlat.Disk.Roots.cut_formula
#print axioms JFlat.Disk.Roots.middle_formula
#print axioms JFlat.Disk.Roots.CutData.single
#print axioms JFlat.Disk.Roots.CutData.close
#print axioms JFlat.Disk.Roots.CutData.evaluation
#print axioms JFlat.Disk.Roots.MiddleData.push
#print axioms JFlat.Disk.Roots.DiskData.disk
#print axioms JFlat.Disk.Roots.Incidence.read
#print axioms JFlat.Disk.Roots.DrawingData.disks
#print axioms JFlat.Disk.Roots.Attachment.glue
#print axioms JFlat.Disk.Roots.Drawings.field
#print axioms JFlat.Disk.Roots.disk_parity
#print axioms JFlat.Disk.Roots.saddle_parity
#print axioms JFlat.Disk.Roots.seam_even
#print axioms JFlat.Disk.Roots.disk_entries
#print axioms JFlat.Disk.Roots.direct_pair
#print axioms JFlat.Disk.Roots.all_direct
#print axioms JFlat.Disk.Roots.filter_sum
#print axioms JFlat.Disk.Roots.gram_sum
#print axioms JFlat.Disk.Roots.image_sum
#print axioms JFlat.Disk.Roots.blocks
#print axioms JFlat.Disk.Roots.printed_sum
#print axioms JFlat.Disk.Scalar4.codes
#print axioms JFlat.PL.marked_tower
#print axioms JFlat.PL.PolygonAtlas.marked_double
#print axioms JFlat.Disk.Parity.parity_replay
#print axioms JFlat.Disk.Roots.direct_c30
#print axioms JFlat.Disk.Roots.direct_w4
#print axioms JFlat.Disk.Roots.blocks_c30
#print axioms JFlat.Disk.Roots.blocks_w4
#print axioms JFlat.Disk.Roots.raw_sum
#print axioms JFlat.Disk.Roots.printed_w4
#print axioms JFlat.Disk.Scalar4.closed_tables
#print axioms JFlat.Disk.Roots.embedded_c30
#print axioms JFlat.Disk.Roots.embedded_w4
#print axioms JFlat.Scalar64.arithmetic
#print axioms JFlat.Scalar64.primitive
#print axioms JFlat.KCert.rank
#print axioms JFlat.Denominator.value
#print axioms JFlat.Denominator.nonpolynomial
#print axioms JFlat.Heawood.sign_parity
#print axioms JFlat.Heawood.one_row
#print axioms JFlat.Heawood.many_rows
#print axioms JFlat.Symmetries.fixes_quotient
#print axioms JFlat.Disk.Spherical.Fixed.Common.closed_pair
#print axioms JFlat.Disk.Spherical.Fixed.marked_closure
#print axioms JFlat.Disk.Spherical.Fixed.marked_half_evaluation
#print axioms JFlat.Disk.Spherical.Fixed.marked_dot
#print axioms JFlat.Disk.Spherical.Fixed.border_replay
#print axioms JFlat.Disk.Spherical.Fixed.double_checked
#print axioms JFlat.Disk.Spherical.Fixed.sampled_replay
#print axioms JFlat.Disk.Spherical.Fixed.marked_closed_sum
#print axioms JFlat.Disk.Spherical.Fixed.Cut.split
#print axioms JFlat.Disk.Spherical.Fixed.grams_c30
#print axioms JFlat.Disk.Spherical.Fixed.grams_w4
#print axioms JFlat.Disk.Spherical.Fixed.marked_in_ball
#print axioms JFlat.Disk.Spherical.Fixed.marked_reflection
#print axioms JFlat.Disk.Spherical.Fixed.views_replay
#print axioms JFlat.Disk.Spherical.Fixed.marked_planar
#print axioms JFlat.Disk.Middle.extension
#print axioms JFlat.Disk.Spherical.Fixed.images_c30
#print axioms JFlat.Disk.Spherical.Fixed.images_w4
#print axioms JFlat.Disk.Spherical.Fixed.marked_flat_double
#print axioms JFlat.Disk.Spherical.Fixed.marked_collared_sum
#print axioms JFlat.Disk.Spherical.Fixed.Cut.plane_split
#print axioms JFlat.Disk.Spherical.Fixed.planar_c30
#print axioms JFlat.Disk.Spherical.Fixed.planar_w4
#print axioms JFlat.Disk.Spherical.Fixed.Cut.incident_iff
#print axioms JFlat.Disk.Spherical.Fixed.Retain.alternating
#print axioms JFlat.Disk.Spherical.Fixed.Cut.observed_eq
#print axioms JFlat.Disk.Spherical.Fixed.Supported.observed_dots
#print axioms JFlat.Disk.Spherical.Fixed.direct_c30
#print axioms JFlat.Disk.Spherical.Fixed.direct_w4
#print axioms JFlat.Join.no_iteration
#print axioms JFlat.Join.denominator
#print axioms JFlat.Ribbon.corner_labels
#print axioms JFlat.Ribbon.reverse_heawood
#print axioms JFlat.KRows.ports
#print axioms JFlat.KRows.outside
#print axioms JFlat.KRows.at_X
#print axioms JFlat.KRows.at_Y
#print axioms JFlat.SignedLinks.extending
#print axioms JFlat.SignedLinks.product_consistent
#print axioms JFlat.SignedLinks.no_global_assignment
#print axioms JFlat.MatchingExtension.matching_iff
#print axioms JFlat.MatchingExtension.Grid.torus_extension
#print axioms JFlat.Disk.Spherical.Germ.sound
#print axioms JFlat.Disk.Spherical.Site.atlas_incidence
#print axioms JFlat.Disk.Spherical.Germ.Bicolor.bicolored
#print axioms JFlat.Disk.Spherical.SiteColor.atlas_legal
#print axioms JFlat.Disk.Spherical.SiteColor.chi_sites
#print axioms JFlat.Disk.FaceDegree.word
#print axioms JFlat.Disk.Roots.monomial
#print axioms JFlat.Disk.Spherical.Fixed.constants_c30
#print axioms JFlat.Disk.Spherical.Fixed.constants_w4
#print axioms JFlat.Disk.Spherical.Fixed.Slide.reflection
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.fromClosed
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewing.adjoint
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Assembly.evidence
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.c30
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.w4
#print axioms JFlat.Disk.Spherical.Fixed.Common.halfParts
#print axioms JFlat.Disk.Spherical.Fixed.Common.half_point
#print axioms JFlat.Disk.Spherical.Fixed.Aligned.incoming_iff
#print axioms JFlat.Disk.Spherical.Fixed.Aligned.incomingTerms
#print axioms JFlat.Disk.Spherical.Fixed.Aligned.halfCards_eq
#print axioms JFlat.Disk.Spherical.Fixed.Aligned.body_traced
#print axioms JFlat.Disk.Spherical.Fixed.Supported.records_eq
#print axioms JFlat.Disk.Spherical.Fixed.Supported.homogeneous
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Stack.paste
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Stack.cutEquiv
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Stack.once
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Stack.sites_read
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Stack.observed_eq
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.TripleDots.Marking.representative
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Placed.w4_lifts
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.RawCovers.covers
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.w4_of_raw_span
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Body.Track.cards
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Body.Track.graded
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.cuts
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.weights
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.evaluate
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.marking
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.place
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.gram
#print axioms JFlat.Integral.binary
#print axioms JFlat.Integral.split
#print axioms JFlat.Integral.divides
#print axioms JFlat.Integral.constant_one
#print axioms JFlat.Integral.square_index
#print axioms JFlat.Integral.index
#print axioms JFlat.Integral.onto
#print axioms JFlat.Integral.faithful
#print axioms JFlat.Integral.faithful_zero
#print axioms JFlat.Integral.factor
#print axioms JFlat.Integral.factors
#print axioms JFlat.Integral.dual_killed
#print axioms JFlat.Integral.radical
#print axioms JFlat.Integral.Replaced.numerator
#print axioms JFlat.Integral.Replaced.unchanged
#print axioms JFlat.Integral.Replaced.range
#print axioms JFlat.Integral.Replaced.proper
#print axioms JFlat.Integral.Replaced.all_multiples
#print axioms JFlat.Integral.Replaced.classes
#print axioms JFlat.Integral.Replaced.generate
#print axioms JFlat.Integral.Replaced.image
#print axioms JFlat.Integral.replace
#print axioms JFlat.Integral.dependency
#print axioms JFlat.Integral.two_coordinates
#print axioms JFlat.Integral.singular_column
#print axioms JFlat.Integral.alternatives
#print axioms JFlat.Integral.Tests.read
#print axioms JFlat.Integral.Tests.detect
#print axioms JFlat.Integral.Tests.support
#print axioms JFlat.Integral.Tests.separate
#print axioms JFlat.Integral.Tests.quotient_weight
#print axioms JFlat.Integral.Tests.kept
#print axioms JFlat.Integral.Tests.removed
#print axioms JFlat.Integral.Tests.member
#print axioms JFlat.Integral.Tests.count
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.FreeData.specializes
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.FreeData.pullback
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.FreeData.reduced
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.FreeData.evaluation
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.FreeData.graded
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.FreeData.zero
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.FreeData.plus
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.FreeData.shift
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.FreeData.times
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.FreeData.represent
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.FreeData.inE
#print axioms JFlat.GradedDet.entry
#print axioms JFlat.GradedDet.permutation_product
#print axioms JFlat.GradedDet.det_formula
#print axioms JFlat.GradedDet.det_eq_X_pow_of_isUnit
#print axioms JFlat.GradedDet.det_eq_X_pow
#print axioms JFlat.GradedDet.eval_one
#print axioms JFlat.GradedDet.det_pairing
#print axioms JFlat.GradedDet.character_block
#print axioms JFlat.GradedDet.Block.det
#print axioms JFlat.GradedDet.w4
#print axioms JFlat.Disk.W4Index.checked
#print axioms JFlat.Disk.W4Index.read_mon
#print axioms JFlat.Disk.W4Index.entry
#print axioms JFlat.Disk.W4Index.coeff
#print axioms JFlat.Disk.W4Index.block
#print axioms JFlat.Disk.W4Index.of_check
#print axioms JFlat.Disk.W4Index.data
#print axioms JFlat.Disk.W4Index.determinants
#print axioms JFlat.Disk.W4Index.null
#print axioms JFlat.Disk.W4Index.actual
#print axioms JFlat.Disk.W4Index.placement
#print axioms JFlat.Disk.W4Index.graded_alternatives
#print axioms JFlat.Disk.W4Index.negative
#print axioms JFlat.Disk.W4Index.twenty
#print axioms JFlat.Disk.W4Index.upper
#print axioms JFlat.Disk.W4Index.exhaust
#print axioms JFlat.Disk.W4Index.congruence
#print axioms JFlat.Disk.W4Index.unimodular
#print axioms JFlat.Disk.W4Index.constant
#print axioms JFlat.Disk.W4Index.rank_congruence
#print axioms JFlat.Disk.W4Index.lattice
#print axioms JFlat.Disk.W4Index.faithful_columns
#print axioms JFlat.Disk.W4Index.read_id
#print axioms JFlat.Disk.W4Index.readAt_total
#print axioms JFlat.Disk.W4Index.read_column
#print axioms JFlat.Disk.W4Index.selected_independent
#print axioms JFlat.Disk.W4Index.gen_eq
#print axioms JFlat.Disk.W4Index.selected_sub
#print axioms JFlat.Disk.W4Index.off
#print axioms JFlat.Disk.W4Index.proj_col
#print axioms JFlat.Disk.W4Index.generator_grade
#print axioms JFlat.Disk.W4Index.spans
#print axioms JFlat.Disk.W4Index.degree_count
#print axioms JFlat.Disk.W4Index.encode_injective
#print axioms JFlat.Disk.W4Index.same_lists
#print axioms JFlat.Disk.W4Index.transport
#print axioms JFlat.Disk.W4Index.lift
#print axioms JFlat.Disk.W4Index.undivided
#print axioms JFlat.Disk.W4Index.Stage.descend
#print axioms JFlat.Disk.W4Index.calculate
#print axioms JFlat.Disk.W4Index.weights
#print axioms JFlat.Disk.W4Index.ordinary
#print axioms JFlat.Disk.W4Index.vanish
#print axioms JFlat.Disk.W4Index.invariant
#print axioms JFlat.Disk.W4Index.Evaluations.mono
#print axioms JFlat.Disk.W4Index.Evaluations.orthogonal
#print axioms JFlat.Disk.W4Index.Evaluations.disjoint
#print axioms JFlat.Disk.W4Index.Evaluations.killed
#print axioms JFlat.Disk.W4Index.Evaluations.transfer
#print axioms JFlat.Disk.W4Index.Evaluations.generators
#print axioms JFlat.Disk.W4Index.Evaluations.twoPoint
#print axioms JFlat.Disk.Notebook.marked_edge
#print axioms JFlat.Disk.Notebook.faces
#print axioms JFlat.Disk.Notebook.ports
#print axioms JFlat.Disk.Notebook.from_source
#print axioms JFlat.Disk.MarkedInput.w_notebook
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.ungroup
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.read_dots
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.read_sum
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.polynomial
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Stack.finite_parts
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Stack.bounded
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Stack.close
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.external_iff
#print axioms JFlat.Disk.Spherical.Radial.VertexLink.point
#print axioms JFlat.Disk.Spherical.Fixed.Supported.projected_links
#print axioms JFlat.Disk.Spherical.Fixed.Supported.collar_links
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.universal
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.coordinates
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.bound
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.detect
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.solve
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.basis
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.finite_rank
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.bounded
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.minor_formula
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.unit_dot
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw.bound_minor
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.realize_tester
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.disk_chart
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.geometric
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.apply_closed
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.four_closed
#print axioms JFlat.Disk.MarkedInput.Theory.c_profile
#print axioms JFlat.Disk.MarkedInput.Theory.w_profile
#print axioms JFlat.Disk.MarkedInput.Theory.w_graded
#print axioms JFlat.Disk.MarkedInput.Theory.profile
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.specialize
#print axioms JFlat.Disk.MarkedInput.of_residues
#print axioms JFlat.Disk.MarkedInput.graded_c30
#print axioms JFlat.Disk.MarkedInput.graded_w4
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.exterior
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.drawing
#print axioms JFlat.Disk.MarkedInput.c_count
#print axioms JFlat.Disk.MarkedInput.w_count
#print axioms JFlat.Disk.MarkedInput.c_rows
#print axioms JFlat.Disk.MarkedInput.w_rows
#print axioms JFlat.Disk.MarkedInput.unit_lower
#print axioms JFlat.Disk.MarkedInput.from_zero
#print axioms JFlat.Disk.MarkedInput.from_unit
#print axioms JFlat.Disk.MarkedInput.Laws.c_ranks
#print axioms JFlat.Disk.MarkedInput.Laws.w_ranks
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.turns
#print axioms JFlat.Disk.MarkedInput.Theory.x_rank
#print axioms JFlat.Disk.MarkedInput.Theory.classify
#print axioms JFlat.Disk.MarkedInput.Theory.w4
#print axioms JFlat.Disk.MarkedInput.Laws.c30
#print axioms JFlat.Disk.MarkedInput.Laws.w4
#print axioms JFlat.Disk.MarkedInput.c_drawings
#print axioms JFlat.Disk.MarkedInput.w_drawings
#print axioms JFlat.Disk.MarkedInput.marked_squares
#print axioms JFlat.Disk.MarkedInput.c_generated
#print axioms JFlat.Disk.MarkedInput.w_generated
#print axioms JFlat.Disk.MarkedInput.active
#print axioms JFlat.Disk.MarkedInput.All.corners
#print axioms JFlat.Disk.MarkedInput.c_corners
#print axioms JFlat.Disk.MarkedInput.w_corners
#print axioms JFlat.Disk.MarkedInput.contains
#print axioms JFlat.Disk.MarkedInput.Theory.same_diagram
#print axioms JFlat.Disk.MarkedInput.Theory.c30
#print axioms JFlat.Disk.MarkedInput.c30
#print axioms JFlat.Disk.MarkedInput.w4
#print axioms JFlat.Disk.MarkedInput.section_five
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.large
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.at_var
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.symmetric
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.marks
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.cancel_power
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.sep
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.delta
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.nonvanishing
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.evaluate
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.polynomiality
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.Weight.variable_one
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.Weight.add
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.Weight.mul
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.Weight.pow
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.Weight.coefficient
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.Weight.sum
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.one
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.two
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.three
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.denom
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.pigment_weight
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.twice
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.total
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.select
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.homogeneous
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.uniform_sheet
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.of_symmetric
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Stack.three_interfaces
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Stack.stack_degree
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Stack.uniform
#print axioms JFlat.Disk.Correspondence.agree
#print axioms JFlat.Disk.Correspondence.descends
#print axioms JFlat.Disk.Correspondence.read
#print axioms JFlat.Disk.Correspondence.back
#print axioms JFlat.Disk.Correspondence.represents
#print axioms JFlat.Disk.Correspondence.commute
#print axioms JFlat.Disk.Correspondence.pieces
#print axioms JFlat.Disk.Correspondence.dimension
#print axioms JFlat.Disk.Correspondence.apply_match
#print axioms JFlat.Disk.Correspondence.range
#print axioms JFlat.Disk.Correspondence.image_iff
#print axioms JFlat.Disk.Correspondence.kernel
#print axioms JFlat.Disk.Correspondence.edges_map
#print axioms JFlat.Disk.Correspondence.corner
#print axioms JFlat.Disk.Correspondence.graded_cycles
#print axioms JFlat.Disk.Correspondence.exact_at
#print axioms JFlat.Disk.MarkedInput.Presents.ordinary
#print axioms JFlat.Disk.MarkedInput.Presents.profile
#print axioms JFlat.Disk.MarkedInput.Presents.c30
#print axioms JFlat.Disk.MarkedInput.Presents.w4
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Built.graded
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Assembled.uniform
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.ClosedKR.evaluate
#print axioms JFlat.Disk.MarkedInput.c30_invariant
#print axioms JFlat.Disk.MarkedInput.w4_invariant
#print axioms JFlat.Disk.MarkedInput.section_five_from_KR
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.across
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.joint
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Stack.joint_at_lid
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.joint_at_floor
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.collared
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Built.collared
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Built.sewing
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Assembled.chart
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.all_drawings
#print axioms JFlat.Disk.Points.realize_degree
#print axioms JFlat.Disk.Points.realize_entry
#print axioms JFlat.Disk.Points.words_range
#print axioms JFlat.Disk.Points.Data.dim
#print axioms JFlat.Disk.Points.Data.span_eq
#print axioms JFlat.Disk.Points.Data.low_eq
#print axioms JFlat.Disk.Points.Data.move_dim
#print axioms JFlat.Disk.Points.Data.regular
#print axioms JFlat.Disk.Points.Data.evaluations
#print axioms JFlat.Disk.Points.times_eq
#print axioms JFlat.Disk.Points.checked
#print axioms JFlat.Disk.Points.at_unit
#print axioms JFlat.Disk.Points.at_origin
#print axioms JFlat.Disk.Points.Expansion.law
#print axioms JFlat.Disk.Points.Expansion.observed
#print axioms JFlat.Disk.Points.rank_of_left
#print axioms JFlat.Disk.Points.col_rank
#print axioms JFlat.Disk.Points.gram
#print axioms JFlat.Disk.Points.compressed
#print axioms JFlat.Disk.Points.sound
#print axioms JFlat.Disk.Points.of_check
#print axioms JFlat.Disk.Points.actual
#print axioms JFlat.Disk.Points.parameters
#print axioms JFlat.Disk.Points.read
#print axioms JFlat.Disk.Points.nonzero
#print axioms JFlat.Disk.Points.attach
#print axioms JFlat.Disk.Points.rectangle
#print axioms JFlat.Disk.Points.split
#print axioms JFlat.Disk.Points.color_y
#print axioms JFlat.Disk.Points.closed_y
#print axioms JFlat.Disk.Spherical.Radial.VertexLink.all_stars
#print axioms JFlat.Disk.Spherical.Radial.VertexLink.marked_stars
#print axioms JFlat.Disk.Spherical.Radial.VertexLink.exact_flags
#print axioms JFlat.Disk.Spherical.Radial.VertexLink.classify
#print axioms JFlat.Disk.Spherical.Radial.VertexLink.singular_iff
#print axioms JFlat.Disk.Spherical.Radial.VertexLink.local_of_check
#print axioms JFlat.Disk.Spherical.Radial.VertexLink.marked_local
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.has_projected
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.rim_of_support
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Registered.properties
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sources.includes
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sources.add
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sources.closed
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.disk_residues
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Registered.residues
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sources.ParityOK.even
#print axioms JFlat.Disk.MarkedInput.Geometry.parity
#print axioms JFlat.Disk.StateDegree.placed
#print axioms JFlat.Disk.StateDegree.Cycles.exact
#print axioms JFlat.Disk.StateDegree.represented
#print axioms JFlat.Disk.StateDegree.member
#print axioms JFlat.Disk.StateDegree.commute
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Tester.Cells.degree
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Tester.colorings
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Tester.graded
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Tester.trace
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Tester.place
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.regular_locus
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.triangles
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.neighborhoods
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.vertices
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.edges
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.faces
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.central
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.attachment
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.cells
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.eight_movies
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.seams
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.eight_links
#print axioms JFlat.Disk.MarkedInput.c_realized
#print axioms JFlat.Disk.MarkedInput.w_realized
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.bijective
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.records
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.graded
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.sewing
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.Divides
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.factor_ne
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.denominator_ne
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.Divides.unique
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.quotient
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.ordinary
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.quotient_eq
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.origin
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.project_at_zero
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.formula
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.direct
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Family.two_points
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.elem
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.insertElems
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.bump
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.bump_sum
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.express
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.emb
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.var
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.emb_inj
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.poles
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.cancel
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.rational
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.clear
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.polynomial_iff
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.ClosedFormula
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.standard
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR.at_zero
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Segment
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Triangle
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.support
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.star
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.singular
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.regular
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.star_iff
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.covered
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.present
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.compact
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.polyhedral
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.tile_regular
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.owner
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.incident
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.onto
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.finite
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.seams
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.Proper
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.retained
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.closed
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.regular_iff
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.singular_in
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.surface
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.constant
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.label
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.labelled
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.number
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.euler
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.cells
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.singular_closed
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.face_label
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.tiles_map
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.counts
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.alternating
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.total
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.singular_count
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.retained_count
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.subcomplex
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.OnLid
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.directions
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.Sides
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.LinkAt
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.isolate
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.local_star
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.lonely
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Drawing.tester
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Drawing.degree
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Drawing.coloring
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Drawing.count
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.all
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.enters
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.History.register
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.covers
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.forget
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.onto
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.traced
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.sheet
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.assembled
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.boundary
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.FormulaAt
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.formula
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.input
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.pair
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.relation
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.expansion
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.graded
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.weights
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.two_points
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.forward
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.backward
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.joints
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.slide
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.saddle
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.matching
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.shifts
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.laws
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.square
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.grading
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.compare
#print axioms JFlat.Disk.MarkedInput.ordinary_c30
#print axioms JFlat.Disk.MarkedInput.ordinary_w4
#print axioms JFlat.Disk.MarkedInput.WPoints
#print axioms JFlat.Disk.MarkedInput.ordinary_points
#print axioms JFlat.Disk.MarkedInput.cellular_squares
#print axioms JFlat.Disk.Spherical.Fixed.chosen
#print axioms JFlat.Disk.Spherical.Fixed.closure_chosen
#print axioms JFlat.Disk.Spherical.Fixed.band_inside
#print axioms JFlat.Disk.Spherical.Fixed.chosen_moved
#print axioms JFlat.Disk.Spherical.Fixed.band_join
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Body.traceSet
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Body.retained
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Body.retained_closed
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Body.contained
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Body.vertical
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Body.project
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Body.intersection
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Stack.retained_union
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Stack.retained_inter
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.retained_union
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.retained_inter
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.midpoint
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.realEuler
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.retained
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.active_iff
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.real_count
#print axioms JFlat.Disk.Spherical.Fixed.Aligned.keepPages
#print axioms JFlat.Disk.Spherical.Fixed.Aligned.closed_pages
#print axioms JFlat.Disk.Spherical.Fixed.Aligned.dense
#print axioms JFlat.Disk.Spherical.Fixed.Aligned.retained_pages
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Body.squeeze
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Body.continuous_squeeze
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Body.squeeze_zero
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Body.stationary
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Body.end_map
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Body.regular_squeeze
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Body.preserves
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Body.preserves_closed
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Body.retract
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.pages
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.core
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.film_count
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Counted
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.principal
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.initial_count
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.named
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.attach_count
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.History.counted
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.CountedSheet
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.counted
#print axioms JFlat.Disk.Samples.columns
#print axioms JFlat.Disk.Samples.minor
#print axioms JFlat.Disk.Samples.extend
#print axioms JFlat.Disk.StateDegree.raw
#print axioms JFlat.Disk.StateDegree.asState
#print axioms JFlat.Disk.StateDegree.testOn
#print axioms JFlat.Disk.StateDegree.restrictTo
#print axioms JFlat.Disk.StateDegree.block
#print axioms JFlat.Disk.StateDegree.column
#print axioms JFlat.Disk.StateDegree.rank_bound
#print axioms JFlat.Disk.StateDegree.separate
#print axioms JFlat.Disk.StateDegree.rep
#print axioms JFlat.Disk.StateDegree.sample_rank
#print axioms JFlat.Disk.MarkedInput.binaryMatrix
#print axioms JFlat.Disk.MarkedInput.fieldMatrix
#print axioms JFlat.Disk.MarkedInput.entrywise
#print axioms JFlat.Disk.MarkedInput.MatrixAgreement
#print axioms JFlat.Disk.MarkedInput.agreement
#print axioms JFlat.Disk.MarkedInput.Sharp
#print axioms JFlat.Disk.MarkedInput.two_point_rank
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Checked
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.AtCorner
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Occurs
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Coverage
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.corner
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.coverage
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.ClosedInput
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.use_closed
#print axioms JFlat.Disk.MarkedInput.geometric_squares
#print axioms JFlat.Disk.Points.Block.wordsAt
#print axioms JFlat.Disk.Points.Block.Lists
#print axioms JFlat.Disk.Points.Block.lists
#print axioms JFlat.Disk.Points.Block.Pick
#print axioms JFlat.Disk.Points.Block.propose
#print axioms JFlat.Disk.Points.Block.cut
#print axioms JFlat.Disk.Points.Block.liftBits
#print axioms JFlat.Disk.Points.Block.source
#print axioms JFlat.Disk.Points.Block.test
#print axioms JFlat.Disk.Points.Block.sourceIndex
#print axioms JFlat.Disk.Points.Block.testIndex
#print axioms JFlat.Disk.Points.Block.extract
#print axioms JFlat.Disk.Points.Block.witness
#print axioms JFlat.Disk.Points.Block.spanning
#print axioms JFlat.Disk.Points.Block.compare
#print axioms JFlat.Disk.Points.Block.check
#print axioms JFlat.Disk.Points.Block.run
#print axioms JFlat.Disk.Points.Block.checked
#print axioms JFlat.Disk.Points.Block.lift_eq
#print axioms JFlat.Disk.Points.Block.Spans
#print axioms JFlat.Disk.Points.Block.basis_of_check
#print axioms JFlat.Disk.Points.Block.product
#print axioms JFlat.Disk.Points.Block.witness_ok
#print axioms JFlat.Disk.Points.Block.Values
#print axioms JFlat.Disk.Points.Block.Valid
#print axioms JFlat.Disk.Points.Block.sound
#print axioms JFlat.Disk.Points.Block.Values.ranks
#print axioms JFlat.Disk.MarkedInput.fromWord
#print axioms JFlat.Disk.MarkedInput.fromWord_entry
#print axioms JFlat.Disk.MarkedInput.sourcesAt
#print axioms JFlat.Disk.MarkedInput.testsAt
#print axioms JFlat.Disk.MarkedInput.word_matrix
#print axioms JFlat.Disk.MarkedInput.ordinary_block
#print axioms JFlat.Disk.MarkedInput.WordBlocks
#print axioms JFlat.Disk.MarkedInput.word_blocks_of_check
#print axioms JFlat.Disk.MarkedInput.word_blocks
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.A
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.B
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.left
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.right
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.reflect
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.middle
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.three
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.support
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.regular
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.dots
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.onFirst
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.onSecond
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.onBase
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.onStrip
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Together
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Together.bottom
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Together.top
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Together.film
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Together.accept
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.read_pair
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.associate
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Together.ends
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Together.term
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.hues
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.fraction_congr
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.scalar_congr
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Agrees
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.correspondence
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Same
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.same
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Same.fraction
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Same.formula
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Same.scalar
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Shape
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Shape.next
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Ready.pattern
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip.shape
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.empty_sheet
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.no_color
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut.Same.retained
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.zero_of_closed
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.junction
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.change_cut
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.direct
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam.adjacent
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.physical
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Complex
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.complex
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.identical
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Cuts
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.cuts
#print axioms JFlat.Disk.Points.Source.negative
#print axioms JFlat.Disk.Points.Source.column
#print axioms JFlat.Disk.Points.Source.rays
#print axioms JFlat.Disk.Points.Source.read
#print axioms JFlat.Disk.Points.Source.negative_degree
#print axioms JFlat.Disk.Points.Source.orthogonal
#print axioms JFlat.Disk.Points.Source.separate
#print axioms JFlat.Disk.Points.Source.vanishes
#print axioms JFlat.Disk.Points.Source.limit
#print axioms JFlat.Disk.MarkedInput.finite_image
#print axioms JFlat.Disk.MarkedInput.sourceDegree
#print axioms JFlat.Disk.MarkedInput.degree_finite
#print axioms JFlat.Disk.MarkedInput.source_upper
#print axioms JFlat.Disk.MarkedInput.source_dimension_le
#print axioms JFlat.Disk.StateDegree.witnesses
#print axioms JFlat.Disk.MarkedInput.SourceBasis
#print axioms JFlat.Disk.MarkedInput.source_exact
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.nearColor
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.near_iff
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.singular_point
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.all_three
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Drawing.intrinsic
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Reembed
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Reembed.parts
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Reembed.pull
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Reembed.at_point
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Reembed.mem
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Reembed.regions
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Reembed.near
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Reembed.retained
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Reembed.legal
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Reembed.reindex
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Signed
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.tally
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.tally_add
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.tally_list
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.signed
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.signed_mem
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.by_cells
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.Strata
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.whole
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.triple
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.colored
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.block
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.invariant
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.SameTerm
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.SameTerm.join
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Reembed.dotted
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.singular
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.degree
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.count
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.term
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Relabel
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Relabel.pairs
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Relabel.whole
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Relabel.compare
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Relabel.rational
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Drawing.incoming
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Drawing.state
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.respects
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Refines
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.RegisteredDrawings
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.register_drawings
#print axioms JFlat.Disk.MarkedInput.OnSource
#print axioms JFlat.Disk.MarkedInput.source_law
#print axioms JFlat.Disk.MarkedInput.SourceResult
#print axioms JFlat.Disk.MarkedInput.source_result
#print axioms JFlat.Disk.MarkedInput.foamGrading
#print axioms JFlat.Disk.MarkedInput.SewnComplex
#print axioms JFlat.Disk.MarkedInput.marked_foams
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Mass
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Mass.unique
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Mass.add
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.nothing
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.singleton
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Jump
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Jump.unique
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Jump.add
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Jump.pt
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Jump.interval
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.height
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.separates
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.level
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Measure
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Measure.unique
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Measure.add
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.zero
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.point
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.char
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.fiber
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.cut
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.open_band
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.line
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.reverse
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.line_cut
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.vertex
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.edge
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.region
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.rotate
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.swap
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.flip
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.ne
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.ordered
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.sectionPoint
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.interpolate
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.ends
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.relative
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.band
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.inside
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.cross_section
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.triangle
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Simplex
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Simplex.weight
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.simple
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.multiplicity
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.once
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Uncut
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.count_pieces
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.count_union
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.euler_measure
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.independent
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.original
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.image
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.once
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.fixed
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Subdivision.mapped
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Chart.apply
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Chart.injective
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Chart.line
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Chart.triangle
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Chart.independent
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Chart.simple
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Piecewise
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Piecewise.subdivide
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.stationary
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Motion
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Move
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.change_of_mesh
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.PLClass
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Move.refines
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Move.fixed
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.PLClass.degree
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.states
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.PLClass.state
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.PLClass.pair
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.PLClass.sew
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.PLClass.sew_mk
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.ClassLaws
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.class_laws
#print axioms JFlat.PL.Cone.ray
#print axioms JFlat.PL.Cone.domain
#print axioms JFlat.PL.Cone.compact
#print axioms JFlat.PL.Cone.atParam
#print axioms JFlat.PL.Cone.cont
#print axioms JFlat.PL.Cone.image
#print axioms JFlat.PL.Cone.push
#print axioms JFlat.PL.Cone.one_side
#print axioms JFlat.PL.Cone.twice
#print axioms JFlat.PL.Cone.near
#print axioms JFlat.PL.Cone.mix
#print axioms JFlat.PL.Cone.convex
#print axioms JFlat.PL.Cone.Extends
#print axioms JFlat.PL.Cone.stretch
#print axioms JFlat.PL.Cone.uniform
#print axioms JFlat.PL.Cone.ray_ray
#print axioms JFlat.PL.Cone.ray_fst
#print axioms JFlat.PL.Cone.tube
#print axioms JFlat.PL.Cone.stable
#print axioms JFlat.PL.Cone.tangent
#print axioms JFlat.PL.Cone.conical
#print axioms JFlat.PL.Cone.forward
#print axioms JFlat.PL.Cone.scaling
#print axioms JFlat.PL.Cone.box
#print axioms JFlat.PL.Cone.small_box
#print axioms JFlat.PL.Cone.radial
#print axioms JFlat.PL.Cone.closed
#print axioms JFlat.PL.Cone.expand
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.sector
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Contract
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Contract.scaled
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Contract.distinct
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Contract.tangent_eq
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.unit_mix
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.wire_contract
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.tile_contract
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.spans_sector
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.touches
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.separate_tiles
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.separate_wires
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.star_cone
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Pencil
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.extend_line
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.end_ray
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.wire_ray
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.DirectionLink
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.direction_link
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.Cones
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Mesh.cones
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.LocalModels
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.local_models
#print axioms JFlat.Disk.Unbounded.rep_iff
#print axioms JFlat.Disk.Unbounded.change_eq
#print axioms JFlat.Disk.Unbounded.square_section
#print axioms JFlat.Disk.Unbounded.completed_coordinate
#print axioms JFlat.Disk.Unbounded.cube_coordinate
#print axioms JFlat.Disk.Unbounded.Complete.read_cells
#print axioms JFlat.Disk.Unbounded.Complete.pieces
#print axioms JFlat.Disk.Unbounded.Complete.all_outer
#print axioms JFlat.Disk.Unbounded.Complete.page_extension
#print axioms JFlat.Disk.Unbounded.Complete.sections
#print axioms JFlat.Disk.Unbounded.Complete.flat_patches
#print axioms JFlat.Disk.Unbounded.Complete.propagate
#print axioms JFlat.Disk.Unbounded.Complete.incidence
#print axioms JFlat.Disk.Unbounded.path_result
#print axioms JFlat.PL.Templates.template_flat
#print axioms JFlat.Disk.MarkedInput.Identification.graded
#print axioms JFlat.Disk.MarkedInput.Identification.compatible
#print axioms JFlat.Disk.MarkedInput.Identification.shifts
#print axioms JFlat.Disk.MarkedInput.Identification.image
#print axioms JFlat.Disk.MarkedInput.Identifications.presents
#print axioms JFlat.Disk.MarkedInput.Identifications.stable
#print axioms JFlat.Disk.MarkedInput.Identifications.glue
#print axioms JFlat.Disk.MarkedInput.Identifications.reflect
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.solid
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Common.one
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Charts.invariant
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Covered.add
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Straight.closedHull
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.away
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.facets
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.retained
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.triple
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.promote
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.agrees
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.polygonal
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Extension.preserve
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Extension.extend
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Extension.extend_back
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Extension.Relative.padded
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Extension.Relative.charts
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Extension.Relative.collar_charts
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Carrier.finite
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Carrier.counted
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Carrier.graded
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Carrier.trace
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Carrier.mesh_degree
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Carrier.mesh_legal
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Carrier.mesh_relabel
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Change.legal
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Change.reindex
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Change.degree
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Change.count
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Change.relabel
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.surface
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.sites_finite
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.graph_pad
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.collar
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.parts
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.grade
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.base_near
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.high_near
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.legal
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.colors
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.retained
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.count
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.groups
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.normalized
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Match.change
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Match.motion
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Match.dotted
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.obstruction
#print axioms JFlat.Disk.MarkedInput.Theory.reversible
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.polygon_of_support
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.shapes
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Change.pairing
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Carrier.mesh_pair
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.measured
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.checked
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.formula
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.marked_quotients
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Match.pairing
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.identifies
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.present
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.ready
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.marked_halves
#print axioms JFlat.Disk.Unbounded.TrackCover.track_finite
#print axioms JFlat.Disk.Unbounded.TrackCover.node_eq
#print axioms JFlat.Disk.Unbounded.TrackCover.closed_region
#print axioms JFlat.Disk.Unbounded.TrackCover.in_region
#print axioms JFlat.Disk.Unbounded.TrackCover.injective
#print axioms JFlat.Disk.Unbounded.TrackCover.surjective
#print axioms JFlat.Disk.Unbounded.TrackCover.components
#print axioms JFlat.Disk.Unbounded.TrackCover.components_at
#print axioms JFlat.Disk.Unbounded.TrackCover.colorings
#print axioms JFlat.Disk.Unbounded.TrackCover.index
#print axioms JFlat.Disk.Unbounded.TrackCover.boundary
#print axioms JFlat.Disk.Unbounded.TrackCover.extension
#print axioms JFlat.Disk.Unbounded.Weld.closed
#print axioms JFlat.Disk.Unbounded.Weld.cover
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.dense_except
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.edge_dense
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.vertex_site
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.star_color
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.site
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.colors_at_rim
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.admissible
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.bijection
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.exact_term
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Half.entries
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.all_tests
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Value.axis
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Value.join
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.triangle_union
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.strip
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.film_cuts
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.ExactCuts.along
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.lifted
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.to_lid
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.from_lid
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.attach_lid
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Perspective.domains
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Perspective.Domain.image
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Perspective.slice
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.perspective_count
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.read_count
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.rational_eq
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.formula_iff
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.use_formula
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.Coords.unique
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.at_node
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.Coords.blend
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.open_coords
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.distinct_nodes
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.bar_ne
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.ordered
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.triple_nodes
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.nodup
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.Part.simple
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.Part.inside
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.Part.local_coords
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.Part.bar_inj
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.Part.unique
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.partition
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.Subcomplex.closed
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.Subcomplex.inside
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.sample_count
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.value
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.strip
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.rail_mem
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.rail_inj
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.vert_mem
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.list_nodup
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.sublist
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.compact_edge
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.compact_cut
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.closure_cut
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.vert_retained
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.point_image
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.cut
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.part_count
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.cut_count
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.signs
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount.web_count
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.relevel
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.convex_image
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.Good.sub
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.injective
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.shape
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.node_inj
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.point_in
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.line_in
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.Good.point
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.Good.line
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.Good.face
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.unique
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.to_point
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.side_parts
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.face_parts
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.node_count
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.ends
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.triangle
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.wall
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.cycle
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.apart
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.total
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.remove
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.point_value
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.points_sum
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.disjoint
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.line_value
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.no_side
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.page_value
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.lookup
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.distinct
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.selection
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.vertices_mem
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.edges_mem
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.valid_selection
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.vertex_shape
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.edge_shape
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.all_values
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.alternating
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.count
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.law
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.covered
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.cells
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.retained
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.page_euler
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.marked_representatives
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.correct
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.evaluated
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.stroke_data
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.section_data
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.lid_trace
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.disks_of_pages
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.conclusions
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.verified_marked
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.at_view
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.at_corners
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.input
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.marked_euler
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.page_formula
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount.disk_euler
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.local_carrier
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.singular
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.at_point
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.mem
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.near
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.retained
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.local_legal
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.transports
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.relabel
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.count
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.colors
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.pairs
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.whole
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.sites
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.rational
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.local_mark
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.ofCarrier
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Endpoint.ofCarrier_respects
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.realized_count
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.same_fraction
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.same_ordinary
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.same_state
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.local_state
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.DiskColors.three
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.DiskColors.mem_patches
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.DiskColors.closed
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.DiskColors.seams
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.DiskColors.read
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.DiskColors.near_base
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.DiskColors.above
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.DiskColors.core_rule
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.DiskColors.local_disk
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Visibility.interval
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Visibility.endpoint
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Visibility.point
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Visibility.site_in
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Visibility.show_view
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.film_views
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Views.along
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Visible.edge_label
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Visible.hits
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Visible.recover
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Carries.lift
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Carries.bring
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.Carries.below
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.restrict_colors
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.ident_carries
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.strip_witness
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.strip_near_iff
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.strip_colors
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.AttachColors.strip_map
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.AttachColors.base_map
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.AttachColors.only_below
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.AttachColors.all_near
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.AttachColors.local_join
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.local_body
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PairColors.lower
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PairColors.higher
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PairColors.bound_left
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PairColors.bound_right
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PairColors.rule
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.stack_colors
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.finiteColors
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.identify_colors
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.raw_eq
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.raw_iff
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.use_raw
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.realization
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.all_pairs
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.standard_input
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.endpoint_pairing
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.endpoint_state
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.marked_pairs
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Nerve.cons
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Nerve.clip
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Nerve.formula
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Nerve.exists_cover
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.from_nerve
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.nerve_pair
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.meet_iff
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.total_iff
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.nerve_sweep
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.exponent_eq
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.weighted_eq
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.external_iff
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.numerical_input
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.marked_nerve
#print axioms JFlat.Disk.Unbounded.Shell.OnSphere
#print axioms JFlat.Disk.Unbounded.Shell.sweep
#print axioms JFlat.Disk.Unbounded.Shell.level
#print axioms JFlat.Disk.Unbounded.Shell.OnSphere.mono
#print axioms JFlat.Disk.Unbounded.Shell.OnSphere.union
#print axioms JFlat.Disk.Unbounded.Shell.radial
#print axioms JFlat.Disk.Unbounded.Shell.contact
#print axioms JFlat.Disk.Unbounded.Shell.bounds
#print axioms JFlat.Disk.Unbounded.Shell.slice
#print axioms JFlat.Disk.Unbounded.Shell.joint
#print axioms JFlat.Disk.Unbounded.Shell.at_level
#print axioms JFlat.Disk.Unbounded.Shell.lower
#print axioms JFlat.Disk.Unbounded.Shell.upper
#print axioms JFlat.Disk.Unbounded.Shell.unite
#print axioms JFlat.Disk.Unbounded.Shell.void
#print axioms JFlat.Disk.Unbounded.Shell.compact
#print axioms JFlat.Disk.Unbounded.Shell.straight
#print axioms JFlat.Disk.Unbounded.Shell.one
#print axioms JFlat.Disk.Unbounded.Shell.clip
#print axioms JFlat.Disk.Unbounded.Shell.value
#print axioms JFlat.Disk.Unbounded.Shell.scale_value
#print axioms JFlat.Disk.Unbounded.Shell.flat_level
#print axioms JFlat.Disk.Unbounded.Shell.coeff
#print axioms JFlat.Disk.Unbounded.Shell.diagonal
#print axioms JFlat.Disk.Unbounded.Shell.wall
#print axioms JFlat.Disk.Unbounded.Shell.Sheet.exact_cut
#print axioms JFlat.Disk.Unbounded.Shell.Sheet.panel
#print axioms JFlat.Disk.Unbounded.Shell.Sheet.touch
#print axioms JFlat.Disk.Unbounded.Shell.Sheet.collar
#print axioms JFlat.Disk.Unbounded.Shell.attach
#print axioms JFlat.Disk.Unbounded.Shell.Sheet.attach
#print axioms JFlat.Disk.Unbounded.Shell.Sheet.change
#print axioms JFlat.Disk.Unbounded.Shell.cone
#print axioms JFlat.Disk.Unbounded.Shell.triangle
#print axioms JFlat.Disk.Unbounded.Shell.pointed
#print axioms JFlat.Disk.Unbounded.Shell.fan
#print axioms JFlat.Disk.Unbounded.Shell.cap_value
#print axioms JFlat.Disk.Unbounded.Shell.seed
#print axioms JFlat.Disk.Unbounded.Shell.Beam.gain
#print axioms JFlat.Disk.Unbounded.Shell.Beam.boundary
#print axioms JFlat.Disk.Unbounded.Shell.Beam.height
#print axioms JFlat.Disk.Unbounded.Shell.Beam.height_cons
#print axioms JFlat.Disk.Unbounded.Shell.Beam.height_pos
#print axioms JFlat.Disk.Unbounded.Shell.Beam.body
#print axioms JFlat.Disk.Unbounded.Shell.Beam.Fit.result
#print axioms JFlat.Disk.Unbounded.Shell.Beam.domain
#print axioms JFlat.Disk.Unbounded.Shell.Beam.place
#print axioms JFlat.Disk.Unbounded.Shell.Beam.Fit.coordinates
#print axioms JFlat.Disk.Unbounded.Shell.Beam.Fit.compact
#print axioms JFlat.Disk.Unbounded.Shell.Beam.image
#print axioms JFlat.Disk.Unbounded.Shell.Beam.tip
#print axioms JFlat.Disk.Unbounded.Shell.Beam.Fit.contact
#print axioms JFlat.Disk.Unbounded.Shell.Beam.Fit.surface
#print axioms JFlat.Disk.Unbounded.Shell.Beam.Fit.realization
#print axioms JFlat.Disk.Unbounded.Shell.Sketch
#print axioms JFlat.Disk.Unbounded.Shell.Ink
#print axioms JFlat.Disk.Unbounded.Shell.select
#print axioms JFlat.Disk.Unbounded.Shell.showAt
#print axioms JFlat.Disk.Unbounded.Shell.shown
#print axioms JFlat.Disk.Unbounded.Shell.lit
#print axioms JFlat.Disk.Unbounded.Shell.dark
#print axioms JFlat.Disk.Unbounded.Shell.Lands
#print axioms JFlat.Disk.Unbounded.Shell.Lands.seen
#print axioms JFlat.Disk.Unbounded.Shell.CellTree.count
#print axioms JFlat.Disk.Unbounded.Shell.separate
#print axioms JFlat.Disk.Unbounded.Shell.Board.read
#print axioms JFlat.Disk.Unbounded.Shell.Board.displayed
#print axioms JFlat.Disk.Unbounded.Shell.Board.Drawn.valid
#print axioms JFlat.Disk.Unbounded.Shell.retain
#print axioms JFlat.Disk.Unbounded.Shell.all
#print axioms JFlat.Disk.Unbounded.Shell.zero
#print axioms JFlat.Disk.Unbounded.Shell.none_gain
#print axioms JFlat.Disk.Unbounded.Shell.two
#print axioms JFlat.Disk.Unbounded.Shell.three
#print axioms JFlat.Disk.Unbounded.Shell.four
#print axioms JFlat.Disk.Unbounded.Shell.wings
#print axioms JFlat.Disk.Unbounded.Shell.last
#print axioms JFlat.Disk.Unbounded.Shell.Fresh
#print axioms JFlat.Disk.Unbounded.Shell.Move.full
#print axioms JFlat.Disk.Unbounded.Shell.Computes
#print axioms JFlat.Disk.Unbounded.Shell.Bigon.count
#print axioms JFlat.Disk.Unbounded.Shell.Triangle.count
#print axioms JFlat.Disk.Unbounded.Shell.loose
#print axioms JFlat.Disk.Unbounded.Shell.Square.count
#print axioms JFlat.Disk.Unbounded.Shell.Zip.count
#print axioms JFlat.Disk.Unbounded.Shell.Move.computes
#print axioms JFlat.Disk.Unbounded.rep_idem
#print axioms JFlat.Disk.Unbounded.used_edges
#print axioms JFlat.Disk.Unbounded.sector_ports
#print axioms JFlat.Disk.Unbounded.splice_labels
#print axioms JFlat.Disk.Unbounded.Step.survivors
#print axioms JFlat.Disk.Unbounded.Step.terminal
#print axioms JFlat.Disk.Unbounded.Shell.Fused
#print axioms JFlat.Disk.Unbounded.Shell.Proper.fused
#print axioms JFlat.Disk.Unbounded.Shell.arrange
#print axioms JFlat.Disk.Unbounded.Shell.edge
#print axioms JFlat.Disk.Unbounded.Shell.outside
#print axioms JFlat.Disk.Unbounded.Shell.push
#print axioms JFlat.Disk.Unbounded.Shell.Curves
#print axioms JFlat.Disk.Unbounded.Shell.Uses
#print axioms JFlat.Disk.Unbounded.Shell.Curves.part
#print axioms JFlat.Disk.Unbounded.Shell.Curves.arc
#print axioms JFlat.Disk.Unbounded.Shell.Curves.outside
#print axioms JFlat.Disk.Unbounded.Shell.Curves.push
#print axioms JFlat.Disk.Unbounded.Shell.Curves.add
#print axioms JFlat.Disk.Unbounded.Shell.show_push
#print axioms JFlat.Disk.Unbounded.Shell.tags
#print axioms JFlat.Disk.Unbounded.Shell.by_tags
#print axioms JFlat.Disk.Unbounded.Shell.by_curves
#print axioms JFlat.Disk.Unbounded.Shell.corners
#print axioms JFlat.Disk.Unbounded.Shell.Facial.touch
#print axioms JFlat.Disk.Unbounded.Shell.Facial.bigon
#print axioms JFlat.Disk.Unbounded.Shell.Facial.triangle
#print axioms JFlat.Disk.Unbounded.Shell.Facial.square
#print axioms JFlat.Disk.Unbounded.Shell.removeRim
#print axioms JFlat.Disk.Unbounded.Shell.remnant
#print axioms JFlat.Disk.Unbounded.Shell.face_spec
#print axioms JFlat.Disk.Unbounded.Shell.Curves.tail
#print axioms JFlat.Disk.Unbounded.Shell.Curves.head
#print axioms JFlat.Disk.Unbounded.Shell.pairs
#print axioms JFlat.Disk.Unbounded.Shell.Cut.facts
#print axioms JFlat.Disk.Unbounded.Shell.Features.available
#print axioms JFlat.Disk.Unbounded.Shell.Features.next
#print axioms JFlat.Disk.Unbounded.Shell.Features.last
#print axioms JFlat.Disk.Unbounded.Shell.relabel
#print axioms JFlat.Disk.Unbounded.Shell.cap_trace
#print axioms JFlat.Disk.Unbounded.Shell.no_nil
#print axioms JFlat.Disk.Unbounded.Shell.CellTree.nonempty
#print axioms JFlat.Disk.Unbounded.Shell.Move.nonempty
#print axioms JFlat.Disk.Unbounded.Shell.last_count
#print axioms JFlat.Disk.Unbounded.Shell.Uses.lift
#print axioms JFlat.Disk.Unbounded.Shell.MarkedBoard.lift
#print axioms JFlat.Disk.Unbounded.Shell.Cut.mark
#print axioms JFlat.Disk.Unbounded.Shell.Tape.core
#print axioms JFlat.Disk.Unbounded.Shell.Tape.levels
#print axioms JFlat.Disk.Unbounded.Shell.Tape.top
#print axioms JFlat.Disk.Unbounded.Shell.Tape.Fits
#print axioms JFlat.Disk.Unbounded.Shell.plain
#print axioms JFlat.Disk.Unbounded.Shell.Stamped.add
#print axioms JFlat.Disk.Unbounded.Shell.region
#print axioms JFlat.Disk.Unbounded.Shell.sub
#print axioms JFlat.Disk.Unbounded.Shell.domain_sub
#print axioms JFlat.Disk.Unbounded.Shell.region_sub
#print axioms JFlat.Disk.Unbounded.Shell.Run.integral
#print axioms JFlat.Disk.Unbounded.Shell.weight
#print axioms JFlat.Disk.Unbounded.Shell.Run.formula
#print axioms JFlat.Disk.Unbounded.Shell.Respects
#print axioms JFlat.Disk.Unbounded.Shell.Respects.merge
#print axioms JFlat.Disk.Unbounded.Shell.Aligned
#print axioms JFlat.Disk.Unbounded.Shell.Aligned.rim
#print axioms JFlat.Disk.Unbounded.Shell.single
#print axioms JFlat.Disk.Unbounded.Shell.one_class
#print axioms JFlat.Disk.Unbounded.Shell.rimAt
#print axioms JFlat.Disk.Unbounded.Shell.build_spatial
#print axioms JFlat.Disk.Unbounded.Shell.assemble
#print axioms JFlat.Disk.Unbounded.Shell.Realizes
#print axioms JFlat.Disk.Unbounded.Shell.realize
#print axioms JFlat.Disk.Unbounded.Shell.realization
#print axioms JFlat.Disk.Unbounded.Shell.Fill.ringSet
#print axioms JFlat.Disk.Unbounded.Shell.Fill.standard
#print axioms JFlat.Disk.Unbounded.Shell.Fill.Base
#print axioms JFlat.Disk.Unbounded.Shell.Fill.send
#print axioms JFlat.Disk.Unbounded.Shell.Fill.same
#print axioms JFlat.Disk.Unbounded.Shell.Fill.realize
#print axioms JFlat.Disk.Unbounded.Shell.Fill.chart
#print axioms JFlat.Disk.Unbounded.Shell.Fill.disk
#print axioms JFlat.Disk.Unbounded.Shell.Fill.radius
#print axioms JFlat.Disk.Unbounded.Shell.Fill.boundary
#print axioms JFlat.Disk.Unbounded.Shell.Theta.Xp
#print axioms JFlat.Disk.Unbounded.Shell.Theta.Xm
#print axioms JFlat.Disk.Unbounded.Shell.Theta.Yp
#print axioms JFlat.Disk.Unbounded.Shell.Theta.Ym
#print axioms JFlat.Disk.Unbounded.Shell.Theta.Zp
#print axioms JFlat.Disk.Unbounded.Shell.Theta.arc
#print axioms JFlat.Disk.Unbounded.Shell.Theta.panel
#print axioms JFlat.Disk.Unbounded.Shell.Theta.segment
#print axioms JFlat.Disk.Unbounded.Shell.Theta.bind
#print axioms JFlat.Disk.Unbounded.Shell.Theta.arc_tree
#print axioms JFlat.Disk.Unbounded.Shell.Theta.wire
#print axioms JFlat.Disk.Unbounded.Shell.Theta.panel_flat
#print axioms JFlat.Disk.Unbounded.Shell.Theta.side_y
#print axioms JFlat.Disk.Unbounded.Shell.Theta.side_z
#print axioms JFlat.Disk.Unbounded.Shell.Theta.below
#print axioms JFlat.Disk.Unbounded.Shell.Theta.meet
#print axioms JFlat.Disk.Unbounded.Shell.Theta.net
#print axioms JFlat.Disk.Unbounded.Shell.Theta.cap
#print axioms JFlat.Disk.Unbounded.Shell.Theta.drawing
#print axioms JFlat.Disk.Unbounded.Shell.Theta.complete
#print axioms JFlat.Disk.Unbounded.Shell.Theta.curves
#print axioms JFlat.Disk.Unbounded.Shell.Theta.uses
#print axioms JFlat.Disk.Unbounded.Shell.Theta.face
#print axioms JFlat.Disk.Unbounded.Shell.Theta.recipe
#print axioms JFlat.Disk.Unbounded.Shell.Theta.equator
#print axioms JFlat.Disk.Unbounded.Shell.Theta.unit
#print axioms JFlat.Disk.Unbounded.Shell.Theta.horizontal
#print axioms JFlat.Disk.Unbounded.Shell.Theta.draw
#print axioms JFlat.Disk.Unbounded.Shell.Theta.circle
#print axioms JFlat.Disk.Unbounded.Shell.Theta.board
#print axioms JFlat.Disk.Unbounded.Shell.Theta.terminal
#print axioms JFlat.Disk.Unbounded.Shell.Theta.filled
#print axioms JFlat.Disk.Unbounded.Shell.Theta.passes
#print axioms JFlat.Disk.Unbounded.Shell.Theta.count
#print axioms JFlat.Disk.Unbounded.Shell.Theta.paintable
#print axioms JFlat.Disk.Unbounded.Shell.Theta.spatial
#print axioms JFlat.Disk.Unbounded.Shell.chosen_wire
#print axioms JFlat.Disk.Unbounded.Shell.either_domain
#print axioms JFlat.Disk.Unbounded.Shell.sectionSet
#print axioms JFlat.Disk.Unbounded.Shell.tripleSet
#print axioms JFlat.Disk.Unbounded.Shell.regular
#print axioms JFlat.Disk.Unbounded.Shell.pair_cover
#print axioms JFlat.Disk.Unbounded.Shell.tripleSet_iff
#print axioms JFlat.Disk.Unbounded.Shell.unique_miss
#print axioms JFlat.Disk.Unbounded.Shell.Run.layers
#print axioms JFlat.Disk.Unbounded.Shell.Layers.uniform_miss
#print axioms JFlat.Disk.Unbounded.Shell.Layers.pigment
#print axioms JFlat.Disk.Unbounded.Shell.Layers.bounded
#print axioms JFlat.Disk.Unbounded.Shell.Layers.miss
#print axioms JFlat.Disk.Unbounded.Shell.Layers.near
#print axioms JFlat.Disk.Unbounded.Shell.Layers.bands_inside
#print axioms JFlat.Disk.Unbounded.Shell.Layers.from_components
#print axioms JFlat.Disk.Unbounded.Shell.Layers.band_eq
#print axioms JFlat.Disk.Unbounded.Shell.Layers.euler
#print axioms JFlat.Disk.Unbounded.Shell.Run.degree
#print axioms JFlat.Disk.Unbounded.Shell.Stamped.tail
#print axioms JFlat.Disk.Unbounded.Shell.Stamped.flat
#print axioms JFlat.Disk.Unbounded.Shell.Stamped.closed
#print axioms JFlat.Disk.Unbounded.Shell.labeled
#print axioms JFlat.Disk.Unbounded.Shell.locus
#print axioms JFlat.Disk.Unbounded.Shell.Stamped.source
#print axioms JFlat.Disk.Unbounded.Shell.patchAt
#print axioms JFlat.Disk.Unbounded.Shell.Stamped.point
#print axioms JFlat.Disk.Unbounded.Shell.Stamped.read
#print axioms JFlat.Disk.Unbounded.Shell.Aligned.locate
#print axioms JFlat.Disk.Unbounded.Shell.Chain.connected
#print axioms JFlat.Disk.Unbounded.Shell.site
#print axioms JFlat.Disk.Unbounded.Shell.endsAt
#print axioms JFlat.Disk.Unbounded.Shell.footprint
#print axioms JFlat.Disk.Unbounded.Shell.on_track
#print axioms JFlat.Disk.Unbounded.Shell.first_track
#print axioms JFlat.Disk.Unbounded.Shell.foot_iff
#print axioms JFlat.Disk.Unbounded.Shell.Links.connected
#print axioms JFlat.Disk.Unbounded.Shell.Stamped.relative
#print axioms JFlat.Disk.Unbounded.Shell.Links.cover
#print axioms JFlat.Disk.Unbounded.Shell.Links.at_label
#print axioms JFlat.Disk.Unbounded.Shell.Adjacent
#print axioms JFlat.Disk.Unbounded.Shell.pigment_on_ridge
#print axioms JFlat.Disk.Unbounded.Shell.Links.at_site
#print axioms JFlat.Disk.Unbounded.Shell.Links.reads
#print axioms JFlat.Disk.Unbounded.Shell.Links.unique
#print axioms JFlat.Disk.Unbounded.Shell.Links.valid
#print axioms JFlat.Disk.Unbounded.Shell.Links.bounded
#print axioms JFlat.Disk.Unbounded.Shell.Links.near
#print axioms JFlat.Disk.Unbounded.Shell.openPart
#print axioms JFlat.Disk.Unbounded.Shell.Legal
#print axioms JFlat.Disk.Unbounded.Shell.make
#print axioms JFlat.Disk.Unbounded.Shell.Realization.cover
#print axioms JFlat.Disk.Unbounded.Shell.Realization.top_label
#print axioms JFlat.Disk.Unbounded.Shell.Realization.agrees
#print axioms JFlat.Disk.Unbounded.Shell.Realization.identify
#print axioms JFlat.Disk.Unbounded.Shell.Realization.extension
#print axioms JFlat.Disk.Unbounded.Shell.Realization.finite
#print axioms JFlat.Disk.Unbounded.Shell.Realization.inside
#print axioms JFlat.Disk.Unbounded.Shell.Realization.retained
#print axioms JFlat.Disk.Unbounded.Shell.Realization.seams_eq
#print axioms JFlat.Disk.Unbounded.Shell.Realization.euler
#print axioms JFlat.Disk.Unbounded.Shell.Realization.degree
#print axioms JFlat.Disk.Unbounded.Shell.Realization.collar
#print axioms JFlat.Disk.Unbounded.Shell.Realization.fresh
#print axioms JFlat.Disk.Unbounded.Shell.expand
#print axioms JFlat.Disk.Unbounded.Shell.expand_sub
#print axioms JFlat.Disk.Unbounded.Shell.expand_length
#print axioms JFlat.Disk.Unbounded.Shell.expand_weight
#print axioms JFlat.Disk.Unbounded.Shell.dotList
#print axioms JFlat.Disk.Unbounded.Shell.dot_support
#print axioms JFlat.Disk.Unbounded.Shell.Realization.place
#print axioms JFlat.Disk.Unbounded.Shell.evaluate
#print axioms JFlat.Disk.Unbounded.Shell.Realization.colors
#print axioms JFlat.Disk.Unbounded.Shell.Realization.value
#print axioms JFlat.Disk.Unbounded.Shell.Realization.sum
#print axioms JFlat.Disk.Unbounded.Shell.geometric_result
#print axioms JFlat.Disk.Unbounded.Shell.Theta.tips
#print axioms JFlat.Disk.Unbounded.Shell.Theta.spine
#print axioms JFlat.Disk.Unbounded.Shell.Theta.firstWall
#print axioms JFlat.Disk.Unbounded.Shell.Theta.secondWall
#print axioms JFlat.Disk.Unbounded.Shell.Theta.thirdWall
#print axioms JFlat.Disk.Unbounded.Shell.Theta.tips_in
#print axioms JFlat.Disk.Unbounded.Shell.Theta.at_peak
#print axioms JFlat.Disk.Unbounded.Shell.Theta.spine_graph
#print axioms JFlat.Disk.Unbounded.Shell.Theta.contains
#print axioms JFlat.Disk.Unbounded.Shell.Theta.included
#print axioms JFlat.Disk.Unbounded.Shell.Theta.spine_bound
#print axioms JFlat.Disk.Unbounded.Shell.Theta.arc_param
#print axioms JFlat.Disk.Unbounded.Shell.Theta.first_properties
#print axioms JFlat.Disk.Unbounded.Shell.Theta.second_properties
#print axioms JFlat.Disk.Unbounded.Shell.Theta.lower_properties
#print axioms JFlat.Disk.Unbounded.Shell.Theta.core_properties
#print axioms JFlat.Disk.Unbounded.Shell.Theta.Tile.weld
#print axioms JFlat.Disk.Unbounded.Shell.Theta.tile
#print axioms JFlat.Disk.Unbounded.Shell.Theta.radial_mix
#print axioms JFlat.Disk.Unbounded.Shell.Theta.positive
#print axioms JFlat.Disk.Unbounded.Shell.Theta.negative
#print axioms JFlat.Disk.Unbounded.Shell.Theta.endpt
#print axioms JFlat.Disk.Unbounded.Shell.Theta.radial_in
#print axioms JFlat.Disk.Unbounded.Shell.Theta.radial_at
#print axioms JFlat.Disk.Unbounded.Shell.Theta.not_y
#print axioms JFlat.Disk.Unbounded.Shell.Theta.not_z
#print axioms JFlat.Disk.Unbounded.Shell.Theta.not_m
#print axioms JFlat.Disk.Unbounded.Shell.Theta.first_tile
#print axioms JFlat.Disk.Unbounded.Shell.Theta.second_tile
#print axioms JFlat.Disk.Unbounded.Shell.Theta.estimate
#print axioms JFlat.Disk.Unbounded.Shell.Theta.at_axis
#print axioms JFlat.Disk.Unbounded.Shell.Theta.clear
#print axioms JFlat.Disk.Unbounded.Shell.Theta.cap_tile
#print axioms JFlat.Disk.Unbounded.Shell.Theta.third_tile
#print axioms JFlat.Disk.Unbounded.Shell.Theta.pairs_away
#print axioms JFlat.Disk.Unbounded.Shell.Theta.stack
#print axioms JFlat.Disk.Unbounded.Shell.Theta.initial
#print axioms JFlat.Disk.Unbounded.Shell.Theta.parts
#print axioms JFlat.Disk.Unbounded.Shell.Theta.realization
#print axioms JFlat.Disk.Unbounded.Shell.Theta.cases_label
#print axioms JFlat.Disk.Unbounded.Shell.Theta.regular_patches
#print axioms JFlat.Disk.Unbounded.Shell.Theta.marked
#print axioms JFlat.Disk.Unbounded.Shell.Theta.separate
#print axioms JFlat.Disk.Unbounded.Shell.Theta.seams
#print axioms JFlat.Disk.Unbounded.Shell.Theta.faces
#print axioms JFlat.Disk.Unbounded.Shell.Theta.spatial_sum
#print axioms JFlat.PL.Exterior.Edge
#print axioms JFlat.PL.Exterior.Drawing
#print axioms JFlat.PL.Exterior.ends
#print axioms JFlat.PL.Exterior.along
#print axioms JFlat.PL.Exterior.span
#print axioms JFlat.PL.Exterior.middle
#print axioms JFlat.PL.Exterior.trace
#print axioms JFlat.PL.Exterior.vertices
#print axioms JFlat.PL.Exterior.tube
#print axioms JFlat.PL.Exterior.param
#print axioms JFlat.PL.Exterior.Embedded.restrict
#print axioms JFlat.PL.Exterior.start
#print axioms JFlat.PL.Exterior.finish
#print axioms JFlat.PL.Exterior.along_inj
#print axioms JFlat.PL.Exterior.endpoint
#print axioms JFlat.PL.Exterior.middle_eq
#print axioms JFlat.PL.Exterior.vertex_mem
#print axioms JFlat.PL.Exterior.trace_insert
#print axioms JFlat.PL.Exterior.trace_empty
#print axioms JFlat.PL.Exterior.trace_polygonal
#print axioms JFlat.PL.Exterior.trace_compact
#print axioms JFlat.PL.Exterior.at_level
#print axioms JFlat.PL.Exterior.fiber
#print axioms JFlat.PL.Exterior.cut
#print axioms JFlat.PL.Exterior.tube_union
#print axioms JFlat.PL.Exterior.tube_inter
#print axioms JFlat.PL.Exterior.tube_empty
#print axioms JFlat.PL.Exterior.strips
#print axioms JFlat.PL.Exterior.Embedded.contact
#print axioms JFlat.PL.Exterior.tube_polyhedral
#print axioms JFlat.PL.Exterior.param_cont
#print axioms JFlat.PL.Exterior.param_inj
#print axioms JFlat.PL.Exterior.param_image
#print axioms JFlat.PL.Exterior.connected_middle
#print axioms JFlat.PL.Exterior.connected_open
#print axioms JFlat.PL.Exterior.surface_range
#print axioms JFlat.PL.Exterior.surface
#print axioms JFlat.PL.Exterior.surface_spec
#print axioms JFlat.PL.Exterior.band
#print axioms JFlat.PL.Exterior.strip_block
#print axioms JFlat.PL.Exterior.strip_one
#print axioms JFlat.PL.Exterior.strip_closure
#print axioms JFlat.PL.Exterior.covered
#print axioms JFlat.PL.Exterior.column_one
#print axioms JFlat.PL.Exterior.columns
#print axioms JFlat.PL.Exterior.Embedded.cut_old
#print axioms JFlat.PL.Exterior.Embedded.measure
#print axioms JFlat.PL.Exterior.incident
#print axioms JFlat.PL.Exterior.keep
#print axioms JFlat.PL.Exterior.ports
#print axioms JFlat.PL.Exterior.tips
#print axioms JFlat.PL.Exterior.vertices_mono
#print axioms JFlat.PL.Exterior.incident_nonempty
#print axioms JFlat.PL.Exterior.Embedded.valences
#print axioms JFlat.PL.Exterior.Embedded.circles
#print axioms JFlat.PL.Exterior.keep_incident
#print axioms JFlat.PL.Exterior.Fan.count
#print axioms JFlat.PL.Exterior.Tait.count
#print axioms JFlat.PL.Exterior.Embedded.kept
#print axioms JFlat.PL.Exterior.Embedded.tip_count
#print axioms JFlat.PL.Exterior.Embedded.clipped
#print axioms JFlat.PL.Exterior.Embedded.closed_colors
#print axioms JFlat.PL.Exterior.regular
#print axioms JFlat.PL.Exterior.page
#print axioms JFlat.PL.Exterior.Reads
#print axioms JFlat.PL.Exterior.tube_closed
#print axioms JFlat.PL.Exterior.Embedded.no_vertex
#print axioms JFlat.PL.Exterior.Embedded.middle_page
#print axioms JFlat.PL.Exterior.Embedded.connected_page
#print axioms JFlat.PL.Exterior.Embedded.page_closure
#print axioms JFlat.PL.Exterior.Embedded.same_page
#print axioms JFlat.PL.Exterior.joint
#print axioms JFlat.PL.Exterior.Facets
#print axioms JFlat.PL.Exterior.name
#print axioms JFlat.PL.Exterior.Embedded.same_name
#print axioms JFlat.PL.Exterior.region
#print axioms JFlat.PL.Exterior.region_closed
#print axioms JFlat.PL.Exterior.Embedded.in_region
#print axioms JFlat.PL.Exterior.Embedded.same_class
#print axioms JFlat.PL.Exterior.Embedded.node
#print axioms JFlat.PL.Exterior.Embedded.node_at
#print axioms JFlat.PL.Exterior.Embedded.joint_nodes
#print axioms JFlat.PL.Exterior.Embedded.components
#print axioms JFlat.PL.Exterior.Embedded.components_at
#print axioms JFlat.PL.Exterior.Embedded.finite
#print axioms JFlat.PL.Exterior.Embedded.crosses
#print axioms JFlat.PL.Exterior.Fan.same
#print axioms JFlat.PL.Exterior.Tait.tint
#print axioms JFlat.PL.Exterior.colored
#print axioms JFlat.PL.Exterior.mem_colored
#print axioms JFlat.PL.Exterior.colored_keep
#print axioms JFlat.PL.Exterior.Embedded.same_color
#print axioms JFlat.PL.Exterior.Embedded.coloring
#print axioms JFlat.PL.Exterior.Reads.range
#print axioms JFlat.PL.Exterior.Embedded.closure_colors
#print axioms JFlat.PL.Exterior.Embedded.component_union
#print axioms JFlat.PL.Exterior.Fan.surjective
#print axioms JFlat.PL.Exterior.Embedded.singular_colors
#print axioms JFlat.PL.Exterior.Embedded.retained
#print axioms JFlat.PL.Exterior.Proper
#print axioms JFlat.PL.Exterior.Trivalent
#print axioms JFlat.PL.Exterior.Embedded.at_vertex
#print axioms JFlat.PL.Exterior.Embedded.tait_iff
#print axioms JFlat.PL.Exterior.Embedded.read
#print axioms JFlat.PL.Exterior.Embedded.reads
#print axioms JFlat.PL.Exterior.Assignments
#print axioms JFlat.PL.Exterior.Reads.unique
#print axioms JFlat.PL.Exterior.Embedded.assignments
#print axioms JFlat.PL.Exterior.Embedded.port_cut
#print axioms JFlat.PL.Exterior.Embedded.core_contact
#print axioms JFlat.PL.Exterior.Embedded.attach
#print axioms JFlat.Disk.Unbounded.Shell.DensePiece
#print axioms JFlat.Disk.Unbounded.Shell.strip
#print axioms JFlat.Disk.Unbounded.Shell.DensePiece.striped
#print axioms JFlat.Disk.Unbounded.Shell.DensePiece.slice
#print axioms JFlat.Disk.Unbounded.Shell.Splits
#print axioms JFlat.Disk.Unbounded.Shell.Splits.mono
#print axioms JFlat.Disk.Unbounded.Shell.DensePiece.side
#print axioms JFlat.Disk.Unbounded.Shell.wire_level
#print axioms JFlat.Disk.Unbounded.Shell.wire_rays
#print axioms JFlat.Disk.Unbounded.Shell.opposite
#print axioms JFlat.Disk.Unbounded.Shell.Respects.opposite
#print axioms JFlat.Disk.Unbounded.Shell.Respects.head
#print axioms JFlat.Disk.Unbounded.Shell.Respects.tail
#print axioms JFlat.Disk.Unbounded.Shell.Respects.add
#print axioms JFlat.Disk.Unbounded.Shell.show_join
#print axioms JFlat.Disk.Unbounded.Shell.seen_iff
#print axioms JFlat.Disk.Unbounded.Shell.MeetsOff
#print axioms JFlat.Disk.Unbounded.Shell.Separated
#print axioms JFlat.Disk.Unbounded.Shell.Triple
#print axioms JFlat.Disk.Unbounded.Shell.Strands
#print axioms JFlat.Disk.Unbounded.Shell.Strands.sphere
#print axioms JFlat.Disk.Unbounded.Shell.Strands.sep
#print axioms JFlat.Disk.Unbounded.Shell.waist
#print axioms JFlat.Disk.Unbounded.Shell.Contacts
#print axioms JFlat.Disk.Unbounded.Shell.Mosaic
#print axioms JFlat.Disk.Unbounded.Shell.same_at
#print axioms JFlat.Disk.Unbounded.Shell.Sides
#print axioms JFlat.Disk.Unbounded.Shell.Sides.edge_left
#print axioms JFlat.Disk.Unbounded.Shell.Sides.edge_right
#print axioms JFlat.Disk.Unbounded.Shell.Contacts.lock
#print axioms JFlat.Disk.Unbounded.Shell.below
#print axioms JFlat.Disk.Unbounded.Shell.Always
#print axioms JFlat.Disk.Unbounded.Shell.Division
#print axioms JFlat.Disk.Unbounded.Shell.total
#print axioms JFlat.Disk.Unbounded.Shell.respects_color
#print axioms JFlat.Disk.Unbounded.Shell.cone_piece
#print axioms JFlat.Disk.Unbounded.Shell.TraceLabels
#print axioms JFlat.Disk.Unbounded.Shell.TraceLabels.bottom
#print axioms JFlat.Disk.Unbounded.Shell.Strands.track
#print axioms JFlat.Disk.Unbounded.Shell.single_cap
#print axioms JFlat.Disk.Unbounded.Shell.branch
#print axioms JFlat.Disk.Unbounded.Shell.addLevel
#print axioms JFlat.Disk.Unbounded.Shell.Growth
#print axioms JFlat.Disk.Unbounded.Shell.level_iff
#print axioms JFlat.Disk.Unbounded.Shell.Sheet.at_top
#print axioms JFlat.Disk.Unbounded.Shell.Sheet.level_in
#print axioms JFlat.Disk.Unbounded.Shell.Growth.facts
#print axioms JFlat.Disk.Unbounded.Shell.Growth.panels
#print axioms JFlat.Disk.Unbounded.Shell.Growth.fused
#print axioms JFlat.Disk.Unbounded.Shell.Growth.attach_eq
#print axioms JFlat.Disk.Unbounded.Shell.Growth.surface
#print axioms JFlat.Disk.Unbounded.Shell.Growth.lower_sheet
#print axioms JFlat.Disk.Unbounded.Shell.Growth.waist_unit
#print axioms JFlat.Disk.Unbounded.Shell.Growth.middle
#print axioms JFlat.Disk.Unbounded.Shell.Growth.outer_side
#print axioms JFlat.Disk.Unbounded.Shell.Growth.inner_side
#print axioms JFlat.Disk.Unbounded.Shell.Growth.rim_in
#print axioms JFlat.Disk.Unbounded.Shell.Growth.branch_inner
#print axioms JFlat.Disk.Unbounded.Shell.Growth.branch_mid
#print axioms JFlat.Disk.Unbounded.Shell.Growth.branch_outer
#print axioms JFlat.Disk.Unbounded.Shell.Growth.apart
#print axioms JFlat.Disk.Unbounded.Shell.Growth.inside
#print axioms JFlat.Disk.Unbounded.Shell.Growth.pigment
#print axioms JFlat.Disk.Unbounded.Shell.Growth.tricolor
#print axioms JFlat.Disk.Unbounded.Shell.Growth.tail_sub
#print axioms JFlat.Disk.Unbounded.Shell.Growth.panel_sub
#print axioms JFlat.Disk.Unbounded.Shell.Growth.strip_sub
#print axioms JFlat.Disk.Unbounded.Shell.Growth.split_mid
#print axioms JFlat.Disk.Unbounded.Shell.Growth.each_sweep
#print axioms JFlat.Disk.Unbounded.Shell.Growth.sections
#print axioms JFlat.Disk.Unbounded.Shell.Growth.divide
#print axioms JFlat.Disk.Unbounded.Shell.Growth.division
#print axioms JFlat.Disk.Unbounded.Shell.Route
#print axioms JFlat.Disk.Unbounded.Shell.StackProof
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.last
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.above
#print axioms JFlat.Disk.Unbounded.Shell.Route.stack
#print axioms JFlat.Disk.Unbounded.Shell.shade
#print axioms JFlat.Disk.Unbounded.Shell.shade_val
#print axioms JFlat.Disk.Unbounded.Shell.shade_ok
#print axioms JFlat.Disk.Unbounded.Shell.Respects.transport
#print axioms JFlat.Disk.Unbounded.Shell.regularPatch
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.visible
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.rim_class
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.inhabited
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.pigment_eq
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.location
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.locate
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.dense
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.connected
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.cover
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.node
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.read
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.passing
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.agrees
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.top_label
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.identify
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.extension
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.finite
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.retained
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.seams_eq
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.euler
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.degree
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.fresh
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.place
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.colors
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.value
#print axioms JFlat.Disk.Unbounded.Shell.StackProof.sum
#print axioms JFlat.Disk.Unbounded.Shell.Route.geometric
#print axioms JFlat.Disk.Unbounded.Shell.rails
#print axioms JFlat.Disk.Unbounded.Shell.lidLabel
#print axioms JFlat.Disk.Unbounded.Shell.railing
#print axioms JFlat.Disk.Unbounded.Shell.edge_in
#print axioms JFlat.Disk.Unbounded.Shell.edge_join
#print axioms JFlat.Disk.Unbounded.Shell.untouched
#print axioms JFlat.Disk.Unbounded.Shell.after_push
#print axioms JFlat.Disk.Unbounded.Shell.DensePiece.enlarge
#print axioms JFlat.Disk.Unbounded.Shell.points_wire
#print axioms JFlat.Disk.Unbounded.Shell.planarBoard
#print axioms JFlat.Disk.Unbounded.Shell.PolygonData
#print axioms JFlat.Disk.Unbounded.Shell.polygon_data
#print axioms JFlat.Disk.Unbounded.Shell.Drawing
#print axioms JFlat.Disk.Unbounded.Shell.Drawing.strands
#print axioms JFlat.Disk.Unbounded.Shell.FaceDisk
#print axioms JFlat.Disk.Unbounded.Shell.corner_labels
#print axioms JFlat.Disk.Unbounded.Shell.FaceDisk.facial
#print axioms JFlat.Disk.Unbounded.Shell.rail_in
#print axioms JFlat.Disk.Unbounded.Shell.rail_clear
#print axioms JFlat.Disk.Unbounded.Shell.rail_follow
#print axioms JFlat.Disk.Unbounded.Shell.rep_safe
#print axioms JFlat.Disk.Unbounded.Shell.FaceDisk.contacts
#print axioms JFlat.Disk.Unbounded.Shell.waist_face
#print axioms JFlat.Disk.Unbounded.Shell.FaceDisk.separated
#print axioms JFlat.Disk.Unbounded.Shell.rail_triple
#print axioms JFlat.Disk.Unbounded.Shell.FaceDisk.mosaic
#print axioms JFlat.Disk.Unbounded.Shell.Unlooped
#print axioms JFlat.Disk.Unbounded.Shell.cut_retains
#print axioms JFlat.Disk.Unbounded.Shell.Mosaic.transfer
#print axioms JFlat.Disk.Unbounded.Shell.stubs
#print axioms JFlat.Disk.Unbounded.Shell.Eye
#print axioms JFlat.Disk.Unbounded.Shell.old_edge
#print axioms JFlat.Disk.Unbounded.Shell.stub_core
#print axioms JFlat.Disk.Unbounded.Shell.Eye.cut
#print axioms JFlat.Disk.Unbounded.Shell.Eye.stub
#print axioms JFlat.Disk.Unbounded.Shell.Eye.contact_data
#print axioms JFlat.Disk.Unbounded.Shell.Eye.trace
#print axioms JFlat.Disk.Unbounded.Shell.Eye.left_match
#print axioms JFlat.Disk.Unbounded.Shell.Eye.right_match
#print axioms JFlat.Disk.Unbounded.Shell.Eye.separate
#print axioms JFlat.Disk.Unbounded.Shell.Eye.mosaic
#print axioms JFlat.Disk.Unbounded.Shell.openFace
#print axioms JFlat.Disk.Unbounded.Shell.EmptySector
#print axioms JFlat.Disk.Unbounded.Shell.EmptySector.disk
#print axioms JFlat.Disk.Unbounded.Shell.Window
#print axioms JFlat.Disk.Unbounded.Shell.Window.sheet
#print axioms JFlat.Disk.Unbounded.Shell.DiagramPath
#print axioms JFlat.Disk.Unbounded.Shell.DiagramPath.start
#print axioms JFlat.Disk.Unbounded.Shell.DiagramPath.route
#print axioms JFlat.Disk.Unbounded.Shell.DiagramPath.realize
#print axioms JFlat.Disk.Unbounded.Shell.Joint.coneAt
#print axioms JFlat.Disk.Unbounded.Shell.Joint.test
#print axioms JFlat.Disk.Unbounded.Shell.Joint.scale
#print axioms JFlat.Disk.Unbounded.Shell.Joint.short
#print axioms JFlat.Disk.Unbounded.Shell.Joint.cone_union
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Moves
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Moves.stays
#print axioms JFlat.Disk.Unbounded.Shell.Joint.radialLift
#print axioms JFlat.Disk.Unbounded.Shell.Joint.project_line
#print axioms JFlat.Disk.Unbounded.Shell.Joint.lift_in
#print axioms JFlat.Disk.Unbounded.Shell.Joint.lift_out
#print axioms JFlat.Disk.Unbounded.Shell.Joint.lift
#print axioms JFlat.Disk.Unbounded.Shell.Joint.rate
#print axioms JFlat.Disk.Unbounded.Shell.Joint.speed
#print axioms JFlat.Disk.Unbounded.Shell.Joint.rate_cont
#print axioms JFlat.Disk.Unbounded.Shell.Joint.speed_cont
#print axioms JFlat.Disk.Unbounded.Shell.Joint.rate_shift
#print axioms JFlat.Disk.Unbounded.Shell.Joint.rate_scale
#print axioms JFlat.Disk.Unbounded.Shell.Joint.speed_scale
#print axioms JFlat.Disk.Unbounded.Shell.Joint.speed_shift
#print axioms JFlat.Disk.Unbounded.Shell.Joint.short_abs
#print axioms JFlat.Disk.Unbounded.Shell.Joint.velocity
#print axioms JFlat.Disk.Unbounded.Shell.Joint.stopped
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Axis
#print axioms JFlat.Disk.Unbounded.Shell.Joint.encode
#print axioms JFlat.Disk.Unbounded.Shell.Joint.decode
#print axioms JFlat.Disk.Unbounded.Shell.Joint.encode_cont
#print axioms JFlat.Disk.Unbounded.Shell.Joint.decode_cont
#print axioms JFlat.Disk.Unbounded.Shell.Joint.encode_decode
#print axioms JFlat.Disk.Unbounded.Shell.Joint.decode_encode
#print axioms JFlat.Disk.Unbounded.Shell.Joint.decode_scale
#print axioms JFlat.Disk.Unbounded.Shell.Joint.floorStar
#print axioms JFlat.Disk.Unbounded.Shell.Joint.unstack
#print axioms JFlat.Disk.Unbounded.Shell.Joint.floor_zero
#print axioms JFlat.Disk.Unbounded.Shell.Joint.recover_axis
#print axioms JFlat.Disk.Unbounded.Shell.Joint.chart
#print axioms JFlat.Disk.Unbounded.Shell.Joint.same_near
#print axioms JFlat.Disk.Unbounded.Shell.Joint.wires_sweep
#print axioms JFlat.Disk.Unbounded.Shell.Joint.cut_near
#print axioms JFlat.Disk.Unbounded.Shell.Joint.skin
#print axioms JFlat.Disk.Unbounded.Shell.Joint.continuous_size
#print axioms JFlat.Disk.Unbounded.Shell.Joint.joint_formula
#print axioms JFlat.Disk.Unbounded.Shell.Joint.joint_chart
#print axioms JFlat.Disk.Unbounded.Shell.Joint.below_chart
#print axioms JFlat.Disk.Unbounded.Shell.Joint.interior
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Site
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Star
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Site.star
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Star.graph
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Site.kind
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Site.graph
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Site.vertex_iff
#print axioms JFlat.Disk.Unbounded.Shell.Joint.spoke
#print axioms JFlat.Disk.Unbounded.Shell.Joint.axis
#print axioms JFlat.Disk.Unbounded.Shell.Joint.legs
#print axioms JFlat.Disk.Unbounded.Shell.Joint.angles
#print axioms JFlat.Disk.Unbounded.Shell.Joint.wedges
#print axioms JFlat.Disk.Unbounded.Shell.Joint.wedges_join
#print axioms JFlat.Disk.Unbounded.Shell.Joint.inward
#print axioms JFlat.Disk.Unbounded.Shell.Joint.outward
#print axioms JFlat.Disk.Unbounded.Shell.Joint.horizontal
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Site.bounded
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Site.trace
#print axioms JFlat.Disk.Unbounded.Shell.Joint.localRows
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Rows
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Rows.apply
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Rows.undo
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Rows.inverse
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Rows.image
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Rows.onto
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Rows.chart
#print axioms JFlat.Disk.Unbounded.Shell.Joint.OrdinaryAt
#print axioms JFlat.Disk.Unbounded.Shell.Joint.cone_near
#print axioms JFlat.Disk.Unbounded.Shell.Joint.RowsAt
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Upright
#print axioms JFlat.Disk.Unbounded.Shell.Joint.decode_zero
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Rows.apply_zero
#print axioms JFlat.Disk.Unbounded.Shell.Joint.joint_ordinary
#print axioms JFlat.Disk.Unbounded.Shell.Joint.upright
#print axioms JFlat.Disk.Unbounded.Shell.Joint.wall_ordinary
#print axioms JFlat.Disk.Unbounded.Shell.Joint.OrdinaryAt.move
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Sectioned
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Sectioned.top
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Sectioned.height
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Sectioned.edge
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Sectioned.wall
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Sectioned.layer
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Sectioned.center
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Charted
#print axioms JFlat.Disk.Unbounded.Shell.Joint.all_points
#print axioms JFlat.Disk.Unbounded.Shell.Joint.ridges
#print axioms JFlat.Disk.Unbounded.Shell.Joint.initial_core
#print axioms JFlat.Disk.Unbounded.Shell.Joint.local_cut
#print axioms JFlat.Disk.Unbounded.Shell.Joint.PanelRows
#print axioms JFlat.Disk.Unbounded.Shell.Joint.RingRows
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Framed
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Framed.path
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Framed.stack
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.flags
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.arrivals
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.cross
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.next
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.turn_flags
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.same_flags
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.no_flags
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.rim_flags
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.follow
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.consecutive
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.Circuit
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.corners_list
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.distinct_vertices
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.trace_port
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.face_circuit
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.Travels
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.Circuit.step
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.Circuit.orbit
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.Circuit.first
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.occurs
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.Side
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.Atlas
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.Atlas.find
#print axioms JFlat.Disk.Unbounded.Shell.Rotation.Atlas.polygon
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Neighborhood
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Neighborhood.forward
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Neighborhood.push
#print axioms JFlat.Disk.Unbounded.Shell.Joint.translate_near
#print axioms JFlat.Disk.Unbounded.Shell.Joint.StandardPoint
#print axioms JFlat.Disk.Unbounded.Shell.Joint.OrdinaryAt.standard
#print axioms JFlat.Disk.Unbounded.Shell.Joint.StandardPoint.forward
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Sectioned.standard
#print axioms JFlat.Disk.Unbounded.Shell.Joint.productBand
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Sectioned.extend
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Sectioned.longer
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.solid
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.compact_solid
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.u
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.v
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.d
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.cap
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.D
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.F
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.map
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.bound
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.positive
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.bounds
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.top
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.cont
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.inj
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.embedding
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.avoid
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.scale_wires
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Splits
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Branch
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Branch.constant
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Branch.minus
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Branch.add
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Branch.absolute
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Branch.localize
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.horizontal
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.branches
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.charts
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.poly
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.wires
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.polygon
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.diagram
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.collared
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.below
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.collar_points
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.positive_height
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.sub
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.iff_top
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.polygonal
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.plane_inj
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.plane_embedding
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.roof
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.product
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.surface
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.carrier
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.band
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.straight
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.poly
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.radius
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.rim
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.choose
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.rim_sub
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.prepare
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.transfer
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.labels
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.planar_half
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.affine_cont
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.Preserves
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.block
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.preserve
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.collar_euler
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.section_count
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.colored_half
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.collared_degree
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.grow
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.distance
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.scaled
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.radius_pos
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.along
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.common
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.mirror
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.joint
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.lid
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.mirror_poly
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.mirror_euler
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Joined
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Joined.euler
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.attach
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Clear
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Clear.rim
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Clear.ready
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Clear.glue
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.double
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Clear.sections
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Clear.lid_count
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Clear.paired_count
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Branch.cont
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Branch.radial
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.radial
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.directions
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.compact_directions
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Link.normal
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Link.nonzero
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Link.recover
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Link.unit
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Link.member
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Link.length
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Link.distinct
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Link.normal_dir
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Link.point_end
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Link.on_segment
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Link.shorter
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Link.connected
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Link.shorter_preimage
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Link.near
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.links
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.chart_links
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.local_eq
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.below_links
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.inside_links
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.sewn_links
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.Fits.collar_links
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Joined.middle_links
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.parts
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.at_point
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.basic
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.base
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.difference
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.mono
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.near
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.finite
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.source
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.regular
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.finite
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.top_sites
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.wires
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Painted
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.pull
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.same
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.raised
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.lift_point
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.boundary
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.recover
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.high_near
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.agrees
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.colors
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.identify
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.extension
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.retained
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.euler
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.degree
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.value
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.dot
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.distinct
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.inside
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.dot_color
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.invariant
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.fintype
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Lift.sum
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.RealizedOn
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Clear.onTape
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Realized
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Clear.realized
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.planar_routes
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Clear.slice
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Clear.seams
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Clear.regular
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Clear.contact
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Clear.seam_contact
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Clear.regular_contact
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Clear.agree
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.wide
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.foot
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.foot_core
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.foot_wall
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.foot_cont
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.extend
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.extend_core
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.extend_wall
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.foot_in
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.extend_cont
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.extend_lt
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.extend_height
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.restore
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.extend_to
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.extend_inj
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.extend_onto
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.compact_wide
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.homeo
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.homeo_apply
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.foot_mem
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.extend_mem
#print axioms JFlat.Disk.Unbounded.Shell.Boundary.Camera.extend_regular
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Neighborhood.local_map
#print axioms JFlat.Disk.Unbounded.Shell.Joint.StandardPoint.local_map
#print axioms JFlat.Disk.Unbounded.Shell.Joint.physical
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Product
#print axioms JFlat.Disk.Unbounded.Shell.Joint.products
#print axioms JFlat.Disk.Unbounded.Shell.Joint.west
#print axioms JFlat.Disk.Unbounded.Shell.Joint.east
#print axioms JFlat.Disk.Unbounded.Shell.Joint.middle
#print axioms JFlat.Disk.Unbounded.Shell.Joint.near_lower
#print axioms JFlat.Disk.Unbounded.Shell.Joint.shift
#print axioms JFlat.Disk.Unbounded.Shell.Joint.shift_up
#print axioms JFlat.Disk.Unbounded.Shell.Joint.middle_model
#print axioms JFlat.Disk.Unbounded.Shell.Joint.reflected
#print axioms JFlat.Disk.Unbounded.Shell.Joint.half
#print axioms JFlat.Disk.Unbounded.Shell.Joint.threads
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Classified
#print axioms JFlat.Disk.Unbounded.Shell.Joint.mirror_wires
#print axioms JFlat.Disk.Unbounded.Shell.Joint.close_pair
#print axioms JFlat.Disk.Unbounded.Shell.Joint.framed_result
#print axioms JFlat.Disk.Unbounded.Shell.Joint.diagram_result
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.Strand
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.Strand.flip
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.Strand.chain
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.Strand.circle
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.Paired
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.occ_labels
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.terminal_web
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.terminal_count
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.terminal_ports
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.terminal_four
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.terminal_outside
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.Loop
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.four
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.Embedded
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.Ends
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.Ends.swap
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.Ends.contact
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.four_edges
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.corners_drawn
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.two_edges
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.square_edges
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.polygon_loop
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.CutEnds
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.simple_zip
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.zip_edges
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.Smoothing
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.Smoothing.window
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Terminal.Smoothing.loop
#print axioms JFlat.Disk.Unbounded.Shell.Joint.at_origin
#print axioms JFlat.Disk.Unbounded.Shell.Joint.no_cone
#print axioms JFlat.Disk.Unbounded.Shell.Joint.rename
#print axioms JFlat.Disk.Unbounded.Shell.Joint.rename_pair
#print axioms JFlat.Disk.Unbounded.Shell.Joint.line
#print axioms JFlat.Disk.Unbounded.Shell.Joint.strandSite
#print axioms JFlat.Disk.Unbounded.Shell.Joint.reindex
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Rows.wall
#print axioms JFlat.Disk.Unbounded.Shell.Joint.SectorData
#print axioms JFlat.Disk.Unbounded.Shell.Joint.SectorData.panel
#print axioms JFlat.Disk.Unbounded.Shell.Joint.SectorData.cap
#print axioms JFlat.Disk.Unbounded.Shell.Joint.chosen
#print axioms JFlat.Disk.Unbounded.Shell.Joint.atlas_select
#print axioms JFlat.Disk.Unbounded.Shell.Joint.SphereTable
#print axioms JFlat.Disk.Unbounded.Shell.Joint.PlanarWeb
#print axioms JFlat.Disk.Unbounded.Shell.Joint.PlanarWeb.paired
#print axioms JFlat.Disk.Unbounded.Shell.Joint.PlanarWeb.loopless
#print axioms JFlat.Disk.Unbounded.Shell.Joint.SimpleOrbit
#print axioms JFlat.Disk.Unbounded.Shell.Joint.SphereTable.identify
#print axioms JFlat.Disk.Unbounded.Shell.Joint.SphereTable.selected
#print axioms JFlat.Disk.Unbounded.Shell.Joint.FaceAtlas
#print axioms JFlat.Disk.Unbounded.Shell.Joint.FaceAtlas.atlas
#print axioms JFlat.Disk.Unbounded.Shell.Joint.History
#print axioms JFlat.Disk.Unbounded.Shell.Joint.History.start
#print axioms JFlat.Disk.Unbounded.Shell.Joint.History.complete
#print axioms JFlat.Disk.Unbounded.Shell.Joint.PlaneLaws
#print axioms JFlat.Disk.Unbounded.Shell.Joint.PlaneLaws.polygons
#print axioms JFlat.Disk.Unbounded.Shell.Joint.PlaneLaws.coordinates
#print axioms JFlat.Disk.Unbounded.Shell.Joint.PlaneLaws.realization
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.lens
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.sq
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.depth
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.factor
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.mount
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.positive
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.factor_range
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.mount_size
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.distance
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.mount_clear
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.recover
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.small
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.large
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.put
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.FitsBox
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.bound_box
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.interval_wire
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.level_wires
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.compact
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.mount_wires
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.put_wires
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.restore
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.position
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.project
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.membership
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.restore_poly
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.affine
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.restore_euler
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.restore_wires
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Diagram
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.view
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Plan
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.raise
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.panel_trace
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Plan.whole
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Matches
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned.box
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned.clear
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned.exact
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.prepare
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.restore_mirror
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.restore_joint
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.restore_classes
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.restore_product
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned.products
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned.boundary
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.parts
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.parts_at
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.transport_near
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.transport_band
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Pigment
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.core
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned.paint
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.mark
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.mark_inj
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.value_transport
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned.colors
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned.unique
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned.sum
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Coordinates
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned.coordinates
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Half
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Positioned.half
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.prescribed
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.all_polygons
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.after_zip
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.Vector
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.spike
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.pair
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.fan
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.Same
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.Same.then_map
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.Same.back
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.from_maps
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.origin
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.same_graph
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.same_edges
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.newRay
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.splitRay
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.mergeRay
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.continuous_ray
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.Fresh
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.halve
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.pack
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.unpack
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.pack_spike
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.pack_pair
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.Valid
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.pack_undo
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.packed
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.valid
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.edgesMap
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.send
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.send_pair
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.permute
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.Equivalent
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.reorder
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.change_labels
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.expand_edge
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.shrink_edge
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.edgeGraph
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.vertexGraph
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.completeFour
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.normal
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.lower
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.ridge
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.zip_tip
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.reduce
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.normalize
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.tripod
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.pages
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.vertical
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.spine
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.flattenEdge
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.foldEdge
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.fold_mem
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.flat
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.Ordinary
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.carry
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.ordinary
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.ordinary_all
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.unitMap
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.height
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.poly
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.affine
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.wires
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.shrink
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.slab
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.doubled
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.restrict
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.upper
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.lower
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Extension
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.geometry
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.euler
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.covered_band
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.move
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.move_at
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.move_near
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.move_euler
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Color
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.roof
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.move_color
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.colors
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.mark
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.mark_inj
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.sum
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Evaluation
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.evaluate
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Realizes
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.realizes
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.prescribed
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.polygon_paths
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.zip_paths
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.zip_circle
#print axioms JFlat.PL.Cuts.Test
#print axioms JFlat.PL.Cuts.meet
#print axioms JFlat.PL.Cuts.Region
#print axioms JFlat.PL.Cuts.Region.inter
#print axioms JFlat.PL.Cuts.Region.nonneg
#print axioms JFlat.PL.Cuts.Region.le
#print axioms JFlat.PL.Cuts.Region.eq
#print axioms JFlat.PL.Cuts.Region.unit
#print axioms JFlat.PL.Cuts.Region.union
#print axioms JFlat.PL.Cuts.slope
#print axioms JFlat.PL.Cuts.root
#print axioms JFlat.PL.Cuts.at_height
#print axioms JFlat.PL.Cuts.at_root
#print axioms JFlat.PL.Cuts.candidates
#print axioms JFlat.PL.Cuts.reduce
#print axioms JFlat.PL.Cuts.shadow
#print axioms JFlat.PL.Cuts.Region.shadow
#print axioms JFlat.PL.Cuts.Param
#print axioms JFlat.PL.Cuts.x₁
#print axioms JFlat.PL.Cuts.x₂
#print axioms JFlat.PL.Cuts.x₃
#print axioms JFlat.PL.Cuts.s
#print axioms JFlat.PL.Cuts.t
#print axioms JFlat.PL.Cuts.coord
#print axioms JFlat.PL.Cuts.at_coord
#print axioms JFlat.PL.Cuts.page
#print axioms JFlat.PL.Cuts.ListOfCuts
#print axioms JFlat.PL.Cuts.signs
#print axioms JFlat.PL.Cuts.zone
#print axioms JFlat.PL.Cuts.center
#print axioms JFlat.PL.Cuts.same
#print axioms JFlat.PL.Cuts.in_zone
#print axioms JFlat.PL.Cuts.refine_zone
#print axioms JFlat.PL.Cuts.zero_on
#print axioms JFlat.PL.Cuts.dir
#print axioms JFlat.PL.Cuts.dim
#print axioms JFlat.PL.Cuts.delta
#print axioms JFlat.PL.Cuts.translate
#print axioms JFlat.PL.Cuts.difference
#print axioms JFlat.PL.Cuts.dir_eq
#print axioms JFlat.PL.Cuts.weak
#print axioms JFlat.PL.Cuts.drop
#print axioms JFlat.PL.Cuts.open_zone
#print axioms JFlat.PL.Cuts.subspace
#print axioms JFlat.PL.Cuts.identify
#print axioms JFlat.PL.Cuts.Fits
#print axioms JFlat.PL.Cuts.Fits.finer
#print axioms JFlat.PL.Cuts.Fits.union
#print axioms JFlat.PL.Cuts.rank_bound
#print axioms JFlat.PL.Cuts.cut_pages
#print axioms JFlat.PL.Cuts.cut_line
#print axioms JFlat.PL.Cuts.cut_wires
#print axioms JFlat.PL.Cuts.cut_points
#print axioms JFlat.PL.Cuts.convex_zone
#print axioms JFlat.PL.Cuts.DiskSpace
#print axioms JFlat.PL.Cuts.parameters
#print axioms JFlat.PL.Cuts.Chart
#print axioms JFlat.PL.Cuts.chart
#print axioms JFlat.PL.Cuts.Chart.inverse
#print axioms JFlat.PL.Cuts.Chart.rim
#print axioms JFlat.PL.Cuts.Index
#print axioms JFlat.PL.Cuts.whichCell
#print axioms JFlat.PL.Cuts.Index.point
#print axioms JFlat.PL.Cuts.Index.contains
#print axioms JFlat.PL.Cuts.Index.code
#print axioms JFlat.PL.Cuts.Index.degree
#print axioms JFlat.PL.Cuts.Index.located
#print axioms JFlat.PL.Cuts.Index.unique
#print axioms JFlat.PL.Cuts.Layout
#print axioms JFlat.PL.Cuts.Layout.limit
#print axioms JFlat.PL.Cuts.Layout.ends
#print axioms JFlat.PL.Cuts.Layout.available
#print axioms JFlat.PL.Cuts.Layout.get
#print axioms JFlat.PL.Cuts.Layout.separate
#print axioms JFlat.PL.Cuts.Layout.attaches
#print axioms JFlat.PL.Cuts.Layout.cover
#print axioms JFlat.PL.Cuts.Layout.complex
#print axioms JFlat.PL.Cuts.Regular
#print axioms JFlat.PL.Cuts.Part
#print axioms JFlat.PL.Cuts.Layout.regular
#print axioms JFlat.PL.Cuts.Layout.part
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.lid
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.lid_graph
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.CellularModel
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Extension.cellular
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.RealizesCW
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Realizes.cellular
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.prescribed_cw
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Representative
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Representative.parts
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Representative.compact
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Representative.finite
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Representative.retained
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Representative.inside
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Representative.Painting
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Representative.enumeration
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Representative.value
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Representative.formula
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.regular
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.parts
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.marked
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.pull
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.at_point
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.mem
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.near
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.retained
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.euler
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.paint
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.paints
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.weight
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Transport.invariant
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.RelativeMotion
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.related
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.DottedClass
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.motion_eq
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.coordinate
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.on_class
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Representative.cellular
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.ClassFormula
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.on_quotient
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.prescribed_class
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.from_plane
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Arc
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Arc.ends
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.FitsBox.inj
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.put_segment
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.segment_strand
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.segment_tree
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.point_tree
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.Arc.lift
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.trace_interval
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.traceEdge
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.trace_sub
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.PlaneDrawing
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.PlaneDrawing.subset
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.PlaneDrawing.active
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.PlaneDrawing.on_edge
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.PlaneDrawing.run
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.PlaneDrawing.drawing
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.PlaneDrawing.embedded
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.PlaneDrawing.prepare_lift
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Prescribed.mount_segment
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.ends_of_strand
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Family.start
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Family.beginAt
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Family.advance
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Family.finish
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Family.join
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.labels_at
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.flag_at
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.flagged
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.flag_valid
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.exact_at
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Net.realize
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Net.embedded
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.lift_net
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.lift
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.cut_list
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.CutList.locate
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.recolor_flag
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.flags_map
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.CutList.down
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.active
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.outside_iff
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.rail_unique
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.dest
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.pieces
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.rail_adj
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.pair_adj
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.meeting
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Adj.flip
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.grouped
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.keeps_outside
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.keeps_turn
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.simple_hit
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.triangle_hub
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.classify
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.at_lower
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.remains
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.bypass
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.vertex_labels
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.valence
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.cables
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.lower_simple
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.flags_same
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.cyclic_iff
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.hub_origin
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Source.mapped
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Source.no_cross
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Source.same
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.origin
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.locations
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.run
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.curves
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.uses
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.reduce
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Inherited.refl
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Inherited.trans
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.germ
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.ordered_hub
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.ordered
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.shift
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.rotation
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.same_lower
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.same_vertices
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.reductions
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.plane_reductions
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.framed
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.plane_formula
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.rim_cons
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.rim_end
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.two_loop
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.three_loop
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.four_loop
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.rim_loop
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.cone_mono
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.region_point
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.on_rim
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.avoids
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.entire
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.rim_vertex
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.reaches_vertex
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.next_arrival
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.no_entry
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.whole_face
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.empty_side
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.kept
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.board_read
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.absent
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.trace_cone
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.eq_cones
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.no_wires
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.copy_rows
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.copy_ridge
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Corners.outside
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.legs_append
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Angle.rows
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.choose_side
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Sides.labels_iff
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.angle_trace
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.corner_rows
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.all_directions
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.corner_degree
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.off_degree
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.vertex_case
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.regular_case
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.off_rail
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.inside_case
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.outside_case
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.DiskSide.empty
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.DiskSide.rows
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.wall
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.DiskSide.propagate
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.DiskSide.sectors
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.lower_subset
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.SidesAvailable.pick
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.SidesAvailable.path
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.SidesAvailable.start
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.drawn_formula
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.finite
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.live_out
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.outside
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.parts
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.reaches
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.drawing_data
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.segments
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.cross
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.pair
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.linked
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.core
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.kept
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.away
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.pinned
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.unique
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.degree
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.strands_join
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.pin_map
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.run
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.simple
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.reduce
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.interval.ends
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.gone
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.residual
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.cap
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.JointRows.panel
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.JointRows.lower
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.board
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.beyond
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.charts
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Neighborhood.lower
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Neighborhood.path
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Neighborhood.frame
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.prescribed
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.previous
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.same
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.order
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.Compatible.down
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.Compatible.mark
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.alignment
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.Marked.one
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.neighbors
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.Marked.arc
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.Marked.covers
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.Marked.circuit
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.swap_leg
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.swap_angle
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.swap
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.Marked.side
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.available
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.zip_order
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.polygon
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directed.smoothing
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.clip_eq
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.clip_cont
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.cut_cont
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.inside
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.outside
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.act_in
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.act_out
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.both
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.undo
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.act_cont
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.continuous_family
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.lift_out
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.lift_in
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.lift_zero
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.lift_fixed
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.lift_slab
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.support_inside
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.seams_inside
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Restrict.mem
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Restrict.direct
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Restrict.inverse
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.lift_finish
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Restrict.finish
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.locally_finite
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.charts
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.piecewise
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Motion.endpoint
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Slide.refl
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Slide.symm
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Slide.trans
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Slide.move
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Slide.in_component
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.short
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.reach
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.lower_path
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.freely
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.slides_iff
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.compare
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.classes_mk
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.invariant
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.motion
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.coordinate_eq
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.high
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.low
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.half_in
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.affine
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.contact
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.scale_at
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.scale_out
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.left
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.right
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.away
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.slab_iff
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.direct_pair
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.inverse_pair
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.lift_stack
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.bottom
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.top
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.paste_slab
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.left_part
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.right_part
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.paste_image
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.dot_slab
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.both
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.shift
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Related.stack
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.same
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.compose_mk
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.scene_map
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.forget_mk
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.carrier_full
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.regular
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.at_point
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.mem
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.near
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.retained
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.paint
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.count
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.dot_lemma
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.along
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.point_value
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.dots
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Bridge.invariant
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.full_invariant
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.factors
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.reverse_lift
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.follow_lift
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.inside_map
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.back
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Related.symm
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Related.trans
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.equivalence
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.exact_iff
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.carrier_inj
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.same_scene
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.on_full
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.framed
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height.ends
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height.rises
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height.onto
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height.undo
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height.redo
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height.rev
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height.joint
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Height.end_at
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.exact_move
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.first
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.center
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.third
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.three
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.rebracket
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.assoc
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.between
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.near_depth
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.far_depth
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.near_xy
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.far_xy
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.join_hi
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Collar.expand
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.far_end
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.grow_depth
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.grow_xy
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.grow_at
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Collar.unit
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Collar.contract
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.tube
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.EdgeAt.bottom
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.EdgeAt.top
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.room
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.EdgeAt.unit
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.left_id
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.right_id
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.then_assoc
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.collared
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.carry
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.level
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.in_slab
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.actual
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.prism
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.columns
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.tube_ordinary
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.boundary
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.empty
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.scaled
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.wires_half
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.dot_split
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.mid
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.middle
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.lower
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.upper
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Foam.stack
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Foam.cellular
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.identity_comp
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.comp_identity
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.comp_assoc
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.arrow_eq
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.embed_eq
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.well_defined
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.from_nerve
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.make_frame
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.path_formula
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.plane
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.arrow_coordinate
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.arrows
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.realization
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.homo
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.hit
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.miss
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.scales
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.decode
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.single
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.back
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.rows
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.two
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.three
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.unit_beam
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.ray_add
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.ray_cone
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.forward
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.backward
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.segment
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.distinct
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.Profile.glue
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.lift_profile
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.split_edge
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Directions.wall_charts
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.turn_height
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.double_wires
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.low_part
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.slice
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.flip_part
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.double_top
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.top_band
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.double_ordinary
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.close
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.promote
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.extend_floor
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.extend_roof
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.complete
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.onto
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.arrowValue_mk
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.homogeneous
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.unit_value
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.extend_continuous
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.compact_cycle
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.unit_cycle
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Loop.coordinates
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Coordinates.fix
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Coordinates.image
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.cone_pair
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.cone_point
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.cone_side
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.angles_join
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.ab
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.bc
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.ca
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.base
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.from_unit
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Coordinates.on_link
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Coordinates.point
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Coordinates.arc
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Coordinates.circle
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Coordinates.none
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Coordinates.Matches.pair
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Coordinates.Matches.join
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Coordinates.rows
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Loop.angular
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Attachment.tree
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Shelling.faces
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Shelling.panel
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.unit_mem
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Ray.restore
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Ray.unique
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Ray.point
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.pair_restore
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.two_points
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.side_ne
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.end_points
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.one_point
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.DiskLinks.interior
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.DiskLinks.boundary
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.DiskLinks.cap
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.DiskLinks.reversed
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.DiskLinks.corner
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.DiskLinks.through
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.DiskLinks.tip
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.finite_contact
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.contained
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.last_ray
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.exterior_ray
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.splice
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Ray.sub
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Ray.either
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Loop.ray
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.pair_eq
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.meet
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.square
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Division.border
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Division.sphere
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Division.component
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.compatible
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Division.side
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.polygon
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Line.parts
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Line.ends
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Line.flip
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Line.mounted
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Line.split
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Line.initial
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.PrefixArc.ends
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.PrefixArc.drop
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.middle
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Wing.dense
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Wing.noMark
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Wing.touch
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Wing.vertices
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Wing.lands
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Wing.span
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Band.chopped
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Band.matching
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Band.drawn
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Band.eye
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Band.trim
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.mountedEnds
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Ribbon.neighborhood
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Ribbon.Shape.ribbon
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Ribbon.shape
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Ribbon.Shape.geometry
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Ribbon.Shape.closed
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Ribbon.Shape.points
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Line.profile
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Ribbon.Shape.split
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.Ribbon.Shape.remainder
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.ordinary
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.strip
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.differentFlags
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports.orderedEnds
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Tile.patches
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.cuts
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.box_mono
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.edges_of_box
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Rectangle.tile
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.in_box
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.column_in
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.row_in
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.square_image
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Adapted.vertex
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Adapted.stub
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Adapted.wing
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.full_box
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.full_border
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.midline
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.disjoint_columns
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.make_ribbon
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.three_arcs
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Ray.direction
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.ray_neq
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.pair_marks
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.unit_link
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Interval.flip
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.inside_point
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Three.rotate
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Interval.insert
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Interval.append
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Interval.refine
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Three.realize
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Circle.number
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.ordered_interval
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.OrdinaryLinks.mark
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Tile.sub
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.Triangulation.disks
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.assigned
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.ordered_line
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.arc_open
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.zip_shape
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.short_patch
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.neighborhood
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.same_order
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.realization
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas.plane
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.run
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.atom
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.expand
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.spread
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.agree
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.diff
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.attach
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.tip
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.blank
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.remove
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.contraction
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.square
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.face
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Graded.comp
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Commutes.comp
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.stable
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.build_eq
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.by_faces
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.commutes
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.cycle
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.fan_nil
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.fan_eq
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.fan_map
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.fan_face
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.fan_grade
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.hom_nil
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.hom_cons
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.hom_eq
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.InSet.sub
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.hom_image
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.fan_image
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.front_of_mem
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.front_of_not
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.front_plain
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.front_cone
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.front_d
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.front_eq
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.front_sub
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.member
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.seen_mono
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.seen_eq
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.order_nil
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.order_step
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.order_sub
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.external_order
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.order_map
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.order_fixed
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.order_grade
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Maps.comp
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.unfold_at
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.rotate
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.trace_swap
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.trace_homotopy
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.tr_id
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.simplex
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.base_face
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.maps_d
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.simplex_sum
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.add_sample
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.sample_count
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.euler_trace
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.MeshBound.sub
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Small.sub
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Small.mono
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.ball
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.center_mem
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.half_dist
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.rate_mono
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.rate_nonneg
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.center_bound
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.subdiv_inside
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.smaller
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.refine_grade
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.refine_map
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.refine_nil
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.refine_inside
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.refine_bound
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.fine
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.compact_total
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.open_star
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.star_self
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.star_mem
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.centers
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.choose_radius
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Choice.hits
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.carried
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Choice.chain
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Choice.vertices
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Choice.same_piece
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Choice.nearby
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.whole
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.model
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Model.trace_id
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Model.trace_loop
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.push_pt
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.push_grade
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.push_map
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.radius
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.Bound.shrink
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.image_small
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.cross_maps
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.trip_close
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.cross_trace
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.compare
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.act_mem
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.act_left
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.act_cont
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris.homeomorphic
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.still
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.trans
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.slides
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.vacant
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.same_pair
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.close
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.map_mem
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.Exchange.trans
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.exchange
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.domain
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.shift
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.route
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.of_slides
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.perm
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Together.iff_slides
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.open_slab
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.image_part
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.track
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.slide_back
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Isotopy.tracks_iff
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.related_iff_simultaneous
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.arrow_eq_simultaneous
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.embed_eq_simultaneous
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.injective
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.segment
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.plane
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.profile
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.horizontal
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.wall_chart
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.wall_near
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Trivalent.cylinder
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.object_injective
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.rays_mono
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.trace
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Directed.vertex
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Directed.tip
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Directed.separate
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Directed.node
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Directed.edge
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Directed.trivalent
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.orient
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.drawing
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.along
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.outgoing
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.realized
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Oriented.trivalent
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Oriented.ext
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.source_eq
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.target_eq
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.at_cut
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.boundary_cut
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.identity_comp
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.comp_identity
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.comp_assoc
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.represented
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.cylinder
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.stack
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.cuts
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.surjective
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.agrees
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.classes_mk
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.point_xy
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.point_depth
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.point_self
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.coord
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.depth_cont
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.zero_mem
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.aff_depth
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.positive
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.stretch_cont
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.squeeze_cont
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.stretch_depth
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.stretch_start
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.stretch_finish
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.closed_exterior
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.extended_eq
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.zone_closed
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.outside_to
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.outside_from
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.from_mem
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.to_mem
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.from_maps
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.to_maps
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.from_to
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.to_from
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.from_cont
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.to_cont
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.inner
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.preserve
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.preserve_inv
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.on_zone
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.off_zone
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.undo
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.change_cont
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.forward
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.backward
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.initial
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.no_zone
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.stationary
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.below_iff
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.slab_iff
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.finish
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.far_stretch
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.near_mem
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.far_mem
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.depth_finish
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.end_off
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.end_on
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Chart.image
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.GenericAt.unit
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.transfer
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.inserted
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.insert_foam
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.straighten
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.generic
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.strip_open
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.strip_mem
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.point_distance
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.point_zero
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.good_open
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.good_zero
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.bad_nonempty
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.width_pos
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.width_cont
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.shrink_mem
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.closed_displaced
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.width_point
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.shrink_depth
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.shrink_fixed
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.fitted_zero
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.fitted_not_zero
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.horizontal_side
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.side_neighborhood
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.separate_signs
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.witness
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.side_depth
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.side_xy
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.side_fixed
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.side_strip
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.aligned_zero
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.orient
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.aligned_bound
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.inner
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.Tubular.genericAt
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.tubular_iff
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.PairChart.maps
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.PairChart.target
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.PairChart.back
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.PairChart.drop
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.PairChart.set_depth
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.PairChart.reset_on
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.PairChart.reset_base
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.pairChart_iff
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Straighten.straighten_pair
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.sign_neg
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.side_neg
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.high_neg
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.cross_neg
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.near_sign
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.cell
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.compact
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.control
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.first
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.last
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.part_mem
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.step
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.common
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.balance
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.invariant
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.final_row
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.first_row
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.obstruction
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.loop_ne
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.outer_mem
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.inner_mem
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.apart
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.clear_small
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Winding.nonplanar
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.pull
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.chart
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.neighborhood
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.planar
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.chart_back
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.three_inj
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.three_maps
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.no_pages
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.four_inj
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.four_cont
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.spike_zero
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.four_maps
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.no_four
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.ordinary_mem
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.singular
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.ambient_pull
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.intrinsic
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.column
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.product
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Seam.product_setwise
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.support
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.SupportCut.closed
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.supportCut_iff
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.internal
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.nodup
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.inside
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.boundary
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.moving_seam
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.seams
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.open_regular
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.motion
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.SupportCut.related
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.homeoEuler
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.image_count
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.counts
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.degree_eq
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.band_eq
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.isotopy_invariant
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.simultaneous
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.classValue_mk
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.degree_mk
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.evaluation_mk
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.evaluation_at
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.isotopy_formula
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.stretch_wires
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.in_image
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.split_enclosure
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.slices
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.floor_pos
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.stack_pos
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.cap
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.closed
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.half_closed
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.Represents.inSlab
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Arrow.ext
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.InSlab.marked
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.InSlab.degree
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.InSlab.concat
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.InSlab.stack_foam
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.InSlab.comp_degree
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Family.injective
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Family.exact
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.identityPL
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Slices.flat
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.straight_plane
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.StraightCut.closed
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.GenericPlane.genericAt
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.charts
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.foam
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.affine
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.directed
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.segment
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.wires
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.positive
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.remove_vertex
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.negative
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.through
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.across
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.triangle
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.poly
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.up
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.poly_slab
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Truncate.wires_slab
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.ClosedCut.actual
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Incoming.wires
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Incoming.foam
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Incoming.bound
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Incoming.planeDown
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Incoming.planeUp
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Incoming.planeSlide
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Incoming.section_at
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Incoming.top
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Scene.Incoming.floor
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.incoming
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.admit_empty
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Admits.next
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.closed_iff
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Actual.inSlab
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.representative
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.exact
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.injective
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.raw
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.source
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.image
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.forget_half
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.half_mk
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.model
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.forget_identity
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.cylinder
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.admits_iff
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.forget_comp
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.identity_comp
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.comp_identity
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.assoc
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.stack
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.stack_exact
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.degree_mk
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.degree_comp
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.onScene_dots
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.finite
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.covered_band
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.formula
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.regular
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.at_point
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.mem
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.near
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.retained
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.paint
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.count
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.dot_lemma
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.along
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.point_value
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.dots
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.Link.invariant
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.read_value
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.invariant
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.Raw.value_at
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.support_iff
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.equal_iff
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.coordinate_half
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.coordinate_mk
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.on_support
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.on_half
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.result
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.realization
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.proposition_5_1
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.word_exists
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.Result.admits
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.Result.all_arrows
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab.WebObject.Cut.plane_realization
#print axioms JFlat.Disk.MarkedInput.CutTests.Matches.gram
#print axioms JFlat.Disk.MarkedInput.CutTests.Matches.images
#print axioms JFlat.Disk.MarkedInput.CutTests.Matches.basis
#print axioms JFlat.Disk.MarkedInput.CutTests.Site.samples
#print axioms JFlat.Disk.MarkedInput.CutTests.Site.coordinates
#print axioms JFlat.Disk.MarkedInput.CutTests.physical
#print axioms JFlat.Disk.MarkedInput.CutTests.kr
#print axioms JFlat.Disk.MarkedInput.CutTests.from_words
#print axioms JFlat.Disk.MarkedInput.CutTests.unit
#print axioms JFlat.Disk.MarkedInput.CutTests.same_state
#print axioms JFlat.Disk.MarkedInput.CutTests.enumerated
#print axioms JFlat.Disk.MarkedInput.CutTests.exhibit_entries
#print axioms JFlat.Disk.MarkedInput.CutTests.Sites.spans
#print axioms JFlat.Disk.MarkedInput.CutTests.Sites.bases
#print axioms JFlat.Disk.MarkedInput.CutTests.Sites.dimensions
#print axioms JFlat.Disk.MarkedInput.CutTests.Sites.degrees
#print axioms JFlat.Disk.MarkedInput.CutTests.Sites.obstruction
#print axioms JFlat.Disk.MarkedInput.CutTests.replace_left
#print axioms JFlat.Disk.MarkedInput.CutTests.replace_right
#print axioms JFlat.Disk.MarkedInput.CutTests.Site.weight_eq
#print axioms JFlat.Disk.MarkedInput.CutTests.Site.measures
#print axioms JFlat.Disk.MarkedInput.CutTests.Site.inserts
#print axioms JFlat.Disk.MarkedInput.CutTests.Site.determined
#print axioms JFlat.Boundary.Restriction.extend_gen
#print axioms JFlat.Boundary.Restriction.read
#print axioms JFlat.Boundary.Restriction.of_sample
#print axioms JFlat.Boundary.Restriction.inspect_test
#print axioms JFlat.Boundary.Restriction.descends
#print axioms JFlat.Boundary.Restriction.pair
#print axioms JFlat.Boundary.Restriction.bijective
#print axioms JFlat.Boundary.Restriction.entry
#print axioms JFlat.Boundary.Restriction.homogeneous
#print axioms JFlat.Disk.MarkedInput.CutTests.Site.enter_degree
#print axioms JFlat.Disk.MarkedInput.CutTests.Site.pick_degree
#print axioms JFlat.Disk.MarkedInput.CutTests.Site.pick_entries
#print axioms JFlat.Disk.MarkedInput.CutTests.Site.represents
#print axioms JFlat.Disk.MarkedInput.CutTests.Site.reads_state
#print axioms JFlat.Disk.MarkedInput.CutTests.Site.supported
#print axioms JFlat.Disk.MarkedInput.CutTests.single_row
#print axioms JFlat.Disk.MarkedInput.CutTests.Site.full
#print axioms JFlat.Disk.MarkedInput.CutTests.projection
#print axioms JFlat.Disk.MarkedInput.CutTests.shifts
#print axioms JFlat.Disk.MarkedInput.CutTests.Sites.realize
#print axioms JFlat.Disk.MarkedInput.CutTests.Sites.closed_values
#print axioms JFlat.Boundary.Restriction.commute
#print axioms JFlat.Boundary.Restriction.inverse
#print axioms JFlat.Boundary.Restriction.middle_test
#print axioms JFlat.Boundary.Restriction.unique
#print axioms JFlat.Boundary.Restriction.range_iff
#print axioms JFlat.Boundary.Restriction.kernel
#print axioms JFlat.Boundary.Restriction.edge_map
#print axioms JFlat.Boundary.Restriction.corner
#print axioms JFlat.Boundary.Restriction.profile
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Tables.lengths
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Tables.counts
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Tables.degree
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Tables.descend_spec
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Tables.walk_sound
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Tables.of_check
#print axioms JFlat.Disk.MarkedInput.CutTests.Site.plane
#print axioms JFlat.Disk.MarkedInput.CutTests.Site.drawing
#print axioms JFlat.Disk.MarkedInput.CutTests.Site.realize
#print axioms JFlat.Disk.MarkedInput.CutTests.Site.onto
#print axioms JFlat.Disk.MarkedInput.CutTests.Site.represent
#print axioms JFlat.Disk.MarkedInput.CutTests.Site.degree
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Tables.replay
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Tables.checked
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Tables.input
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Tables.words
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Tables.selected
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.prescription_view
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.prescription_mem
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.prescription_edge
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.rim_iff
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.at_vertex
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.segment_interval
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.arc
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.plane
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.prescription_rim
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.prescription_plane
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.toHalf_top
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.toHalf_edges
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.toHalf_degree
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.toHalf_legal
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.castPainting_value
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.toHalf_value
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.collar_contribution
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.toHalf_over
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.toHalf_entries
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.on_bar
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.at_strip
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.at_index
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.at_corner
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.reference
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.injective
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.node_in
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.Separated.transfer
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary.separated
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Tables.cycle_spec
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Tables.orbit_spec
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Tables.follow
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Tables.turn_back
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Tables.contact
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Tables.joined_spec
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Tables.verify_sound
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Tables.planar
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Tables.same_record
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Tables.same_value
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Tables.from_result
#print axioms JFlat.Disk.MarkedInput.CutTests.proposition_5_1
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.piece_rank
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.degree_zero
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.dimensions
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.both
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.physical
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.kr
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.from_words
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.replay
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.data
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.span_le
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.missing
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.triple
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.forward_zero
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.back_zero
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.joined
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.origins
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.in_span
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.minus_five
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.ordinary_row
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.lifted
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.smaller
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.spans
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.proposition_5_4
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.acts
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.onward
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.initial
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.smooth
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.at_point
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.mem
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.near
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.retained
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.paint
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.count
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.smooth_ends
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.slice
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.ends
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.collared
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.actual
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.evaluate
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.stacked
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.composed_state
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.singular
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.align
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.SimpleLink.standard
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.SimpleLink.contraction
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.SimpleLink.simplify
#print axioms JFlat.Disk.Unbounded.Shell.Joint.Local.SimpleLink.sound
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.data_fans
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.fan_input
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.fan_models
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.eight_fans
#print axioms JFlat.Disk.MarkedInput.c_fans
#print axioms JFlat.Disk.MarkedInput.w_fans
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.inner_node
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.inner_bar
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.sheet
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.ordinary_vertex
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Triangulated.ordinaryOfLinks
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.no_third
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.tri_zero
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.shared_edge
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.rays_eq
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.pageCoord_eq
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.bar_iff
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.radial_axis
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.reaches
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.bar_chart
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.open_part
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.chart
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.compact_simplex
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.on_page
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.param_chart
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.coord_continuous
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.coord_zero
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.different_numbers
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.coord_at
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.coord_injective
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.coord_contact
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.tri_offset
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.offset_add
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.coord_add
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.share_ray
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.shared
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.coord_iff
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.ordered
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.rotate
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.flip
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.diff
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.mem
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.pool_of_mem
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.in_pool
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.one_to_one
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.inside
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.Order.contact
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.vertex_order
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.bar_order
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.pair_eq
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.vertex_chart
#print axioms JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.StripChart.face_chart
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.first
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.second
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.sections
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.axes
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.wires
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.bounds
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.foam
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.certified
#print axioms JFlat.Disk.MarkedInput.CutTests.Sites.composes
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.colors
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.expand
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.contribution
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.entries
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.weight
#print axioms JFlat.Disk.MarkedInput.CutTests.Stage.Alignment.grading
#print axioms JFlat.Disk.Transfer.BasisData.bijective
#print axioms JFlat.Disk.Transfer.Arrow.graded
#print axioms JFlat.Disk.Transfer.Arrow.at_both
#print axioms JFlat.Disk.Transfer.Arrow.ranks
#print axioms JFlat.Disk.Transfer.Arrow.paired_map
#print axioms JFlat.Disk.Transfer.Arrow.coordinates
#print axioms JFlat.Disk.Transfer.Arrow.apply
#print axioms JFlat.Disk.Transfer.Arrow.exact_one
#print axioms JFlat.Disk.Transfer.Arrow.at_corner
#print axioms JFlat.Disk.Transfer.Arrow.paired_corner
#print axioms JFlat.Disk.Transfer.central_unique
#print axioms JFlat.Disk.Transfer.two_pairs
#print axioms JFlat.Disk.Transfer.four
#print axioms JFlat.Disk.Transfer.split_at
#print axioms JFlat.Disk.Transfer.unique_edge
#print axioms JFlat.Disk.Transfer.local_edge
#print axioms JFlat.Disk.Transfer.plus
#print axioms JFlat.Disk.Transfer.shared
#print axioms JFlat.Disk.Transfer.occurs
#print axioms JFlat.Disk.Transfer.ClosedFamily.dot
#print axioms JFlat.Disk.Transfer.ClosedFamily.read_table
#print axioms JFlat.Disk.Transfer.ClosedFamily.read_zero
#print axioms JFlat.Disk.Transfer.Selection.grades
#print axioms JFlat.Disk.Transfer.Selection.recover
#print axioms JFlat.Disk.Transfer.Selection.factor_one
#print axioms JFlat.Disk.Transfer.Graded.dual
#print axioms JFlat.Disk.Transfer.dual_polynomial
#print axioms JFlat.Disk.Transfer.Selection.factor
#print axioms JFlat.Disk.Transfer.Selection.ordinaryGram_eq
#print axioms JFlat.Disk.Transfer.Selection.gram
#print axioms JFlat.Disk.Transfer.Selection.pullback
#print axioms JFlat.Disk.Transfer.Selection.complete
#print axioms JFlat.Disk.Transfer.Exterior.act
#print axioms JFlat.Disk.Transfer.Exterior.exact
#print axioms JFlat.Disk.Transfer.Exterior.chain
#print axioms JFlat.Disk.Transfer.Exterior.entry
#print axioms JFlat.Disk.Transfer.Exterior.entry_key
#print axioms JFlat.Disk.Transfer.Allowed.trans
#print axioms JFlat.Disk.Transfer.Saturated.unit_zero
#print axioms JFlat.Disk.Transfer.Saturated.support
#print axioms JFlat.Disk.Transfer.retract
#print axioms JFlat.Disk.Transfer.descend
#print axioms JFlat.Disk.Transfer.binary_exact
#print axioms JFlat.Disk.Transfer.disjoint
#print axioms JFlat.Disk.Transfer.flow_chain
#print axioms JFlat.Disk.Transfer.flow_exact
#print axioms JFlat.Disk.Transfer.Gluing.unit_column
#print axioms JFlat.Disk.Transfer.Gluing.integral_column
#print axioms JFlat.Disk.Transfer.Gluing.on_class
#print axioms JFlat.Disk.Transfer.Gluing.chain
#print axioms JFlat.Disk.Transfer.exponent_eq
#print axioms JFlat.Disk.Transfer.reconstruct
#print axioms JFlat.Disk.Transfer.at_one
#print axioms JFlat.Disk.Transfer.Graded.at_zero
#print axioms JFlat.Disk.Transfer.polynomial_zero
#print axioms JFlat.Disk.Transfer.polynomial_id
#print axioms JFlat.Disk.Transfer.Move.polynomial_image
#print axioms JFlat.Disk.Transfer.Move.images
#print axioms JFlat.Disk.Transfer.Move.recover
#print axioms JFlat.Disk.Transfer.Move.rank
#print axioms JFlat.Disk.Transfer.Move.chain
#print axioms JFlat.Disk.Transfer.Move.state_corner
#print axioms JFlat.Disk.Transfer.Graded.comp
#print axioms JFlat.Disk.Transfer.polynomial_mul
#print axioms JFlat.Disk.Transfer.specialize_mul
#print axioms JFlat.Disk.Transfer.compositions
#print axioms JFlat.Disk.Transfer.Saturated.unit_polynomial
#print axioms JFlat.Disk.Transfer.Saturated.solve_polynomial
#print axioms JFlat.Disk.Transfer.Saturated.solve_zero
#print axioms JFlat.Disk.Transfer.Saturated.ranks
#print axioms JFlat.Disk.Transfer.Selection.identity
#print axioms JFlat.Disk.Transfer.Selection.test_columns
#print axioms JFlat.Disk.Transfer.Selection.vector_eq
#print axioms JFlat.Disk.Transfer.Selection.unit_vector
#print axioms JFlat.Disk.Transfer.Selection.onto
#print axioms JFlat.Disk.Transfer.Selection.pairing
#print axioms JFlat.Disk.Transfer.Selection.radical
#print axioms JFlat.Disk.Transfer.Selection.equiv_class
#print axioms JFlat.Disk.Transfer.principal
#print axioms JFlat.Disk.Transfer.ClosedFamily.select
#print axioms JFlat.Disk.Transfer.flow_rank
#print axioms JFlat.Disk.Transfer.Arrow.count
#print axioms JFlat.Disk.Transfer.Saturated.unit_one
#print axioms JFlat.Disk.Transfer.Saturated.solve_eq
#print axioms JFlat.Disk.Transfer.Saturated.graded_solution
#print axioms JFlat.Disk.Transfer.Saturated.inverse_grades
#print axioms JFlat.Disk.Transfer.shifts
#print axioms JFlat.Disk.Transfer.four_corners
#print axioms JFlat.Disk.Transfer.Exterior.count
#print axioms JFlat.Disk.Transfer.Exterior.section_five
#print axioms JFlat.Disk.Transfer.recover_store
#print axioms JFlat.Disk.Transfer.weighted_dot
#print axioms JFlat.Disk.Transfer.power_eq
#print axioms JFlat.Disk.Transfer.conjugate
#print axioms JFlat.Disk.Transfer.Exterior.in_corner
#print axioms JFlat.Disk.Transfer.Exterior.pull
#print axioms JFlat.Disk.Transfer.Exterior.determine
#print axioms JFlat.Disk.Transfer.Exterior.lift
#print axioms JFlat.Disk.Transfer.Exterior.restrict_ink
#print axioms JFlat.Disk.Transfer.Exterior.restrict_bijective
#print axioms JFlat.Disk.Transfer.Exterior.identify_ink
#print axioms JFlat.Disk.Transfer.Exterior.identify_read
#print axioms JFlat.Disk.Transfer.Exterior.identify_symm_ink
#print axioms JFlat.Disk.Transfer.colored_iff
#print axioms JFlat.Disk.Transfer.active_iff
#print axioms JFlat.Disk.Transfer.active
#print axioms JFlat.Disk.Transfer.colored_congr
#print axioms JFlat.Disk.Transfer.ink_key
#print axioms JFlat.Disk.Transfer.ink_eq
#print axioms JFlat.Disk.Transfer.ink_colored
#print axioms JFlat.Disk.Transfer.ink_ext
#print axioms JFlat.Disk.Transfer.ink_pack
#print axioms JFlat.Disk.Transfer.Exterior.fresh_of_cut
#print axioms JFlat.Disk.Transfer.Exterior.same
#print axioms JFlat.Disk.Transfer.Exterior.identifyCut_ink
#print axioms JFlat.Disk.Transfer.Exterior.identifyCut_read
#print axioms JFlat.Disk.Transfer.Exterior.corners_eq
#print axioms JFlat.Disk.Transfer.Exterior.same_corners
#print axioms JFlat.Disk.Transfer.Exterior.identifyCorners_ink
#print axioms JFlat.Disk.Transfer.join_iff
#print axioms JFlat.Disk.Transfer.in_join
#print axioms JFlat.Disk.Transfer.join_ext
#print axioms JFlat.Disk.Transfer.join_lift
#print axioms JFlat.Disk.Transfer.fuse_pair
#print axioms JFlat.Disk.Transfer.fuse_const
#print axioms JFlat.Disk.Transfer.weld_const
#print axioms JFlat.Disk.Transfer.weld_pair
#print axioms JFlat.Disk.Transfer.relabel_iff
#print axioms JFlat.Disk.Transfer.in_relabel
#print axioms JFlat.Disk.Transfer.relabel_ext
#print axioms JFlat.Disk.Transfer.weld_lift
#print axioms JFlat.Disk.Transfer.weld_disjoint
#print axioms JFlat.Disk.Transfer.weld_other
#print axioms JFlat.Disk.Transfer.Exterior.old_edges
#print axioms JFlat.Disk.Transfer.Exterior.outer_iff
#print axioms JFlat.Disk.Transfer.Exterior.listed_iff
#print axioms JFlat.Disk.Transfer.Exterior.exteriorKey_injective
#print axioms JFlat.Disk.Transfer.Exterior.first_four
#print axioms JFlat.Disk.Transfer.Exterior.portsAt_eq
#print axioms JFlat.Disk.Transfer.Exterior.expand_outer
#print axioms JFlat.Disk.Transfer.Exterior.listed_eq
#print axioms JFlat.Disk.Transfer.Exterior.match_iff
#print axioms JFlat.Disk.Transfer.Table.read_step
#print axioms JFlat.Disk.Transfer.Table.read_range
#print axioms JFlat.Disk.Transfer.Table.read_pair
#print axioms JFlat.Disk.Transfer.Table.splice_form
#print axioms JFlat.Disk.Transfer.splice_eq
#print axioms JFlat.Disk.Transfer.SameKeys.refl
#print axioms JFlat.Disk.Transfer.SameKeys.symm
#print axioms JFlat.Disk.Transfer.SameKeys.move_ink
#print axioms JFlat.Disk.Transfer.SameKeys.cancel
#print axioms JFlat.Disk.Transfer.SameKeys.equiv_ink
#print axioms JFlat.Disk.Transfer.CutPair.rotate_first
#print axioms JFlat.Disk.Transfer.CutPair.rotate_labels
#print axioms JFlat.Disk.Transfer.CutPair.rotate_colors
#print axioms JFlat.Disk.Transfer.CutPair.cut_form
#print axioms JFlat.Disk.Transfer.CutPair.split_of_cut
#print axioms JFlat.Disk.Transfer.CutPair.Split.edges_iff
#print axioms JFlat.Disk.Transfer.CutPair.Split.colored_iff
#print axioms JFlat.Disk.Transfer.CutPair.same_keys
#print axioms JFlat.Disk.Transfer.layout_of
#print axioms JFlat.Disk.Transfer.code_layout
#print axioms JFlat.Disk.Transfer.code_iff
#print axioms JFlat.Disk.Transfer.tile
#print axioms JFlat.Disk.Transfer.nonzero
#print axioms JFlat.Disk.Transfer.local_weight
#print axioms JFlat.Integral.Tests.read_sum
#print axioms JFlat.Integral.Tests.missing_coordinate
#print axioms JFlat.Integral.Tests.intrinsic
#print axioms JFlat.Integral.same_lattice
#print axioms JFlat.Disk.W4Index.independent_mod_radical
#print axioms JFlat.Disk.W4Index.binary_line_eq
#print axioms JFlat.Disk.W4Index.pairing_quotient
#print axioms JFlat.Disk.W4Index.incoming_spans
#print axioms JFlat.Disk.W4Index.kernel_radical
#print axioms JFlat.Disk.W4Index.Slice.checked
#print axioms JFlat.Disk.W4Index.Slice.picked
#print axioms JFlat.Disk.W4Index.Slice.included
#print axioms JFlat.Disk.W4Index.Slice.restrict
#print axioms JFlat.Disk.W4Index.Slice.include_rOne
#print axioms JFlat.Disk.W4Index.Slice.nonzero
#print axioms JFlat.Disk.W4Index.Slice.of_check
#print axioms JFlat.Disk.W4Index.Slice.facts
#print axioms JFlat.Disk.W4Index.Slice.grading
#print axioms JFlat.Disk.W4Index.Slice.skip
#print axioms JFlat.Disk.W4Index.Slice.degree_one
#print axioms JFlat.Disk.W4Index.Slice.nullity
#print axioms JFlat.Disk.W4Index.Slice.dims
#print axioms JFlat.Disk.W4Index.Slice.independent
#print axioms JFlat.Disk.W4Index.Slice.vanishes
#print axioms JFlat.Disk.W4Index.Slice.split_kernel
#print axioms JFlat.Disk.W4Index.Slice.compare
#print axioms JFlat.Disk.W4Index.Slice.empty_piece
#print axioms JFlat.Disk.W4Index.Slice.slot_injective
#print axioms JFlat.Disk.W4Index.Slice.read_slot
#print axioms JFlat.Disk.W4Index.Slice.extend_injective
#print axioms JFlat.Disk.W4Index.Slice.off_slot
#print axioms JFlat.Disk.W4Index.Slice.coordinates
#print axioms JFlat.Disk.W4Index.Slice.row
#print axioms JFlat.Disk.W4Index.Slice.integral_kernel
#print axioms JFlat.Disk.W4Index.Slice.shift_checked
#print axioms JFlat.Disk.W4Index.Slice.shift_entry
#print axioms JFlat.Disk.W4Index.Slice.recover
#print axioms JFlat.Disk.W4Index.characterize
#print axioms JFlat.Disk.MarkedInput.Theory.intrinsic
#print axioms JFlat.Disk.W4Index.smaller_quotient
#print axioms JFlat.Disk.W4Index.specialize_unit
#print axioms JFlat.Disk.W4Index.Slice.reduce_member
#print axioms JFlat.Disk.W4Index.Slice.faithful_one
#print axioms JFlat.Disk.W4Index.Slice.smaller_dimension
#print axioms JFlat.Disk.W4Index.Slice.notebook
#print axioms JFlat.Disk.W4Index.Slice.actual
#print axioms JFlat.Disk.W4Index.weight_coeff
#print axioms JFlat.Disk.W4Index.weight_product
#print axioms JFlat.Disk.W4Index.graded_solution
#print axioms JFlat.Disk.W4Index.pair_list
#print axioms JFlat.Disk.W4Index.disk_coordinates
#print axioms JFlat.Disk.W4Index.shorter_mul
#print axioms JFlat.Disk.W4Index.compare_lists
#print axioms JFlat.Disk.MarkedInput.Theory.disk_lists
#print axioms JFlat.Disk.MarkedInput.CutTests.Seam.three
#print axioms JFlat.Disk.MarkedInput.CutTests.Seam.unique
#print axioms JFlat.Disk.MarkedInput.CutTests.Seam.full
#print axioms JFlat.Disk.MarkedInput.CutTests.Seam.Segment.same
#print axioms JFlat.Disk.MarkedInput.CutTests.Seam.Node.opposite
#print axioms JFlat.Disk.MarkedInput.CutTests.Seam.Node.even
#print axioms JFlat.Disk.MarkedInput.CutTests.Seam.nodes
#print axioms JFlat.Disk.MarkedInput.CutTests.Seam.visible
#print axioms JFlat.Disk.MarkedInput.CutTests.Seam.border_iff
#print axioms JFlat.Disk.MarkedInput.CutTests.Seam.Incidence.right_eq
#print axioms JFlat.Disk.MarkedInput.CutTests.Seam.Incidence.complete
#print axioms JFlat.Disk.MarkedInput.CutTests.Seam.Incidence.parity
#print axioms JFlat.Disk.MarkedInput.CutTests.SeamAtlas.even
#print axioms JFlat.Disk.MarkedInput.CutTests.SeamAtlas.no_triple
#print axioms JFlat.Disk.W4Index.Stars.checked
#print axioms JFlat.Disk.W4Index.Stars.facts
#print axioms JFlat.Disk.W4Index.Stars.dot
#print axioms JFlat.Disk.W4Index.Stars.pair
#print axioms JFlat.Disk.W4Index.Stars.invertible
#print axioms JFlat.Disk.W4Index.Stars.line
#print axioms JFlat.Disk.W4Index.Stars.nz
#print axioms JFlat.Disk.W4Index.Stars.forced
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.observe_unit
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.vanishing
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.off_weight
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.row_sum
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.row_orthogonal
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.zero_piece
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.primitive
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.indivisible
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.index_one
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.determinant
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.extends_of_nonzero
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.no_generator
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.no_lift
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.lattice_gap
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.solve
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.dimension_178
#print axioms JFlat.Disk.MarkedInput.CutTests.Oblique.theorem_5_6
#print axioms JFlat.ShortFacet.Facet.even
#print axioms JFlat.ShortFacet.Facet.classify
#print axioms JFlat.ShortFacet.Counts.total
#print axioms JFlat.ShortFacet.Counts.identity
#print axioms JFlat.ShortFacet.Counts.positive
#print axioms JFlat.ShortFacet.Counts.short
#print axioms JFlat.ShortFacet.collect
#print axioms JFlat.ShortFacet.reduce
#print axioms JFlat.Negative.image
#print axioms JFlat.Negative.bound
#print axioms JFlat.Dodecahedron.source_span
#print axioms JFlat.Dodecahedron.collars_le
#print axioms JFlat.Dodecahedron.upper
#print axioms JFlat.Dodecahedron.lattice
#print axioms JFlat.Dodecahedron.checked
#print axioms JFlat.Dodecahedron.certificate
#print axioms JFlat.Dodecahedron.dimension_58
#print axioms JFlat.Dodecahedron.theorem_5_8
