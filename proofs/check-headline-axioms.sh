#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"

bash check-exact-float-boundary.sh

check_axioms() {
  local theorem=$1
  local module=$2
  local output
  local axioms
  local unexpected

  if output="$(printf 'import %s\n#print axioms %s\n' "$module" "$theorem" |
    lake env lean --stdin 2>&1)"; then
    :
  else
    printf 'Failed to check axioms for %s (module %s):\n%s\n' "$theorem" "$module" "$output" >&2
    exit 1
  fi
  printf '%s\n' "$output"
  if [[ "$output" == "'$theorem' does not depend on any axioms" ]]; then
    return
  fi

  if [[ "$output" != "'$theorem' depends on axioms: ["*"]" ]]; then
    printf 'Unrecognized axiom output for %s:\n%s\n' "$theorem" "$output" >&2
    exit 1
  fi
  axioms="$(printf '%s\n' "$output" |
    tr '\n' ' ' |
    sed -n 's/.*depends on axioms: \[\([^]]*\)\].*/\1/p' |
    tr ',' '\n' |
    sed 's/^ *//;s/ *$//' |
    sed '/^$/d')"
  if [[ -z "$axioms" ]]; then
    printf 'Could not parse axioms for %s\n' "$theorem" >&2
    exit 1
  fi
  unexpected="$(printf '%s\n' "$axioms" |
    grep -vE '^(propext|Classical\.choice|Quot\.sound)$' || true)"
  if [[ -n "$unexpected" ]]; then
    printf 'Non-standard axioms in %s:\n%s\n' "$theorem" "$unexpected" >&2
    exit 1
  fi
}

for theorem in root_iff integer_roots_count half_integer_roots_count roots_nodup \
  roots_count simpleRoots_are_roots coxeterOrbit_valid; do
  check_axioms "TessellaExact.E8.$theorem" TessellaExact.E8Roots
done
for theorem in edges_count edges_nodup edge_mem_iff edge_mem_iff_nearest nearest; do
  check_axioms "TessellaExact.E8.$theorem" TessellaExact.E8Edges
done
for theorem in coxeter_permutes_roots coxeterOrbitIndices_valid; do
  check_axioms "TessellaExact.E8.$theorem" TessellaExact.E8Coxeter
done
for theorem in basis_gram unimodular even_lattice self_dual span_iff \
  lattice_iff_double root_shell_double real_root_shell; do
  check_axioms "TessellaExact.E8.$theorem" TessellaComplex.E8Lattice
done
for theorem in unit_decoding units_count units_nodup units_norm units_inverse \
  roots_correspond rootShell_nodup; do
  check_axioms "TessellaExact.Icosian.$theorem" TessellaExact.Icosians
done
for theorem in toReal_injective toConjugateReal_add toConjugateReal_sub \
  toConjugateReal_mul weighted_trace; do
  check_axioms "TessellaExact.ZPhi.$theorem" TessellaComplex.E8Icosians
done
for theorem in numerator_mul numerator_norm toQuaternion_add toQuaternion_scale \
  toQuaternion_mul toQuaternion_injective quaternion_normSq mul_assoc \
  toE8_ofE8 ofE8_toE8 simple_gram weightedInner_ofE8 lattice_isometry \
  orthogonalEmbedding_dot orthogonalPhysical_normSq root_coefficients_reconstruct \
  rootCoefficients_basis; do
  check_axioms "TessellaExact.Icosian.$theorem" TessellaComplex.E8Icosians
done
for theorem in units_closed mem_units_iff_norm_one unit_group_card unit_quaternion_norm \
  unit_quaternion_mul unit_quaternion_injective normalized_shell_radii \
  euclidean_shell_radii root_shell_iff root_map_injective; do
  check_axioms "TessellaExact.Icosian.$theorem" TessellaComplex.IcosianUnits
done
for theorem in normal_neg_closed conjugate_normals_are_swapped generateBox_sound \
  generateBoxChecked_ok generateBoxChecked_rejects generateBox_count_le; do
  check_axioms "TessellaExact.ElserSloane.$theorem" TessellaExact.ElserSloane
done
for theorem in isPositive_iff accepted_iff internalQuaternion_mul internalQuaternion_conjugate \
  window_mul_left window_mul_right window_conjugate accepted_mul_left accepted_mul_right \
  accepted_conjugate window_zero window_coord_bounds accepted_phi pointSet_mul_left \
  pointSet_mul_right pointSet_inflation; do
  check_axioms "TessellaExact.ElserSloane.$theorem" TessellaComplex.ElserSloane
done
for theorem in internalPoint_injective no_translation; do
  check_axioms "TessellaExact.ElserSloane.$theorem" TessellaComplex.ElserSloane
done
for theorem in weighted_norm_lower_bound norm_product_lower_bound internal_difference_bound \
  separation_pos uniform_discreteness; do
  check_axioms "TessellaExact.ElserSloane.$theorem" TessellaComplex.ElserSloaneDelone
done
for theorem in roundIcosian_bounds coverDepth_contracts coveringRadius_pos relative_denseness; do
  check_axioms "TessellaExact.ElserSloane.$theorem" TessellaComplex.ElserSloaneDensity
done
for theorem in inPhysicalBox_iff accepted_box_basis_bound mem_generateBox_iff; do
  check_axioms "TessellaExact.ElserSloane.$theorem" TessellaComplex.ElserSloaneGenerator
done
for theorem in fixed_coxeter_not_phi_linear fixed_coxeter_cube_not_phi_linear; do
  check_axioms "TessellaExact.Icosian.$theorem" TessellaComplex.E8CoxeterSplit
done
for theorem in h4Coxeter_scale h4Coxeter_units h4Coxeter_norm h4Coxeter_order \
  conjugator_isometry conjugator_roots conjugator_intertwines conjugator_iterate; do
  check_axioms "TessellaExact.Icosian.$theorem" TessellaComplex.E8H4Coxeter
done
for theorem in decagonalUnit_order decagonalUnit_sq h4Coxeter_cube decagonalProjection_eq \
  decagonalProjection_idem decagonalProjection_orthogonal decagonalProjection_rotate \
  root_decagonal_projection decagonalSlice_plane decagonalSlice_rotate decagonalSlice_inflation \
  decagonalSlice_uniform_discreteness; do
  check_axioms "TessellaExact.ElserSloane.$theorem" TessellaComplex.ElserSloane2D
done

check_axioms \
  TessellaProofs.p2_kept_half_has_exactly_one_retained_partner \
  TessellaProofs.WheelEdges
check_axioms \
  TessellaProofs.p3_wheel_interior_disk_has_unique_partner \
  TessellaProofs.P3WheelEdges
check_axioms \
  TessellaComplex.ExactP2.generateHalves_correspond \
  TessellaComplex.ExactP2
check_axioms \
  TessellaComplex.ExactP2.generateTiles_pairs_closed_disk_half \
  TessellaComplex.ExactP2
check_axioms \
  TessellaComplex.ExactP2.generateTilesRotated_pairs_closed_disk_half \
  TessellaComplex.ExactP2
check_axioms \
  TessellaComplex.ExactP3.generateHalves_correspond \
  TessellaComplex.ExactP3
check_axioms \
  TessellaComplex.ExactP3.generateTiles_pairs_closed_disk_half \
  TessellaComplex.ExactP3
check_axioms \
  TessellaComplex.ExactP3.generateTilesRotated_pairs_closed_disk_half \
  TessellaComplex.ExactP3
check_axioms \
  TessellaExact.P2.native_halves_int64_safe \
  TessellaNativeProofs.P2Bounds
check_axioms \
  TessellaExact.P2.native_subdivision_intermediates_safe \
  TessellaNativeProofs.P2Bounds
check_axioms \
  TessellaExact.P3.native_p3_halves_int64_safe \
  TessellaNativeProofs.P3Bounds
check_axioms \
  TessellaExact.P3.native_p3_subdivision_intermediates_safe \
  TessellaNativeProofs.P3Bounds
check_axioms \
  TessellaNative.penroseP2Floats_eq_renderPruned \
  TessellaNativeProofs.NativeP2
check_axioms \
  TessellaNative.penroseP2Checked_eq_renderPruned \
  TessellaNativeProofs.NativeP2
check_axioms \
  TessellaNative.penroseP2Floats_eq_renderPruned_int64_safe \
  TessellaNativeProofs.NativeP2
check_axioms \
  TessellaNative.penroseP2Floats_eq_empty_of_limit \
  TessellaNativeProofs.NativeP2
check_axioms \
  TessellaNative.penroseP2Checked_eq_none_of_limit \
  TessellaNativeProofs.NativeP2
check_axioms \
  TessellaNative.penroseP3Floats_eq_renderPruned \
  TessellaNativeProofs.NativeP3
check_axioms \
  TessellaNative.penroseP3Checked_eq_renderPruned \
  TessellaNativeProofs.NativeP3
check_axioms \
  TessellaNative.penroseP3Floats_eq_renderPruned_int64_safe \
  TessellaNativeProofs.NativeP3
check_axioms \
  TessellaNative.penroseP3Floats_eq_empty_of_limit \
  TessellaNativeProofs.NativeP3
check_axioms \
  TessellaNative.penroseP3Checked_eq_none_of_limit \
  TessellaNativeProofs.NativeP3
check_axioms \
  TessellaExact.PeriodicGenerator.rejects_nonfinite_inputs \
  TessellaNativeProofs.NativePeriodic
check_axioms \
  TessellaExact.PeriodicGenerator.fitsInt64_sound \
  TessellaNativeProofs.NativePeriodic
check_axioms \
  TessellaExact.PeriodicGenerator.pointFitsInt64_sound \
  TessellaNativeProofs.NativePeriodic
check_axioms \
  TessellaExact.PeriodicGenerator.native_window_count_le \
  TessellaNativeProofs.NativePeriodic
check_axioms \
  TessellaExact.AmmannBeenker.native_renders_generated_tiles \
  TessellaNativeProofs.NativeAmmannBeenker
for theorem in nonnegSqrt2_iff floorDivSqrt2_spec accepted_base_candidates_bounds accepted_base_has_indices mem_generateBox_iff \
  slider_margins_nonsingular; do
  check_axioms "TessellaExact.AmmannBeenkerWindow.$theorem" TessellaComplex.AmmannBeenkerWindow
done
check_axioms \
  TessellaExact.AmmannBeenkerWindow.accepted_iff_mem_interior \
  TessellaComplex.AmmannBeenkerGeometry
check_axioms \
  TessellaExact.AmmannBeenkerWindow.accepted_base_real_viewport \
  TessellaComplex.AmmannBeenkerGeometry
check_axioms \
  TessellaExact.AmmannBeenkerWindow.acceptedTieBreak_stable \
  TessellaComplex.AmmannBeenkerTie
check_axioms \
  TessellaExact.AmmannBeenkerWindow.faceAccepted_iff_complementary_coordinates \
  TessellaComplex.AmmannBeenkerFaceDomain
check_axioms \
  TessellaExact.AmmannBeenkerWindow.accepted_faces_interior_unique_all \
  TessellaComplex.AmmannBeenkerDisjoint
check_axioms \
  TessellaExact.AmmannBeenkerWindow.generated_faces_interior_unique \
  TessellaComplex.AmmannBeenkerDisjoint
for theorem in accepted_faces_cover_plane_nonsingular accepted_faces_cover_plane; do
  check_axioms "TessellaExact.AmmannBeenkerWindow.$theorem" TessellaComplex.AmmannBeenkerCover
done
for theorem in accepted_faces_polygons_tile_plane generated_polygons_interiors_disjoint; do
  check_axioms "TessellaExact.AmmannBeenkerWindow.$theorem" TessellaComplex.AmmannBeenkerPolygon
done
for theorem in project_kernel mem_generateBox_iff; do
  check_axioms "TessellaExact.PenroseWindow.$theorem" TessellaComplex.PenroseWindow
done
for theorem in projection_reconstruction pageStep_toRealProd; do
  check_axioms "TessellaExact.PenroseWindow.$theorem" TessellaComplex.PenroseGeometry
done
for theorem in acceptedTieBreak_stable four_pentagonal_layers; do
  check_axioms "TessellaExact.PenroseWindow.$theorem" TessellaComplex.PenroseTie
done
for theorem in constructive_push_margin_ne_zero exists_small_constructive_push \
  constructive_push_facets_nonsingular; do
  check_axioms "TessellaExact.PenroseWindow.$theorem" TessellaComplex.PenrosePush
done
for theorem in fourWindow_iff_complementary_coordinates; do
  check_axioms "TessellaExact.PenroseWindow.$theorem" TessellaComplex.PenroseFaceDomain
done
for theorem in strictWindow_iff_projected_cube accepted_iff_mem_interior \
  faceAccepted_iff_complementary_coordinates; do
  check_axioms "TessellaExact.PenroseWindow.$theorem" TessellaComplex.PenroseCube
done
for theorem in accepted_faces_interior_unique_all generated_faces_interior_unique; do
  check_axioms "TessellaExact.PenroseWindow.$theorem" TessellaComplex.PenroseDisjoint
done
for theorem in multigridPotential_lower multigridPotential_exists_minimizer; do
  check_axioms "TessellaExact.PenroseWindow.$theorem" TessellaComplex.PenrosePotential
done
for theorem in multigridPotential_min_two_lines real_faces_cover_plane_nonsingular \
  constructive_push_grid_nonsingular pushed_face_base_bound accepted_faces_cover_plane; do
  check_axioms "TessellaExact.PenroseWindow.$theorem" TessellaComplex.PenroseCover
done
for theorem in tile_unit_edges tile_signed_area_pos tile_acute_dot_eq_cos \
  tilePolygon_eq_pageFaceClosure interior_tilePolygon_eq_pageFaceInterior \
  accepted_faces_polygons_tile_plane generated_polygons_interiors_disjoint; do
  check_axioms "TessellaExact.PenroseWindow.$theorem" TessellaComplex.PenrosePolygon
done
check_axioms \
  TessellaExact.AmmannBeenkerWindow.native_renders_generated_tiles \
  TessellaNativeProofs.NativeAmmannBeenkerWindow
check_axioms \
  TessellaExact.AmmannBeenkerWindow.native_renders_accepted_faces \
  TessellaNativeProofs.NativeAmmannBeenkerWindow
check_axioms \
  TessellaExact.P1.deflation_toComplex \
  TessellaComplex.P1
check_axioms \
  TessellaExact.P1.safePoint_int64 \
  TessellaNativeProofs.P1Bounds
check_axioms \
  TessellaExact.P1.levelScales_safe_through_depth \
  TessellaNativeProofs.P1Bounds
check_axioms \
  TessellaExact.P1.substitution_path_int64 \
  TessellaNativeProofs.P1Bounds
check_axioms \
  TessellaExact.P1.substitution_path_vertices_int64 \
  TessellaNativeProofs.P1Bounds
check_axioms \
  TessellaExact.P1.generate_int64_safe \
  TessellaNativeProofs.P1Provenance
check_axioms \
  TessellaNative.p1_export_int64_safe \
  TessellaNativeProofs.NativeP1
check_axioms \
  TessellaExact.P1.safePoint_bucket_int64 \
  TessellaNativeProofs.P1Bounds
check_axioms \
  TessellaExact.P1.render_points_safe \
  TessellaNativeProofs.P1Bounds
check_axioms \
  TessellaNative.p1_export_renders_exact_outlines \
  TessellaNativeProofs.NativeP1
check_axioms \
  TessellaExact.PeriodicSpec.safeWindowIndex_sound \
  TessellaNative.PeriodicLattice
check_axioms \
  TessellaExact.PeriodicSpec.boundsWindowFloat_corners_safe \
  TessellaNative.PeriodicLattice
check_axioms \
  TessellaExact.PeriodicWgsl.hexVertex_eval \
  TessellaComplex.PeriodicWgsl
check_axioms \
  TessellaExact.PeriodicWgsl.periodicQuadratic_eval \
  TessellaComplex.PeriodicWgsl
check_axioms \
  TessellaExact.PeriodicWgsl.hexVertex_i32Safe \
  TessellaComplex.PeriodicWgsl
check_axioms \
  TessellaExact.rhombitrihexagonal_infinite_lattice_edge_partners \
  TessellaExact.Rhombitrihexagonal
check_axioms \
  TessellaExact.PeriodicSpec.mapped_infinite_edge_partners \
  TessellaComplex.Transformations
check_axioms \
  TessellaExact.truncatedTrihexagonal_base_vertex_configuration \
  TessellaExact.PeriodicTilings
check_axioms \
  TessellaExact.PeriodicSpec.fundamentalCell_partition_lifts \
  TessellaComplex.Transformations
check_axioms \
  TessellaExact.PeriodicSpec.latticeParallelogram_translates_tile_plane \
  TessellaComplex.Transformations
check_axioms \
  TessellaExact.PeriodicSpec.latticeParallelogram_partition_lifts \
  TessellaComplex.Transformations
check_axioms \
  TessellaExact.truncatedTrihexagonalRealBasis_nondegenerate \
  TessellaComplex.PeriodicTilingsGeometry
check_axioms \
  TessellaExact.truncatedTrihexagonal_latticeCell_tiles_plane \
  TessellaComplex.PeriodicTilingsGeometry
check_axioms \
  TessellaExact.truncatedTrihexagonal_cell_cover_check \
  TessellaExact.PeriodicTilings
check_axioms \
  TessellaExact.truncatedTrihexagonal_window_separated_check \
  TessellaExact.PeriodicTilings
check_axioms \
  TessellaExact.truncatedTrihexagonal_strip_bounded_check \
  TessellaExact.PeriodicTilings
check_axioms \
  TessellaExact.truncatedTrihexagonal_convex_ccw_check \
  TessellaExact.PeriodicTilings
check_axioms \
  TessellaExact.PeriodicSpec.fan_triangle_of_edges \
  TessellaComplex.RealPolygon
check_axioms \
  TessellaExact.triangleHalfPlane_mem_convexHull \
  TessellaComplex.RealPolygon
check_axioms \
  TessellaExact.interior_subset_strict_halfPlane \
  TessellaComplex.RealPolygon
check_axioms \
  TessellaExact.PeriodicSpec.exists_sign_change \
  TessellaComplex.RealPolygon
check_axioms \
  TessellaExact.disjoint_interior_of_linear_separation \
  TessellaComplex.RealPolygon
check_axioms \
  TessellaExact.polygonRegion_convex \
  TessellaComplex.RealPolygon
check_axioms \
  TessellaExact.polygonRegion_eq_convexHull \
  TessellaComplex.RealPolygon
check_axioms \
  TessellaExact.PeriodicSpec.translateRegion_convexHull \
  TessellaComplex.RealPolygon
check_axioms \
  TessellaExact.PeriodicSpec.tileRegion_eq_convexHull \
  TessellaComplex.PeriodicCover
check_axioms \
  TessellaExact.PeriodicSpec.tiles_plane_of_checks \
  TessellaComplex.PeriodicCover
check_axioms \
  TessellaExact.PeriodicSpec.polygons_tile_plane_of_checks \
  TessellaComplex.PeriodicCover
check_axioms \
  TessellaExact.truncatedTrihexagonal_tiles_plane \
  TessellaComplex.PeriodicTilingsGeometry
check_axioms \
  TessellaExact.truncatedTrihexagonal_polygons_tile_plane \
  TessellaComplex.PeriodicTilingsGeometry
check_axioms \
  TessellaExact.truncatedTrihexagonalRealTiles_eq_convexHull \
  TessellaComplex.PeriodicTilingsGeometry
for theorem in fundamentalCellCopies_swap disjoint_interior_translateRegion_reverse \
  fundamentalCellCopies_swap_tiles_plane; do
  check_axioms "TessellaExact.PeriodicSpec.$theorem" TessellaComplex.Transformations
done
for theorem in windowSeparated_pair_sound tiles_plane_of_swapped_checks \
  polygons_tile_plane_of_swapped_checks; do
  check_axioms "TessellaExact.PeriodicSpec.$theorem" TessellaComplex.PeriodicCover
done
for spec in square truncatedSquare triangular hexagonal trihexagonal \
  elongatedTriangular truncatedHexagonal snubSquare snubHexagonal rhombitrihexagonal; do
  for suffix in cell_cover_check window_separated_check strip_bounded_check convex_ccw_check; do
    check_axioms "TessellaExact.${spec}_${suffix}" TessellaExact.PeriodicCertificates
  done
  for suffix in tiles_plane tileRegion_eq_convexHull polygons_tile_plane; do
    check_axioms "TessellaExact.${spec}_${suffix}" TessellaComplex.PeriodicTilingsGeometry
  done
done
check_axioms \
  TessellaExact.PeriodicSpec.homeomorph_image_preserves_coverage \
  TessellaComplex.Transformations
check_axioms \
  TessellaExact.PeriodicSpec.homeomorph_image_preserves_interior_disjointness \
  TessellaComplex.Transformations
for theorem in homeomorph_preserves_tiles_plane \
  euclideanIsometry_preserves_tiles_plane scaleHomeomorph_preserves_tiles_plane \
  affineIsometry_preserves_polygon_tiling euclideanAffineIsometry_preserves_polygon_tiling \
  scaleHomeomorph_preserves_polygon_tiling \
  scale_normSq_sub scale_edge_dot; do
  check_axioms "TessellaExact.PeriodicSpec.$theorem" TessellaComplex.Transformations
done
for spec in square truncatedSquare triangular hexagonal trihexagonal \
  elongatedTriangular truncatedHexagonal snubSquare snubHexagonal \
  rhombitrihexagonal truncatedTrihexagonal; do
  check_axioms "TessellaExact.${spec}_vertex_fan_check" TessellaExact.PeriodicVertexConfig
  for suffix in vertex_configuration real_vertex_configuration; do
    check_axioms "TessellaExact.${spec}_${suffix}" TessellaComplex.PeriodicVertexConfig
  done
done
for theorem in candidateCell_eq mem_incidentCorners_iff vertexFanCheck_sound \
  vertexConfiguration_translate allVertexFans_sound vertexConfiguration_toPlane; do
  check_axioms "TessellaExact.PeriodicSpec.$theorem" TessellaComplex.PeriodicVertexConfig
done
for theorem in elongatedTriangular_rejects_snubSquare_fan \
  snubSquare_rejects_elongatedTriangular_fan; do
  check_axioms "TessellaExact.$theorem" TessellaExact.PeriodicVertexConfig
done
for spec in square truncatedSquare triangular hexagonal trihexagonal \
  elongatedTriangular truncatedHexagonal snubSquare snubHexagonal \
  rhombitrihexagonal truncatedTrihexagonal; do
  for suffix in symmetry_certificates vertex_orbit_check composition_relations_check; do
    check_axioms "TessellaExact.${spec}_${suffix}" TessellaExact.PeriodicSymmetryCertificates
  done
  check_axioms "TessellaExact.${spec}_vertex_transitive" TessellaComplex.PeriodicSymmetry
  check_axioms "TessellaExact.${spec}_point_group_action" TessellaComplex.PeriodicPointGroup
  check_axioms "TessellaExact.${spec}_affine_composition_relations" TessellaComplex.PeriodicPointGroup
done
for theorem in SpecSymmetry.vertexSet_image SpecSymmetry.polygon_image \
  SpecSymmetry.isTilingSymmetry SpecSymmetry.toIsometry_linear \
  IsTilingSymmetry.trans IsTilingSymmetry.symm latticeTranslation_isTilingSymmetry \
  generatedSymmetryGroup_preserves_polygons latticeTranslation_mem_generatedSymmetryGroup \
  SpecSymmetry.mem_generatedSymmetryGroup generatedSymmetryRepresentation_injective \
  vertexOrbitCheck_sound; do
  check_axioms "TessellaExact.PeriodicSpec.$theorem" TessellaComplex.PeriodicSymmetry
done
for theorem in LinearMotion.comp_normalizedLinear LinearMotion.sameMap_sound \
  LinearMotion.sameMap_complete linearRepresentation_injective certifiedPointGroupAction \
  ExactIsometry.comp_normalizedApply compositionRelationCheck_sound compositionRelationsCheck_sound; do
  check_axioms "TessellaExact.PeriodicSpec.$theorem" TessellaComplex.PeriodicPointGroup
done
for theorem in snubSquareGlide_isTilingSymmetry snubSquareGlide_squared \
  snubSquareGlide_no_fixed_point elongatedTriangular_centered_rectangular_basis; do
  check_axioms "TessellaExact.$theorem" TessellaComplex.PeriodicPointGroup
done
for theorem in snubHexagonal_reflection_numerator_ne snubHexagonal_vertex_normSq \
  snubHexagonal_polygon_extremePoints snubHexagonal_symmetry_preserves_hexagons \
  snubHexagonal_symmetry_hexagon_center snubHexagonal_symmetry_linear_lattice \
  snubHexagonal_symmetry_linear_rotation snubHexagonal_chiral; do
  check_axioms "TessellaExact.$theorem" TessellaComplex.PeriodicChirality
done
check_axioms \
  TessellaExact.PeriodicSpec.isometry_tile_regular \
  TessellaComplex.Transformations
check_axioms \
  TessellaExact.PeriodicSpec.affineMap_injective \
  TessellaComplex.Transformations
check_axioms \
  TessellaExact.PeriodicSpec.affineMap_signed_area \
  TessellaComplex.Transformations
check_axioms \
  TessellaExact.PeriodicSpec.triangleMap_vertices \
  TessellaComplex.Transformations
check_axioms \
  TessellaExact.PeriodicSpec.triangleMap_injective \
  TessellaComplex.Transformations
check_axioms \
  TessellaComplex.TruncatedSquare.infinite_edge_partners \
  TessellaComplex.TruncatedSquare
check_axioms \
  TessellaComplex.TruncatedSquare.strict_turns \
  TessellaComplex.TruncatedSquare
check_axioms \
  TessellaComplex.TruncatedSquare.signedArea2_pos \
  TessellaComplex.TruncatedSquare
check_axioms \
  TessellaComplex.TruncatedSquare.cut_bounds \
  TessellaComplex.TruncatedSquare
check_axioms \
  TessellaComplex.TruncatedSquare.regular_cut \
  TessellaComplex.TruncatedSquare
check_axioms \
  TessellaComplex.TruncatedSquare.regular_vertex \
  TessellaComplex.TruncatedSquare
check_axioms \
  TessellaComplex.TruncatedSquare.regular_offset \
  TessellaComplex.TruncatedSquare
check_axioms \
  TessellaComplex.TruncatedSquare.zero_cut_octagon \
  TessellaComplex.TruncatedSquare
check_axioms \
  TessellaComplex.TruncatedSquare.zero_cut_diamond \
  TessellaComplex.TruncatedSquare
check_axioms \
  TessellaComplex.TruncatedSquare.square_vertex \
  TessellaComplex.TruncatedSquare
check_axioms \
  TessellaComplex.TruncatedSquare.rendererCell_eq \
  TessellaComplex.TruncatedSquare
check_axioms \
  TessellaComplex.TruncatedSquare.rendererCell_proper_cut \
  TessellaComplex.TruncatedSquare
for theorem in tiles_plane tileRegion_eq_vertexRegion octagonRegion_eq_convexHull \
  diamondRegion_eq_convexHull tileRegion_eq_convexHull polygons_tile_plane \
  cellCopy_eq_tilePolygon tilePolygons_tile_plane \
  slider_tilePolygons_tile_plane squareHull_eq_cell \
  squarePolygons_tile_plane tilePolygon_zero_cut \
  zero_cut_tilePolygons_tile_plane slider_zero_tilePolygons_tile_plane \
  slider_zero_squarePolygons_tile_plane \
  closed_slider_tilePolygons_tile_plane; do
  check_axioms "TessellaComplex.TruncatedSquare.$theorem" \
    TessellaComplex.TruncatedSquareCover
done
check_axioms \
  TessellaExact.Zeta8.ammannTile_unit_edges_and_pos_area \
  TessellaComplex.Zeta8
check_axioms \
  TessellaExact.P1.star_edges_normSq \
  TessellaComplex.P1
