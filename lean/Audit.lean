module

import Griffith

-- Angular.lean
#print axioms Griffith.ae_cos_pos
#print axioms Griffith.continuous_integrable_angles
#print axioms Griffith.integral_shift_cos_square
#print axioms Griffith.integral_cos_square
#print axioms Griffith.weight_defect
#print axioms Griffith.weight_le_one
#print axioms Griffith.weight_one_implies_horizontal
#print axioms Griffith.integrable_weighted_projected
#print axioms Griffith.integrable_weight
#print axioms Griffith.weighted_projection_formula
#print axioms Griffith.ae_horizontal_of_zero_defect

-- AverageProof.lean
#print axioms Griffith.Planar.weak_average
#print axioms Griffith.Planar.chord_bound

-- BallComparison.lean
#print axioms Griffith.Planar.cancel_exterior
#print axioms Griffith.Planar.ball_delta_outside
#print axioms Griffith.Planar.GlobalMinimality.toBall
#print axioms Griffith.Planar.ball_comparison
#print axioms Griffith.Planar.BallMinimality.toGlobal
#print axioms Griffith.Planar.conjecture_iff_ball

-- Classical.lean
#print axioms Griffith.Planar.weakRules
#print axioms Griffith.Planar.stress_representation
#print axioms Griffith.Planar.mixed_of_competitor
#print axioms Griffith.Planar.analytic_of_classical
#print axioms Griffith.Planar.conjecture_from_classical

-- Comparison.lean
#print axioms Griffith.directional_comparison
#print axioms Griffith.bulk_comparison
#print axioms Griffith.quantitative_comparison
#print axioms Griffith.angular_nonneg
#print axioms Griffith.energy_nonneg
#print axioms Griffith.equality_conditions

-- DistributionProof.lean
#print axioms Griffith.Planar.weak_of_classical
#print axioms Griffith.Planar.part_test
#print axioms Griffith.Planar.identify_weak

-- Elastic.lean
#print axioms Griffith.modulus_pos
#print axioms Griffith.critical_constants
#print axioms Griffith.mode_identity
#print axioms Griffith.mode_bound
#print axioms Griffith.mode_equality
#print axioms Griffith.line_opening

-- Equality.lean
#print axioms Griffith.Planar.ball_from_classical
#print axioms Griffith.Planar.reduction_for_geometry
#print axioms Griffith.Planar.equality_from_classical

-- FirstVariation.lean
#print axioms Griffith.Planar.mixed_variation_integrable
#print axioms Griffith.Planar.first_variation

-- FourierBridge.lean
#print axioms Griffith.Planar.fieldFT_eq
#print axioms Griffith.Planar.frame_apply
#print axioms Griffith.Planar.frame_preserving
#print axioms Griffith.Planar.project_coords
#print axioms Griffith.Planar.coords_norm_sq
#print axioms Griffith.Planar.strip_L1
#print axioms Griffith.Planar.slice_transform
#print axioms Griffith.Planar.compact_L1
#print axioms Griffith.Planar.strip_support
#print axioms Griffith.Planar.strip_L2
#print axioms Griffith.Planar.signed_polar_integral
#print axioms Griffith.Planar.fourier_coe_ae
#print axioms Griffith.Planar.integral_form_plancherel
#print axioms Griffith.Planar.plane_plancherel
#print axioms Griffith.Planar.ray_power_plancherel
#print axioms Griffith.Planar.W_rotate
#print axioms Griffith.Planar.tensor_plancherel
#print axioms Griffith.Planar.compact_pairing_integrable
#print axioms Griffith.Planar.fourier_bridge
#print axioms Griffith.Planar.lineFT_scale
#print axioms Griffith.Planar.line_plancherel
#print axioms Griffith.Planar.gagliardo_fourier
#print axioms Griffith.Planar.fourierFacts
#print axioms Griffith.Planar.fourier_reduction

-- GeometryBridge.lean
#print axioms Griffith.Planar.slit_length
#print axioms Griffith.Planar.CurvePiece.compact
#print axioms Griffith.Planar.split_finite_crack
#print axioms Griffith.Planar.image_measure_le
#print axioms Griffith.Planar.projection_estimate
#print axioms Griffith.Planar.surface_change
#print axioms Griffith.Planar.geometry_bridge

-- LineLocality.lean
#print axioms Griffith.Planar.ae_deriv_equal_on_coincidence
#print axioms Griffith.Planar.qq_outside

-- LocalMinimum.lean
#print axioms Griffith.Planar.strain_vary
#print axioms Griffith.Planar.stored_vary_outside
#print axioms Griffith.Planar.Admissible.vary
#print axioms Griffith.Planar.Matches.vary
#print axioms Griffith.Planar.local_minimum

-- MixedBridge.lean
#print axioms Griffith.Planar.flux_slice
#print axioms Griffith.Planar.mixed_bridge

-- Modes.lean
#print axioms Griffith.SpectralData.pointwise
#print axioms Griffith.SpectralData.retained_integrable
#print axioms Griffith.SpectralData.angular_integrable
#print axioms Griffith.SpectralData.retained_integral
#print axioms Griffith.SpectralData.quadratic
#print axioms Griffith.SpectralData.equilibrium
#print axioms Griffith.ModeData.comparison
#print axioms Griffith.comparison_from_modes

-- OpenComparison.lean
#print axioms Griffith.Planar.zero_of_three_directions
#print axioms Griffith.Planar.open_delta_outside
#print axioms Griffith.Planar.GlobalMinimality.toOpen
#print axioms Griffith.Planar.open_comparison
#print axioms Griffith.Planar.OpenMinimality.toBall
#print axioms Griffith.Planar.conjecture_iff_open

-- Pairing.lean
#print axioms Griffith.Planar.off_slit
#print axioms Griffith.Planar.halfPowerLp
#print axioms Griffith.Planar.qqBound
#print axioms Griffith.Planar.flux_integrable

-- Planar.lean
#print axioms Griffith.Planar.expand
#print axioms Griffith.Planar.project_bound
#print axioms Griffith.Planar.projections_compact
#print axioms Griffith.Planar.projections_inside
#print axioms Griffith.Planar.project_crack
#print axioms Griffith.Planar.expand_integral
#print axioms Griffith.Planar.Reduction.toModeData
#print axioms Griffith.Planar.energy_change
#print axioms Griffith.Planar.quantitative_pair
#print axioms Griffith.Planar.necessary_of_equality
#print axioms Griffith.Planar.compare_pair
#print axioms Griffith.Planar.minimality_of_inputs
#print axioms Griffith.Planar.conjecture_of_inputs

-- PolarProof.lean
#print axioms Griffith.Planar.mem_slitPlane_of_off_slit
#print axioms Griffith.Planar.arg_smooth_off_slit
#print axioms Griffith.Planar.radial_smooth_off_slit
#print axioms Griffith.Planar.arg_partial
#print axioms Griffith.Planar.radial_partial
#print axioms Griffith.Planar.half_smooth_off_slit
#print axioms Griffith.Planar.smoothThree
#print axioms Griffith.Planar.half_partial
#print axioms Griffith.Planar.threeHalf_partial
#print axioms Griffith.Planar.half_vector_smooth
#print axioms Griffith.Planar.vector_partial
#print axioms Griffith.Planar.polarRules

-- PowerProof.lean
#print axioms Griffith.Planar.positive_weak_second
#print axioms Griffith.Planar.inv_sqrt_local
#print axioms Griffith.Planar.power_three
#print axioms Griffith.Planar.power_profiles

-- PullbackProof.lean
#print axioms Griffith.Planar.pullback_rule

-- ReductionProof.lean
#print axioms Griffith.Planar.makeWeakRules
#print axioms Griffith.Planar.reference_admissible
#print axioms Griffith.Planar.data_of_analysis
#print axioms Griffith.Planar.comparison_via_analysis

-- ResidualLength.lean
#print axioms Griffith.Planar.open_from_classical
#print axioms Griffith.Planar.off_crack_of_projection
#print axioms Griffith.Planar.same_bulk
#print axioms Griffith.Planar.residual_length_zero
#print axioms Griffith.Planar.energy_eq_of_same_pair
#print axioms Griffith.Planar.reduced_eq_slit

-- Ridge.lean
#print axioms Griffith.semicircle_integral
#print axioms Griffith.airy_angular
#print axioms Griffith.airy_potential

-- Rigidity.lean
#print axioms Griffith.Planar.analytic_agreement
#print axioms Griffith.Planar.analytic_local_minimum
#print axioms Griffith.Planar.displacement_rigidity
#print axioms Griffith.Planar.rigidity_from_classical
#print axioms Griffith.Planar.comparison_and_rigidity

-- Scalar.lean
#print axioms Griffith.density_mul
#print axioms Griffith.pairing_mul
#print axioms Griffith.halfEnergy_mul
#print axioms Griffith.TraceData.mul
#print axioms Griffith.silhouette_outside
#print axioms Griffith.excess_le
#print axioms Griffith.slice_comparison

-- ScalarBridge.lean
#print axioms Griffith.ScalarBridge.mem_box
#print axioms Griffith.ScalarBridge.norm_axis
#print axioms Griffith.ScalarBridge.surface_axis
#print axioms Griffith.ScalarBridge.surface_axis_finite
#print axioms Griffith.ScalarBridge.signed_surface
#print axioms Griffith.ScalarBridge.cutoff_one
#print axioms Griffith.ScalarBridge.cutoff_zero
#print axioms Griffith.ScalarBridge.grad_cutoff_zero
#print axioms Griffith.ScalarBridge.glue
#print axioms Griffith.ScalarBridge.upper_agrees
#print axioms Griffith.ScalarBridge.lower_agrees
#print axioms Griffith.ScalarBridge.upper_trace
#print axioms Griffith.ScalarBridge.inward_value
#print axioms Griffith.ScalarBridge.normal_pairing
#print axioms Griffith.ScalarBridge.dot_integrable
#print axioms Griffith.ScalarBridge.Broken.congr_jump
#print axioms Griffith.ScalarBridge.tip_jump
#print axioms Griffith.ScalarBridge.full_jump
#print axioms Griffith.ScalarBridge.test_zero
#print axioms Griffith.ScalarBridge.trial_competitor
#print axioms Griffith.ScalarBridge.trial_matches
#print axioms Griffith.ScalarBridge.mixed_integral
#print axioms Griffith.ScalarBridge.integral_sq_of_gradient
#print axioms Griffith.ScalarBridge.bulk_expansion
#print axioms Griffith.ScalarBridge.finite_comparison
#print axioms Griffith.ScalarBridge.cutoff_smooth
#print axioms Griffith.ScalarBridge.cutoff_compact
#print axioms Griffith.ScalarBridge.cutoff_eventual
#print axioms Griffith.ScalarBridge.one_partial
#print axioms Griffith.ScalarBridge.partial_bound
#print axioms Griffith.ScalarBridge.gradient_bound
#print axioms Griffith.ScalarBridge.partial_x
#print axioms Griffith.ScalarBridge.partial_y
#print axioms Griffith.ScalarBridge.grad_product
#print axioms Griffith.ScalarBridge.deriv_in_direction
#print axioms Griffith.ScalarBridge.grad_cutoff_continuous
#print axioms Griffith.ScalarBridge.grad_cutoff_compact
#print axioms Griffith.ScalarBridge.broken_product
#print axioms Griffith.ScalarBridge.box_growth
#print axioms Griffith.ScalarBridge.mainError_bound
#print axioms Griffith.ScalarBridge.mainError_integrable
#print axioms Griffith.ScalarBridge.mainError_limit
#print axioms Griffith.ScalarBridge.test_memLp
#print axioms Griffith.ScalarBridge.cutoff_cost
#print axioms Griffith.ScalarBridge.cutoff_convergence
#print axioms Griffith.ScalarBridge.poisson_cutoffs
#print axioms Griffith.ScalarBridge.cutoffs_of_classical
#print axioms Griffith.ScalarBridge.scalar_of_classical

-- ScalarField.lean
#print axioms Griffith.ScalarBridge.sqrt_analytic
#print axioms Griffith.ScalarBridge.sqrt_rotated
#print axioms Griffith.ScalarBridge.sqrt_extension
#print axioms Griffith.ScalarBridge.sqrt_size
#print axioms Griffith.ScalarBridge.sqrt_gradient
#print axioms Griffith.ScalarBridge.sqrt_potential
#print axioms Griffith.ScalarBridge.sqrt_branch
#print axioms Griffith.ScalarBridge.vertical_differentiable
#print axioms Griffith.ScalarBridge.sqrt_vertical
#print axioms Griffith.ScalarBridge.sqrt_odd_field
#print axioms Griffith.ScalarBridge.sqrt_odd_jump
#print axioms Griffith.ScalarBridge.planarIm_norm
#print axioms Griffith.ScalarBridge.scalarTip_formula
#print axioms Griffith.ScalarBridge.scalarTip_gradient_size
#print axioms Griffith.ScalarBridge.ae_off_axis
#print axioms Griffith.ScalarBridge.scalarTip_local_energy
#print axioms Griffith.ScalarBridge.tip_of_trace
#print axioms Griffith.ScalarBridge.green_of_identity
#print axioms Griffith.ScalarBridge.scalar_of_half_plane
#print axioms Griffith.ScalarBridge.cutoffs_of_half_plane

-- ScalarLimit.lean
#print axioms Griffith.scalar_of_cutoffs
#print axioms Griffith.comparison_from_cutoffs

-- SlicingBridge.lean
#print axioms Griffith.Planar.crossing_coords
#print axioms Griffith.Planar.coords_im_crossing
#print axioms Griffith.Planar.crossing_below
#print axioms Griffith.Planar.crossing_above
#print axioms Griffith.Planar.regular_tip_line
#print axioms Griffith.Planar.tipU_long
#print axioms Griffith.Planar.tipU_left_limit
#print axioms Griffith.Planar.tipU_right_limit
#print axioms Griffith.Planar.tipU_longitudinal_jump
#print axioms Griffith.Planar.derivative_is_qq
#print axioms Griffith.Planar.SliceRepresentative.hasDeriv
#print axioms Griffith.Planar.SliceRepresentative.ftc
#print axioms Griffith.Planar.Admissible.sliced_integrable
#print axioms Griffith.Planar.LocalACL.extend
#print axioms Griffith.Planar.SobolevSlices.representatives
#print axioms Griffith.Planar.Matches.slices_on_tails
#print axioms Griffith.Planar.SliceRepresentative.tip_values
#print axioms Griffith.Planar.lines_as_difference
#print axioms Griffith.Planar.single_crossing_formula
#print axioms Griffith.Planar.slice_at_angle
#print axioms Griffith.Planar.slicing_of_sobolev

-- SlitRecovery.lean
#print axioms Griffith.Planar.slit_recovery

-- StrainBridge.lean
#print axioms Griffith.Planar.localSquare.locallyIntegrable
#print axioms Griffith.Planar.weak_locality
#print axioms Griffith.Planar.Matches.delta_outside
#print axioms Griffith.Planar.W_coercive
#print axioms Griffith.Planar.Admissible.strain_L2
#print axioms Griffith.Planar.W_integrable_of_L2
#print axioms Griffith.Planar.strain_difference

-- StripCover.lean
#print axioms Griffith.Planar.strip_cover

-- TipAdmissible.lean
#print axioms Griffith.Planar.local_continuous_square
#print axioms Griffith.Planar.tip_C1
#print axioms Griffith.Planar.tip_stored
#print axioms Griffith.Planar.tip_finite
#print axioms Griffith.Planar.tip_admissible

-- TipCalculus.lean
#print axioms Griffith.Planar.profile_smooth
#print axioms Griffith.Planar.tip_eq
#print axioms Griffith.Planar.gradient_pot
#print axioms Griffith.Planar.modDeriv
#print axioms Griffith.Planar.dProfile
#print axioms Griffith.Planar.dGradPot
#print axioms Griffith.Planar.tip_partial
#print axioms Griffith.Planar.h_trace
#print axioms Griffith.Planar.airy_mix

-- VerticalProjection.lean
#print axioms Griffith.Planar.vertical_closed
#print axioms Griffith.Planar.geometry_with_vertical

-- WeakAiry.lean
#print axioms Griffith.Planar.slit_closed
#print axioms Griffith.Planar.source_integral
#print axioms Griffith.Planar.unit_bound
#print axioms Griffith.Planar.kernel_weight
#print axioms Griffith.Planar.project_meas
#print axioms Griffith.Planar.component_family
#print axioms Griffith.Planar.source_family
#print axioms Griffith.Planar.weak_airy
#print axioms Griffith.Planar.component_ae
#print axioms Griffith.Planar.contractions
#print axioms Griffith.Planar.kernel_mass
#print axioms Griffith.Planar.stress_kernel
