import IdentityGenerator

/-!
Axiom audit for headline theorems across all six layers (see `FullAudit.lean`
for the automated gate checking all 313 core theorems).
Run with: `lake env lean Audit.lean`
Zero `Classical.choice`, zero `propext`, zero custom axioms.
-/

open IdentityGenerator.RelationalLaws
open IdentityGenerator.QuarterTurn
open IdentityGenerator.CayleyDickson
open IdentityGenerator.HopfAndSedenions
open IdentityGenerator.G2AndProjections
open IdentityGenerator.NoisyChannel

-- Layer 1: Relational Laws (pure constructive logic — ZERO axioms!)
#print axioms disconnected_is_unobservable
#print axioms connected_world_single_web
#print axioms observer_inside_world
#print axioms static_liar_impossible_prop
#print axioms directed_liar_alternates
#print axioms directed_liar_returns
#print axioms lawvere_fixed_point
#print axioms no_complete_static_encoding
#print axioms step_up_breaks_wall
#print axioms memoryless_forgets_history
#print axioms commutative_erases_order

-- Layer 2: Minimal Closed Measurement Generator J (executable compilers + Lean core axioms only)
#print axioms trivial_no_distinction
#print axioms S0_cannot_separate_diag
#print axioms S0_cannot_compute_nand
#print axioms S0_cannot_compute_and
#print axioms C3_has_no_opposition
#print axioms quarter_turn_unique_min_order
#print axioms quarter_turn_order_four_is_least
#print axioms J_orthogonal
#print axioms J_preserves_norm
#print axioms J_sq_neg
#print axioms J_fourth_id
#print axioms measurement_frame_exact
#print axioms sphere_linearization_expansion
#print axioms sphere_linearization_iff_perpendicular
#print axioms tangent_uniquely_quarterTurn
#print axioms symplectic_form_from_J
#print axioms quarter_turn_forces_complex_mul
#print axioms brahmagupta_fibonacci
#print axioms iterLoop_add
#print axioms iterLoop_mul
#print axioms quarterTurn_completed_laps
#print axioms quarterTurn_eq_iterateRef
#print axioms quarterTurn_implements_and
#print axioms quarterTurn_implements_nand
#print axioms compileBool_correct
#print axioms compileMulti_correct
#print axioms compileTuringStep_correct

-- Layer 3: Cayley–Dickson Unfolding, Hurwitz Dichotomies, Triality & 16D Closure
#print axioms cd1_eq_quarterTurn
#print axioms cdConj_mul
#print axioms cd_mul_conj_self
#print axioms cd_parallelogram
#print axioms cd_triad_doubling
#print axioms cdImagDim_triad_recurrence
#print axioms hurwitz_albert_doubling_unique
#print axioms two_reference_doubling_unique
#print axioms cd_two_reference_consistent_all
#print axioms cd_order_iff_next_grouping
#print axioms cd2_not_comm
#print axioms hopf_relative_invariant
#print axioms cd2_normSq_mul
#print axioms cd3_not_assoc
#print axioms cd3_normSq_mul
#print axioms hurwitz_cd_norm_dichotomy
#print axioms hurwitz_cd_no_zero_divisors_dichotomy
#print axioms cd3_moufang_middle
#print axioms cd3_moufang_left
#print axioms cd3_moufang_right
#print axioms tower_qualitative_closure

-- Layer 4: Hopf Spin, 1/2 Equator Lock, Universal 2^k-Observer Complementarity & 2 <-> 1/2
#print axioms hopf_sphere_preservation
#print axioms hopf_einstein_budget
#print axioms hopf_equator_antipode
#print axioms tower_norm_conservation_all
#print axioms tower_state_recovery_all
#print axioms sedenion_2observer_conservation
#print axioms sedenion_2observer_recovery
#print axioms sedenion_blind_implies_max_partner
#print axioms pathion_2observer_fails
#print axioms two_observer_recovery_iff_hurwitz
#print axioms sedenion_zd_iff_anti_assoc
#print axioms sedenion_zd_kernel_4d_orth_int
#print axioms sedenion_zd_isImag_and_two_sided_int
#print axioms sedenion_orth_partner_iff_equal_norm
#print axioms sedenion_zd_equal_norm_int
#print axioms sedenion_zd_forces_half_equator
#print axioms sedenion_complementarity_duality
#print axioms observers_orthogonal_iff_balanced
#print axioms decode_readings_exact
#print axioms readings_determine_int_state
#print axioms worst_case_every_sign_necessary
#print axioms pathion_nonorthogonal_recovery_witness
#print axioms pythagorean_orthogonal_sum
#print axioms quadratic_scale_invariance_half_law
#print axioms critical_line_iff_cayley_unit_circle
#print axioms noise_exact_propagation_s1
#print axioms noise_exact_propagation_s3
#print axioms noise_single_step_recovery_s3
#print axioms noise_swap_preserves_re_s3
#print axioms noise_unit_edit_trace_s3
#print axioms noise_exact_propagation_s7
#print axioms noise_single_step_recovery_s7
#print axioms hyperdim_noise_propagation_all
#print axioms noise_chain_propagation_all
#print axioms every_sign_pair_necessary_16d
#print axioms hadamard_fold_observer_to_block
#print axioms any_block_hadamard_collapse
#print axioms embedBlock_alternativity_cancel
#print axioms any_block_folding_decoder
#print axioms decode_any_block_exact
#print axioms pathion_mod5_decoder_separation

-- Layer 5: G₂ = Aut(O) Closure, Stabilizer Chain & Universal Projections
#print axioms basic_triple_anti_assoc
#print axioms triple_zd_bijection_int
#print axioms tripleFrameMap_hom
#print axioms octonionAut_preserves_re_and_normSq_int
#print axioms g2_sedenion_zd_correspondence_int
#print axioms G2Stab_uv_action
#print axioms G2Stab_uvp_is_identity
#print axioms boolToSign_xor
#print axioms scalarToCD_mul
#print axioms clifford_cl02_relations
#print axioms clifford_cl07_from_octonions
#print axioms spin3_double_cover
#print axioms so3_lie_algebra_from_quaternions
#print axioms minkowski_from_hermitian_cd1
#print axioms cayley_orthogonal_embedding
#print axioms vecToCD_dot
#print axioms embedRm_linear_injective_isometric
#print axioms s15_halves_quarter_turn
#print axioms cd3_imag_reflection_formula
#print axioms cd3_imag_reflection_symm
#print axioms cd3_imag_reflection_involutive
#print axioms s15_cycle_op_order_four
#print axioms s15_HK_spectral_algebra
#print axioms s15_four_s3_quadrants
#print axioms s1_s15_master_operator_identity
#print axioms s1_quarter_turn_conserves_s15
#print axioms s15_assocOp_eq_octAssoc
#print axioms s15_pair_recovers_reference_line
#print axioms s15_pair_recovers_hopf_double_angle
#print axioms s15_mismatch_least_squares_exact
#print axioms s15_four_cyclic_s3_planes

-- Layer 6: Noisy Channels, Error Budgets & Level B/C Preservation (ZERO axioms!)
#print axioms decodeReadings_noisy
#print axioms channel_signal_plus_noise_energy
#print axioms cdList_cauchy_schwarz_int
#print axioms noisy_channel_stability_int
#print axioms noisy_channel_per_view_bound_int
#print axioms noisy_channel_orth_averaging
#print axioms blockSyndrome_noiseless_eq_zero
#print axioms blockSyndrome_noisy_eq_noise_only
#print axioms blockSyndrome_detects_corruption_16d
#print axioms error_budget_quad_bound_int
#print axioms levelB_meaning_preservation
#print axioms levelC_calibration_contraction
#print axioms channel_residual_orth_codeword
#print axioms channel_noise_pythagorean_unscaled
#print axioms noisy_channel_stability_eq_iff_codeword_int
#print axioms decodeReadings_pythagorean_and_least_squares
#print axioms observer_eq_hadamard_blocks
#print axioms hadamard_involution
#print axioms all_blockSyndromes_zero_iff_codeword
#print axioms irreducibility_uncheckability_duality
#print axioms redundant_view_catches_all_single_view_corruption
