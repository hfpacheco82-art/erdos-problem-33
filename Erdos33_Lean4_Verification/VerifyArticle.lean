import SquareResidual
import SquareEstimates
import SquareCount
import SquareLimits
import SquareTheorem
import SquarePositive
import ErdosE01
import ErdosAlgebraicOpt
import ErdosBenchmark
import ErdosWeightedBlocks
import ErdosAsymmetricGeometry
import ErdosFourierDense
import ErdosFourierHaar
import ErdosFourierArcs
import ErdosDiscrete
import ErdosTail
import ErdosGapProfile
import ErdosOscillation
import ErdosFourierEmpirical
import ErdosFourierCounting
import ErdosPhaseSeparation
import ErdosPhaseDerivatives
import ErdosResonance
import ErdosPhaseWindow
import ErdosFourierWeakBox
import ErdosPhysicalPhase
import ErdosFourierGrid
import ErdosPhysicalBox
import ErdosTargetOscillation
import ErdosPhysicalTarget
import ErdosPhysicalWeakBox
import ErdosMovingRamp
import ErdosMovingCounting
import ErdosFiniteTargetDensity
import ErdosFiniteCandidateDensity
import ErdosCandidateUniformity
import ErdosNormalizedTargetTail
import ErdosGapDensityLimit
import ErdosOriginalFamily
import ErdosSubstituteCapacity
import ErdosExteriorCapacity
import ErdosExteriorRigidity
import ErdosQuantitativeResonance
import ErdosFiniteFejer
import ErdosQuantitativeFourier
import ErdosQuantitativeArc
import ErdosQuantitativeRate
import ErdosOwnerDeepTail
import ErdosOwnerIsolation
import ErdosDivisors
import ErdosDivisorGrowth
import ErdosMoments
import ErdosLocalWindow
import ErdosReplacement
import ErdosOwnerGeometry
import ErdosPrivateWitnesses
import ErdosOwnerConsequences
import ErdosRemovalDensity
import ErdosRemovalLimits
import ErdosWidth
import ErdosSafeWidth
import ErdosAsymmetricCover
import ErdosOrderedCore
import ErdosAsymmetricOrder
import ErdosAsymmetricScales
import ErdosOrderedPeaks
import ErdosAsymmetricPeaks
import ErdosAsymmetricBest
import ErdosLogBounds
import ErdosGapOneLog
import ErdosGapTwoLog
import ErdosGapTwoCases
import ErdosGapLogComparison
import ErdosDecimalCertificate
import ErdosAsymptoticBridge
import ErdosIsolatedAsymptotic
import ErdosCycleLedger
import ErdosPhase
import ErdosCycleProduct
import ErdosFinitePhasePeaks
import ErdosOrderedCycleBridge
import ErdosAbstractOptimality
import ErdosModular
import ErdosCentered
import ErdosStability
import ErdosGapTwoCapacity
import ErdosPeriodicWidth
import ErdosPeriodicCard
import ErdosPeriodicMass
import ErdosSaturation
import ErdosPeriodicCapacity
import ErdosPeriodicGrowth
import ErdosPeriodicConstruction
import ErdosPeriodicCycleData
import ErdosPeriodicOrdered
import ErdosPhysicalOptimality
import ErdosModuloFourAttainment
import ErdosPhysicalBalance
import ErdosLargerPeriodicBlocks
import ErdosEventualPeriodicOptimality
import ErdosClassClosure
import ErdosReplacementContract
import WBPositive
import WBCut
import WBBoundary
import WBThreshold
import WBOne
import WBDecision
import AuditV03
import ErdosCollision
import ErdosCollisionLog
import ErdosJointPrivate
import ErdosJointPrivateTransfer
import ErdosJointPrivateLimit
import ErdosSparseLedger
import ErdosFixedOrigins
import ErdosFixedOriginsMain
import ErdosMomentProfile
import ErdosPhysicalMomentsKernel
import ErdosMomentBlockSeries
import ErdosMomentBlockError
import ErdosMomentUnion
import ErdosMomentPhysicalMain
import ErdosMomentFinal
import ErdosMomentUniform
import ErdosMomentCluster
import ErdosMomentOscillation
import ErdosMomentTransport
import ErdosMomentInvariant
import ErdosPhysicalPhaseAttainment
import WBExact
import WBPhases
import WBTies
import Lean.Util.CollectAxioms

#check @SquareResidual.covers
#print axioms SquareResidual.covers
#check @SquareResidual.positive_member
#print axioms SquareResidual.positive_member
#check @ErdosT3.WB.exact_positive_cutoff
#print axioms ErdosT3.WB.exact_positive_cutoff
#check @ErdosT3.WB.first_floor_iff
#print axioms ErdosT3.WB.first_floor_iff
#check @SquareResidual.block_card
#print axioms SquareResidual.block_card
#check @SquareResidual.separated
#print axioms SquareResidual.separated
#check @SquareResidual.upper_eventually
#print axioms SquareResidual.upper_eventually
#check @SquareResidual.endpoint_limit
#print axioms SquareResidual.endpoint_limit
#check @SquareResidual.limsup_real
#print axioms SquareResidual.limsup_real
#check @ErdosT3.optPoly_exists
#print axioms ErdosT3.optPoly_exists
#check @ErdosT3.optPoly_strictMono
#print axioms ErdosT3.optPoly_strictMono
#check @ErdosT3.optPoly_unique
#print axioms ErdosT3.optPoly_unique
#check @ErdosT3.b1_optPoly
#print axioms ErdosT3.b1_optPoly
#check @ErdosT3.optPoly_cost_strict
#print axioms ErdosT3.optPoly_cost_strict
#check @ErdosT3.algebraic_construction
#print axioms ErdosT3.algebraic_construction
#check @ErdosT3.optimum_root_interval
#print axioms ErdosT3.optimum_root_interval
#check @ErdosT3.optimum_cost_decimal
#print axioms ErdosT3.optimum_cost_decimal
#check @ErdosT3.window_as_int
#print axioms ErdosT3.window_as_int
#check @ErdosT3.PeriodicCycle.ordered_physical_positive_coverage
#print axioms ErdosT3.PeriodicCycle.ordered_physical_positive_coverage
#check @ErdosT3.periodic_width_and_mass_asymptotic
#print axioms ErdosT3.periodic_width_and_mass_asymptotic
#check @ErdosT3.family_mass_all_error
#print axioms ErdosT3.family_mass_all_error
#check @ErdosT3.card_periodicBlock
#print axioms ErdosT3.card_periodicBlock
#check @ErdosT3.PeriodicCycle.weight_error
#print axioms ErdosT3.PeriodicCycle.weight_error
#check @ErdosT3.ordered_cycle_peak_bridge
#print axioms ErdosT3.ordered_cycle_peak_bridge
#check @ErdosT3.PeriodicCycle.physical_peak_price
#print axioms ErdosT3.PeriodicCycle.physical_peak_price
#check @ErdosT3.heterogeneous_unique_phase
#print axioms ErdosT3.heterogeneous_unique_phase
#check @ErdosT3.heterogeneous_peak_optimal
#print axioms ErdosT3.heterogeneous_peak_optimal
#check @ErdosT3.equal_price_root_forces_balance
#print axioms ErdosT3.equal_price_root_forces_balance
#check @ErdosT3.balanced_prefix_ledger
#print axioms ErdosT3.balanced_prefix_ledger
#check @ErdosT3.PeriodicCycle.physical_optimal_phases
#print axioms ErdosT3.PeriodicCycle.physical_optimal_phases
#check @ErdosT3.PeriodicCycle.physical_optimal_ratios
#print axioms ErdosT3.PeriodicCycle.physical_optimal_ratios
#check @ErdosT3.PeriodicCycle.proportional_of_ratios
#print axioms ErdosT3.PeriodicCycle.proportional_of_ratios
#check @ErdosT3.PeriodicCycle.scale_invariant_cost
#print axioms ErdosT3.PeriodicCycle.scale_invariant_cost
#check @ErdosT3.PeriodicCycle.physical_optimum_iff
#print axioms ErdosT3.PeriodicCycle.physical_optimum_iff
#check @ErdosT3.gap_one_capacity
#print axioms ErdosT3.gap_one_capacity
#check @ErdosT3.gap_two_stability
#print axioms ErdosT3.gap_two_stability
#check @ErdosT3.gap_two_overlap
#print axioms ErdosT3.gap_two_overlap
#check @ErdosT3.gap_two_capacity
#print axioms ErdosT3.gap_two_capacity
#check @ErdosT3.centered_window_capacity
#print axioms ErdosT3.centered_window_capacity
#check @ErdosT3.periodic_gap_arithmetic
#print axioms ErdosT3.periodic_gap_arithmetic
#check @ErdosT3.gap_two_single_residue_class
#print axioms ErdosT3.gap_two_single_residue_class
#check @ErdosT3.small_load_benchmark
#print axioms ErdosT3.small_load_benchmark
#check @ErdosT3.gap_one_log_strict
#print axioms ErdosT3.gap_one_log_strict
#check @ErdosT3.gap_two_small_comparison
#print axioms ErdosT3.gap_two_small_comparison
#check @ErdosT3.gap_two_large_log_strict
#print axioms ErdosT3.gap_two_large_log_strict
#check @ErdosT3.gap_three_or_more_log_strict
#print axioms ErdosT3.gap_three_or_more_log_strict
#check @ErdosT3.individual_residual_price
#print axioms ErdosT3.individual_residual_price
#check @ErdosT3.periodic_price_optimum
#print axioms ErdosT3.periodic_price_optimum
#check @ErdosT3.PeriodicCycle.physical_periodic_class_cost
#print axioms ErdosT3.PeriodicCycle.physical_periodic_class_cost
#check @ErdosT3.PeriodicCycle.equality_balances_physical_phases
#print axioms ErdosT3.PeriodicCycle.equality_balances_physical_phases
#check @ErdosT3.four_cycle_attainment
#print axioms ErdosT3.four_cycle_attainment
#check @ErdosT3.four_cycle_cover_residues
#print axioms ErdosT3.four_cycle_cover_residues
#check @ErdosT3.residual_geometric_class_closed
#print axioms ErdosT3.residual_geometric_class_closed
#check @ErdosT3.PeriodicCycle.eventual_periodic_class_cost
#print axioms ErdosT3.PeriodicCycle.eventual_periodic_class_cost
#check @ErdosT3.AuditV03.wide_lower
#print axioms ErdosT3.AuditV03.wide_lower
#check @ErdosT3.PeriodicCycle.tied_trunc_eq
#print axioms ErdosT3.PeriodicCycle.tied_trunc_eq
#check @ErdosT3.PeriodicCycle.tied_price
#print axioms ErdosT3.PeriodicCycle.tied_price
#check @ErdosT3.PeriodicCycle.duplicated_optimum
#print axioms ErdosT3.PeriodicCycle.duplicated_optimum
#check @ErdosT3.PeriodicCycle.duplicate_product
#print axioms ErdosT3.PeriodicCycle.duplicate_product
#check @ErdosT3.physical_first_moment_exact
#print axioms ErdosT3.physical_first_moment_exact
#check @ErdosT3.physical_moment_sqrt_error
#print axioms ErdosT3.physical_moment_sqrt_error
#check @ErdosT3.moment_profile_analytic
#print axioms ErdosT3.moment_profile_analytic
#check @ErdosT3.moment_phase_seam
#print axioms ErdosT3.moment_phase_seam
#check @ErdosT3.residual_first_moment_profile
#print axioms ErdosT3.residual_first_moment_profile
#check @ErdosT3.residual_first_moment_uniform
#print axioms ErdosT3.residual_first_moment_uniform
#check @ErdosT3.first_moment_cluster_exact
#print axioms ErdosT3.first_moment_cluster_exact
#check @ErdosT3.moment_image_nondegenerate_interval
#print axioms ErdosT3.moment_image_nondegenerate_interval
#check @ErdosT3.collision_finite_support
#print axioms ErdosT3.collision_finite_support
#check @ErdosT3.pair_fiber_count
#print axioms ErdosT3.pair_fiber_count
#check @ErdosT3.internal_energy_count
#print axioms ErdosT3.internal_energy_count
#check @ErdosT3.collision_row_bounds
#print axioms ErdosT3.collision_row_bounds
#check @ErdosT3.collision_harmonic_error
#print axioms ErdosT3.collision_harmonic_error
#check @ErdosT3.internal_energy_log_error
#print axioms ErdosT3.internal_energy_log_error
#check @ErdosT3.internal_energy_two_parity_log_error
#print axioms ErdosT3.internal_energy_two_parity_log_error
#check @ErdosT3.gapTerm_bounds
#print axioms ErdosT3.gapTerm_bounds
#check @ErdosT3.gapTerm_original
#print axioms ErdosT3.gapTerm_original
#check @ErdosT3.gap_profile_analytic
#print axioms ErdosT3.gap_profile_analytic
#check @ErdosT3.physical_target_fourier_cancellation
#print axioms ErdosT3.physical_target_fourier_cancellation
#check @ErdosT3.physical_candidate_finite_resonances
#print axioms ErdosT3.physical_candidate_finite_resonances
#check @ErdosT3.physical_candidate_fourier_cancellation
#print axioms ErdosT3.physical_candidate_fourier_cancellation
#check @ErdosT3.physical_candidate_box_uniform
#print axioms ErdosT3.physical_candidate_box_uniform
#check @ErdosT3.target_ramp_uniform
#print axioms ErdosT3.target_ramp_uniform
#check @ErdosT3.candidate_ramp_uniform
#print axioms ErdosT3.candidate_ramp_uniform
#check @ErdosT3.prefix_candidate_gap_density_uniform
#print axioms ErdosT3.prefix_candidate_gap_density_uniform
#check @ErdosT3.all_past_target_gap_density
#print axioms ErdosT3.all_past_target_gap_density
#check @ErdosT3.original_exterior_gap_density
#print axioms ErdosT3.original_exterior_gap_density
#check @ErdosT3.physical_substitute_normalize
#print axioms ErdosT3.physical_substitute_normalize
#check @ErdosT3.physical_substitute_coordinates_unique
#print axioms ErdosT3.physical_substitute_coordinates_unique
#check @ErdosT3.exterior_substitute_capacity
#print axioms ErdosT3.exterior_substitute_capacity
#check @ErdosT3.owner_target_only_own_offset
#print axioms ErdosT3.owner_target_only_own_offset
#check @ErdosT3.owner_seed_hits_uniform
#print axioms ErdosT3.owner_seed_hits_uniform
#check @ErdosT3.physical_owner_tail_arc_bound
#print axioms ErdosT3.physical_owner_tail_arc_bound
#check @ErdosT3.owner_deep_tail_uniform
#print axioms ErdosT3.owner_deep_tail_uniform
#check @ErdosT3.owner_private_witnesses_uniform
#print axioms ErdosT3.owner_private_witnesses_uniform
#check @ErdosT3.replacement_power_lower
#print axioms ErdosT3.replacement_power_lower
#check @ErdosT3.owner_replacement_power_uniform
#print axioms ErdosT3.owner_replacement_power_uniform
#check @ErdosT3.AuditV03.private_contract
#print axioms ErdosT3.AuditV03.private_contract
#check @ErdosT3.interior_owners_retained
#print axioms ErdosT3.interior_owners_retained
#check @ErdosT3.deletion_density_zero
#print axioms ErdosT3.deletion_density_zero
#check @ErdosT3.normalized_limits_preserved
#print axioms ErdosT3.normalized_limits_preserved
#check @ErdosT3.normalized_extrema_preserved
#print axioms ErdosT3.normalized_extrema_preserved
#check @ErdosT3.normalized_moment_removal_zero
#print axioms ErdosT3.normalized_moment_removal_zero
#check @ErdosT3.subset_first_moment_cluster_exact
#print axioms ErdosT3.subset_first_moment_cluster_exact
#check @ErdosT3.gap_window_integral_comparison
#print axioms ErdosT3.gap_window_integral_comparison
#check @ErdosT3.original_width_scale
#print axioms ErdosT3.original_width_scale
#check @ErdosT3.WB.window_rate
#print axioms ErdosT3.WB.window_rate
#check @ErdosT3.WB.moving_cut_rigidity
#print axioms ErdosT3.WB.moving_cut_rigidity
#check @ErdosT3.WB.critical_deletion
#print axioms ErdosT3.WB.critical_deletion
#check @ErdosT3.WB.critical_scale
#print axioms ErdosT3.WB.critical_scale
#check @ErdosT3.WB.sharp_threshold
#print axioms ErdosT3.WB.sharp_threshold
#check @ErdosT3.WB.critical_single_hole
#print axioms ErdosT3.WB.critical_single_hole
#check @ErdosT3.WB.critical_one
#print axioms ErdosT3.WB.critical_one
#check @ErdosT3.WB.exact_threshold
#print axioms ErdosT3.WB.exact_threshold
#check @ErdosT3.WB.one_test
#print axioms ErdosT3.WB.one_test
#check @ErdosT3.AuditV03.floor_repair
#print axioms ErdosT3.AuditV03.floor_repair
#check @ErdosT3.WB.twelve_fails
#print axioms ErdosT3.WB.twelve_fails
#check @ErdosT3.deleting_one_block_keeps_eventual_coverage
#print axioms ErdosT3.deleting_one_block_keeps_eventual_coverage

open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let roots := env.constants.fold (fun acc n c =>
    match env.getModuleIdxFor? n, c with
    | some i, .thmInfo _ =>
      let owner := env.header.moduleNames[i.toNat]!.toString
      if owner.startsWith "Erdos" || owner.startsWith "Square" || owner.startsWith "WB" || owner == "AuditV03" then acc.push n else acc
    | _,_ => acc) (#[] : Array Name)
  let (_,state) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"KERNEL_ROOTS={roots.size} UNION={state.axioms.toList}"
