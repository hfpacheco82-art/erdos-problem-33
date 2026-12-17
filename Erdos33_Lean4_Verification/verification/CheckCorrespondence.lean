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

open Lean Elab Command
def verifiedModules : List Name := [`SquareResidual,
  `SquareEstimates,
  `SquareCount,
  `SquareLimits,
  `SquareTheorem,
  `SquarePositive,
  `ErdosE01,
  `ErdosAlgebraicOpt,
  `ErdosBenchmark,
  `ErdosWeightedBlocks,
  `ErdosAsymmetricGeometry,
  `ErdosFourierDense,
  `ErdosFourierHaar,
  `ErdosFourierArcs,
  `ErdosDiscrete,
  `ErdosTail,
  `ErdosGapProfile,
  `ErdosOscillation,
  `ErdosFourierEmpirical,
  `ErdosFourierCounting,
  `ErdosPhaseSeparation,
  `ErdosPhaseDerivatives,
  `ErdosResonance,
  `ErdosPhaseWindow,
  `ErdosFourierWeakBox,
  `ErdosPhysicalPhase,
  `ErdosFourierGrid,
  `ErdosPhysicalBox,
  `ErdosTargetOscillation,
  `ErdosPhysicalTarget,
  `ErdosPhysicalWeakBox,
  `ErdosMovingRamp,
  `ErdosMovingCounting,
  `ErdosFiniteTargetDensity,
  `ErdosFiniteCandidateDensity,
  `ErdosCandidateUniformity,
  `ErdosNormalizedTargetTail,
  `ErdosGapDensityLimit,
  `ErdosOriginalFamily,
  `ErdosSubstituteCapacity,
  `ErdosExteriorCapacity,
  `ErdosExteriorRigidity,
  `ErdosQuantitativeResonance,
  `ErdosFiniteFejer,
  `ErdosQuantitativeFourier,
  `ErdosQuantitativeArc,
  `ErdosQuantitativeRate,
  `ErdosOwnerDeepTail,
  `ErdosOwnerIsolation,
  `ErdosDivisors,
  `ErdosDivisorGrowth,
  `ErdosMoments,
  `ErdosLocalWindow,
  `ErdosReplacement,
  `ErdosOwnerGeometry,
  `ErdosPrivateWitnesses,
  `ErdosOwnerConsequences,
  `ErdosRemovalDensity,
  `ErdosRemovalLimits,
  `ErdosWidth,
  `ErdosSafeWidth,
  `ErdosAsymmetricCover,
  `ErdosOrderedCore,
  `ErdosAsymmetricOrder,
  `ErdosAsymmetricScales,
  `ErdosOrderedPeaks,
  `ErdosAsymmetricPeaks,
  `ErdosAsymmetricBest,
  `ErdosLogBounds,
  `ErdosGapOneLog,
  `ErdosGapTwoLog,
  `ErdosGapTwoCases,
  `ErdosGapLogComparison,
  `ErdosDecimalCertificate,
  `ErdosAsymptoticBridge,
  `ErdosIsolatedAsymptotic,
  `ErdosCycleLedger,
  `ErdosPhase,
  `ErdosCycleProduct,
  `ErdosFinitePhasePeaks,
  `ErdosOrderedCycleBridge,
  `ErdosAbstractOptimality,
  `ErdosModular,
  `ErdosCentered,
  `ErdosStability,
  `ErdosGapTwoCapacity,
  `ErdosPeriodicWidth,
  `ErdosPeriodicCard,
  `ErdosPeriodicMass,
  `ErdosSaturation,
  `ErdosPeriodicCapacity,
  `ErdosPeriodicGrowth,
  `ErdosPeriodicConstruction,
  `ErdosPeriodicCycleData,
  `ErdosPeriodicOrdered,
  `ErdosPhysicalOptimality,
  `ErdosModuloFourAttainment,
  `ErdosPhysicalBalance,
  `ErdosLargerPeriodicBlocks,
  `ErdosEventualPeriodicOptimality,
  `ErdosClassClosure,
  `ErdosReplacementContract,
  `WBPositive,
  `WBCut,
  `WBBoundary,
  `WBThreshold,
  `WBOne,
  `WBDecision,
  `AuditV03,
  `ErdosCollision,
  `ErdosCollisionLog,
  `ErdosJointPrivate,
  `ErdosJointPrivateTransfer,
  `ErdosJointPrivateLimit,
  `ErdosSparseLedger,
  `ErdosFixedOrigins,
  `ErdosFixedOriginsMain,
  `ErdosMomentProfile,
  `ErdosPhysicalMomentsKernel,
  `ErdosMomentBlockSeries,
  `ErdosMomentBlockError,
  `ErdosMomentUnion,
  `ErdosMomentPhysicalMain,
  `ErdosMomentFinal,
  `ErdosMomentUniform,
  `ErdosMomentCluster,
  `ErdosMomentOscillation,
  `ErdosMomentTransport,
  `ErdosMomentInvariant,
  `ErdosPhysicalPhaseAttainment,
  `WBExact,
  `WBPhases,
  `WBTies]
def checkedDeclarations : List Name := [`SquareResidual.covers,
  `SquareResidual.positive_member,
  `ErdosT3.WB.exact_positive_cutoff,
  `ErdosT3.WB.first_floor_iff,
  `SquareResidual.block_card,
  `SquareResidual.separated,
  `SquareResidual.upper_eventually,
  `SquareResidual.endpoint_limit,
  `SquareResidual.limsup_real,
  `ErdosT3.optPoly_exists,
  `ErdosT3.optPoly_strictMono,
  `ErdosT3.optPoly_unique,
  `ErdosT3.b1_optPoly,
  `ErdosT3.optPoly_cost_strict,
  `ErdosT3.algebraic_construction,
  `ErdosT3.optimum_root_interval,
  `ErdosT3.optimum_cost_decimal,
  `ErdosT3.window_as_int,
  `ErdosT3.PeriodicCycle.ordered_physical_positive_coverage,
  `ErdosT3.periodic_width_and_mass_asymptotic,
  `ErdosT3.family_mass_all_error,
  `ErdosT3.card_periodicBlock,
  `ErdosT3.PeriodicCycle.weight_error,
  `ErdosT3.ordered_cycle_peak_bridge,
  `ErdosT3.PeriodicCycle.physical_peak_price,
  `ErdosT3.heterogeneous_unique_phase,
  `ErdosT3.heterogeneous_peak_optimal,
  `ErdosT3.equal_price_root_forces_balance,
  `ErdosT3.balanced_prefix_ledger,
  `ErdosT3.PeriodicCycle.physical_optimal_phases,
  `ErdosT3.PeriodicCycle.physical_optimal_ratios,
  `ErdosT3.PeriodicCycle.proportional_of_ratios,
  `ErdosT3.PeriodicCycle.scale_invariant_cost,
  `ErdosT3.PeriodicCycle.physical_optimum_iff,
  `ErdosT3.gap_one_capacity,
  `ErdosT3.gap_two_stability,
  `ErdosT3.gap_two_overlap,
  `ErdosT3.gap_two_capacity,
  `ErdosT3.centered_window_capacity,
  `ErdosT3.periodic_gap_arithmetic,
  `ErdosT3.gap_two_single_residue_class,
  `ErdosT3.small_load_benchmark,
  `ErdosT3.gap_one_log_strict,
  `ErdosT3.gap_two_small_comparison,
  `ErdosT3.gap_two_large_log_strict,
  `ErdosT3.gap_three_or_more_log_strict,
  `ErdosT3.individual_residual_price,
  `ErdosT3.periodic_price_optimum,
  `ErdosT3.PeriodicCycle.physical_periodic_class_cost,
  `ErdosT3.PeriodicCycle.equality_balances_physical_phases,
  `ErdosT3.four_cycle_attainment,
  `ErdosT3.four_cycle_cover_residues,
  `ErdosT3.residual_geometric_class_closed,
  `ErdosT3.PeriodicCycle.eventual_periodic_class_cost,
  `ErdosT3.AuditV03.wide_lower,
  `ErdosT3.PeriodicCycle.tied_trunc_eq,
  `ErdosT3.PeriodicCycle.tied_price,
  `ErdosT3.PeriodicCycle.duplicated_optimum,
  `ErdosT3.PeriodicCycle.duplicate_product,
  `ErdosT3.physical_first_moment_exact,
  `ErdosT3.physical_moment_sqrt_error,
  `ErdosT3.moment_profile_analytic,
  `ErdosT3.moment_phase_seam,
  `ErdosT3.residual_first_moment_profile,
  `ErdosT3.residual_first_moment_uniform,
  `ErdosT3.first_moment_cluster_exact,
  `ErdosT3.moment_image_nondegenerate_interval,
  `ErdosT3.collision_finite_support,
  `ErdosT3.pair_fiber_count,
  `ErdosT3.internal_energy_count,
  `ErdosT3.collision_row_bounds,
  `ErdosT3.collision_harmonic_error,
  `ErdosT3.internal_energy_log_error,
  `ErdosT3.internal_energy_two_parity_log_error,
  `ErdosT3.gapTerm_bounds,
  `ErdosT3.gapTerm_original,
  `ErdosT3.gap_profile_analytic,
  `ErdosT3.physical_target_fourier_cancellation,
  `ErdosT3.physical_candidate_finite_resonances,
  `ErdosT3.physical_candidate_fourier_cancellation,
  `ErdosT3.physical_candidate_box_uniform,
  `ErdosT3.target_ramp_uniform,
  `ErdosT3.candidate_ramp_uniform,
  `ErdosT3.prefix_candidate_gap_density_uniform,
  `ErdosT3.all_past_target_gap_density,
  `ErdosT3.original_exterior_gap_density,
  `ErdosT3.physical_substitute_normalize,
  `ErdosT3.physical_substitute_coordinates_unique,
  `ErdosT3.exterior_substitute_capacity,
  `ErdosT3.owner_target_only_own_offset,
  `ErdosT3.owner_seed_hits_uniform,
  `ErdosT3.physical_owner_tail_arc_bound,
  `ErdosT3.owner_deep_tail_uniform,
  `ErdosT3.owner_private_witnesses_uniform,
  `ErdosT3.replacement_power_lower,
  `ErdosT3.owner_replacement_power_uniform,
  `ErdosT3.AuditV03.private_contract,
  `ErdosT3.interior_owners_retained,
  `ErdosT3.deletion_density_zero,
  `ErdosT3.normalized_limits_preserved,
  `ErdosT3.normalized_extrema_preserved,
  `ErdosT3.normalized_moment_removal_zero,
  `ErdosT3.subset_first_moment_cluster_exact,
  `ErdosT3.gap_window_integral_comparison,
  `ErdosT3.original_width_scale,
  `ErdosT3.WB.window_rate,
  `ErdosT3.WB.moving_cut_rigidity,
  `ErdosT3.WB.critical_deletion,
  `ErdosT3.WB.critical_scale,
  `ErdosT3.WB.sharp_threshold,
  `ErdosT3.WB.critical_single_hole,
  `ErdosT3.WB.critical_one,
  `ErdosT3.WB.exact_threshold,
  `ErdosT3.WB.one_test,
  `ErdosT3.AuditV03.floor_repair,
  `ErdosT3.WB.twelve_fails,
  `ErdosT3.deleting_one_block_keeps_eventual_coverage]

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let project := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some i =>
      if verifiedModules.contains env.header.moduleNames[i.toNat]! then acc.push n else acc
    | none => acc) (#[] : Array Name)
  for n in checkedDeclarations do
    let some i := env.getModuleIdxFor? n | throwError "Unresolved declaration {n}"
    let m := env.header.moduleNames[i.toNat]!
    unless verifiedModules.contains m do
      throwError "Declaration {n} is outside the proof module inventory: {m}"
    logInfo m!"DECLARATION {n} MODULE {m}"
  let roots := project.filter fun n =>
    match env.checked.get.find? n with
    | some c => !c.isUnsafe
    | none => false
  let excluded := project.filter fun n =>
    match env.checked.get.find? n with
    | some c => c.isUnsafe
    | none => true
  for n in excluded do
    logInfo m!"UNSAFE_OR_NONKERNEL {n}"
  let (_, state) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"PROJECT_CONSTANTS={roots.size} AXIOMS={state.axioms.toList} EXCLUDED_UNSAFE_OR_NONKERNEL={excluded.size}"
