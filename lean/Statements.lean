import CNSAV

/-!
Reproducible statement review for the main theorem, the external
results, the estimates constructed from them, the counterexample
and the mathematics of the examples. Run with `lake env lean Statements.lean`.
The project-wide axiom and proof-dependency tests are in Audit.lean.
-/

open CNSAV

-- Physical domain, data, finite elements and time mesh.
#print FEM.Polygon
#print Domain.gradients
#print Domain.free
#print Domain.dir
#print Domain.strong
#print FEM.Triangulation
#print FEM.Triangle.Shape
#print FEM.Triangle.Inball
#print FEM.Triangle.Regular
#print FEM.affineBound
#check FEM.Triangulation.of_regular
#check FEM.Triangulation.regular
#print FEM.Element
#print FEM.VelocityShape
#print FEM.RTShape
#print FEM.Spaces
#print FEM.RTProjection
#print Domain.Conforming.VelocityForm
#print Domain.Conforming.PressureForm
#print Domain.Conforming.KernelForm
#print Domain.Conforming.NormalTraces
#print Domain.Conforming.FluxForm
#print Domain.Conforming.StreamForm
#print Domain.Conforming.Description
#check Domain.Conforming.velocity_iff
#check Domain.Conforming.pressure_iff
#check Domain.Conforming.flux_iff
#check Domain.Conforming.stream_iff
#print Domain.ratios
#print Domain.InfSup
#print Domain.MeshFamily
#print FEM.Fan.InteriorVertex
#check FEM.Fan.initial
#check FEM.Red.face
#check FEM.Red.refine
#check FEM.Red.refining
#print Domain.Conjugacy.Pair
#print Domain.Conjugacy.Estimate
#check Domain.Conjugacy.weighted_poincare
#check Domain.Conjugacy.friedrichs
#print Domain.Mixed.ContinuousTest
#check Domain.Mixed.continuous_divergence
#print Domain.Mixed.InteriorRows
#check Domain.Mixed.approximate
#check Domain.Mixed.uniform
#print Domain.Mixed.Joined
#check Domain.Mixed.two_neighbors
#print Domain.Mixed.Interface
#check Domain.Mixed.select_interface
#check Domain.Mixed.patch_velocity
#check Domain.Mixed.patch_energy
#check Domain.Mixed.patch_mass
#check Domain.Mixed.all_meshes
#check Domain.Mixed.fine_meshes
#check Domain.mixed_refinement
#print Paper.Schedule
#print Paper.Grading
#check Paper.Grading.of_comparable
#print Paper.Grading.Ratios
#check Paper.Grading.ratios
#print Paper.Schedule.Work
#check Paper.Schedule.work
#print Paper.Partition
#print Paper.Partition.cutoff

-- Hypotheses, including the fields of the literature input.
#print Domain.ClassicalResults
#print Domain.ArticleInputs
#check Domain.Literature.prepare
#check Domain.Literature.classical
#check Domain.Literature.article
#print Domain.positiveOrder
#print Domain.derivativeTower
#check Domain.positiveOrder_embedding
#print Domain.Literature
#print Domain.Stationary.ScalarShift
#print Domain.Stationary.VelocityShift
#check Domain.Stationary.poisson
#check Domain.Stationary.inf_sup
#check Domain.Stationary.pressure_exists
#check Domain.Stationary.mixed
#check Domain.Stationary.ScalarShift.regularity
#check Domain.Stationary.VelocityShift.regularity
#print axioms Domain.Stationary.ScalarShift.regularity
#print axioms Domain.Stationary.VelocityShift.regularity
#print Domain.ClassicalEstimates
#print Domain.ContinuousTheory
#print Domain.RegularTrajectory
#check Domain.GalerkinLimit.weak_limit
#check Domain.GalerkinLimit.inverse_compact
#check Domain.GalerkinLimit.select_jet
#check Domain.GalerkinLimit.selected_derivative
#check Domain.GalerkinLimit.selected_equation
#check Domain.GalerkinLimit.mass_near_zero
#check Domain.GalerkinLimit.solution
#check Domain.GalerkinLimit.regular
#check Domain.Literature.equation
#print axioms Domain.Literature.equation
#print Domain.Solution
#print Domain.StokesRegularity
#print Domain.Stokes
#print Domain.DirichletPoisson
-- The intrinsic norms are constructed for all orders in (0,1).
#print Domain.OrdinaryInterpolation
#check Domain.ordinary_interpolation
#check Domain.Increment.lower_budget
#check Domain.Increment.higher_budget
#check Domain.Upper.polygon_budget
#check Domain.Critical.embedding
#print Domain.OrdinaryPlane
#check Domain.ordinary_plane
#check Domain.Potential.plancherel
#check Domain.Potential.spectral_jump
#check Domain.Potential.Represents.first
#check Domain.Potential.scalar
#check Domain.Potential.lift_pair
#print Domain.SmoothPotential
#check Domain.smooth_potential
#print Domain.Potential.CorePair
#print Domain.Potential.Lifts
#check Domain.Potential.exists_lift
#check Domain.Potential.Lifts.unique
#check Domain.Potential.Lifts.equivalence
#check Domain.Potential.Lifts.middle
#check Domain.Potential.Lifts.variation
#print FEM.FiniteFactors
#check FEM.PlaneNorms.sharp_product
#check FEM.PlaneNorms.multiply
#print Domain.Mollified
#check Domain.mollified_spread
#print Domain.planeAdvection
#print Domain.WholeProducts
#check Domain.whole_products
#print Domain.GrafakosOh
#check Domain.Upper.plane_budget
#check Domain.Upper.low_core
#check Domain.Upper.high_core
#check Domain.Upper.high_embedding
#print Domain.ElementTheory
#print Domain.CanonicalFamily
#check Domain.Literature.element
#check Domain.Vertex.interpolation
#check Domain.Vertex.gradient_error
#check Domain.Taylor.weak
#check Domain.glued_diff
#check Domain.AffinePressure.order_one
#check Domain.AffinePressure.order_two
#print Domain.VelocityInterpolation
#print Domain.Nodal
#print Domain.ScalarInterpolation
#print Domain.CanonicalRT
#check Domain.Raviart.canonical_family
#check Domain.Raviart.local_errors
#check Domain.Raviart.stability
#check Domain.Raviart.physical_residual
#check Domain.Raviart.face_moment
#check Domain.Raviart.cell_moment
#check Domain.Raviart.interior_normal
#check Domain.Raviart.weak_normal
#print axioms Domain.ordinary_interpolation
#print axioms Domain.ordinary_plane
#print axioms Domain.smooth_potential
#print axioms Domain.whole_products
#print axioms Domain.mollified_spread
#print axioms CNSAV.Domain.Raviart.canonical_family

-- Trace the derived estimates back to their premises.
#check Scale.Couple.endpoint
#print Domain.Gagliardo
#check Domain.OrdinaryInterpolation.gagliardo
#check Domain.OrdinaryInterpolation.gradient
#check Domain.bounded_of_four
#check Domain.OrdinaryInterpolation.agmon
#print Domain.StrongBounds
#check Domain.Literature.strong
#check Domain.BoundaryStrip.Parameters.hardy
#check Domain.BoundaryStrip.extension
#check Domain.Increment.intrinsic
#print Domain.ZeroExtension
#print FEM.ReferenceExtension
#check Domain.zero_extension
#check Domain.reference_extension
#check Domain.Literature.estimates
#check Domain.ClassicalEstimates.level
#check Domain.ClassicalEstimates.homogeneous
#check Domain.MixedPath.flow
#check FEM.fractional_projection
#check FEM.RTData.gn
#check FEM.RTData.endpoints
#check FEM.MeshAnalysis.product
#check FEM.MeshAnalysis.fractional
#print Domain.Products
#check Domain.ClassicalEstimates.products
#print Domain.CellDerivative
#print Domain.cellWeights
#check Domain.CellDerivative.fractional
#check Domain.broken_uniform
#check Domain.fixed_uniform
#check Domain.scalar_uniform
#print Domain.BrokenScale
#check Domain.broken_scale
#print axioms Domain.broken_scale
#print Scale.InterpolationIdentities
#check Scale.interpolation_identities
#print axioms Scale.interpolation_identities
#check Scale.minimum_shift_iff
#check Scale.fractional_polarization
#check Scale.interpolation_test
#check Scale.gradient_young
#check Scale.high_young
#print Domain.Level.RitzPair
#print Domain.Level.RitzBounds
#print Domain.Level.RitzTheory
#check Domain.Level.ritz_iff
#check Domain.Level.ritz_image
#check Domain.Level.Analysis.ritz
#print axioms Domain.Level.Analysis.ritz
#print Domain.Level.LiftAt
#check Domain.Level.Analysis.ritz_lift
#check Domain.Level.Analysis.lift_at
#print axioms Domain.Level.Analysis.lift_at
#print Domain.Level.FractionalBounds
#check Domain.Literature.all_orders
#print axioms Domain.Literature.all_orders
-- Backward audit of the time and space hypotheses.
#print Paper.Grid
#print Paper.FlowOn
#check Paper.Flow.interval_iff
#print FEM.MixedEvolutionOn
#check FEM.MixedEvolution.restrict_eq
#check Paper.Flow.squared_equation
#check Paper.Flow.derivative_estimate
#print Paper.LinearEnergy
#check Paper.forced_high_step
#check Paper.Partition.linear_energy
#check Paper.Window.small_budget
#check Paper.Partition.prefix_estimates
#check Paper.sharp_load
#check Paper.sharp_force
#print Paper.Flow
#print Paper.Patch
#print Paper.PowerScale
#print Paper.Fractional
#print Paper.SmoothTest
#print Paper.Approximable
#print Paper.Window
#print Paper.Ready
#print Paper.AnalyticInputs
#print Paper.PriorBounds
#print Paper.GradientInputs
#print Paper.TimeConstants
#print Paper.TimeChoice
#check Paper.common_choice
#check Paper.rateChoice_eq
#check Paper.Flow.regularity
#check Paper.Flow.integrated
#check DiscreteInitial.uniform_local_bounds
#check Paper.analyticInputsOfFlow
#check Paper.gradientInputsOfFlow
#check Paper.prior_after_continuation
#check Paper.continuation
#check Paper.gradient_step
#check Paper.nonlinear_convergence
#check Paper.local_convergence
#check Paper.closed_rates
#print axioms Paper.analyticInputsOfFlow
#print axioms Paper.gradientInputsOfFlow
#print axioms Paper.closed_rates
#check Paper.midpoint_gradient_convergence
#check Paper.pointwise_midpoint_gradient
#check Paper.uniform_rates
#check Domain.MixedPath.duhamel
#check Domain.MixedPath.volterra
#check Spatial.close_volterra
#check Spatial.spatial_rate
#print Spatial.Exact
#print Spatial.FieldEstimates
#print FEM.MeshAnalysis
#print FEM.PolygonAnalysis
#print FEM.Galerkin
#print FEM.PotentialApprox
#print FEM.TestInterpolation
#print FEM.Green
#print Domain.FamilyBounds
#print Domain.Level.Analysis
#print Domain.SpatialChoice
#print Domain.MixedPath
#check Paper.combined_rates
#check Paper.total_error
#check Paper.physical_solution

-- Compare the precise conclusions with the paper.
#print Domain.Level.StepLaws
#print Domain.Level.ArbitrarySteps
#check Domain.Level.EndpointStep.unique
#check Domain.Level.EndpointScheme.laws
#check Domain.Level.Algorithm.arbitrary
#check Domain.ClassicalResults.discretization
#print Domain.Level.SpatialAccuracy
#check Domain.Level.Comparison.accuracy
#check Domain.ArticleInputs.spatial
#print Domain.UniformConvergence
#print Domain.ManuscriptConclusion
#print Domain.Level.EndpointConclusions
#check Domain.ArticleInputs.convergence
#check Domain.ArticleInputs.manuscript
#check Domain.ArticleInputs.geometric_manuscript
#check Domain.UniformConvergence.endpoints
#check Domain.semidiscrete_regularity
#check Domain.convergence
#check Domain.manuscript
#print Domain.Level.ErrorBounds
#check Domain.geometric_convergence
#print Domain.Energy.space
#print Domain.Temporal.Test
#check Domain.Temporal.derivative_iff
#print Domain.Energy.Derivative
#print Domain.Energy.TestedPath
#print Domain.Energy.Individual
#check Domain.Energy.primitive_iff
#check Domain.Energy.momentum_iff
#check Domain.weak_iff_path
#print axioms Domain.weak_iff_path
#print Domain.Energy.Path
#print Domain.Energy.Momentum
#print Domain.WeakSolution
#check Domain.Energy.chain
#check Domain.Solution.weak
#check Domain.WeakSolution.energy
#check Domain.WeakSolution.unique
#print Domain.PhysicalSolution
#check Domain.helmholtz_potential
#check Domain.Energy.weak_test
#check Domain.Energy.domain_iff
#print Domain.NoSlip
#print Domain.ScalarNoSlip
#check Domain.no_slip_iff
#check Domain.scalar_no_slip_iff
#print Domain.boundaryPair
#check Domain.DivIn.boundary_congr
#check Domain.free_boundary_iff
#check Domain.spread_free_iff
#print Domain.inwardAt
#check Domain.solenoidal_approximation
#check Domain.inward_gradient
#check Domain.Energy.mass_iff
#check Domain.Energy.compact_dense
#print Domain.BoundarySpaces
#check Domain.boundary_spaces
#print axioms Domain.boundary_spaces
#print Domain.Homogeneous
#print Domain.Level
#print Domain.Level.onMesh
#print Domain.Level.Convergence
#print Domain.Level.IntervalAgreement
#check Domain.Level.Analysis.interval_agreement
#print Domain.MixedPath.DerivativeEnergy
#check Domain.MixedPath.derivative_energy
#check Domain.continuous_initial_limit
#check Domain.Level.Smoothing.uniform_initial
#check Domain.Level.Smoothing.uniform_weight
#print Domain.PrefixBounds
#print Domain.Level.LocalPrefix
#check Domain.common_prefix
#print Domain.Level.PredictedLoad
#check Domain.Level.FractionalBounds.predicted
#print Domain.Level.Nonlinear
#check Domain.Level.FractionalBounds.nonlinear
#print Domain.Level.Smoothing
#print Domain.MixedPath.Laws
#print Domain.PredictedRun
#print WeightedTrajectory
#print Step
#print history
#print beta
#print Domain.PredictedRun.Laws
#check Paper.prefix_comparison
#check Paper.singular_comparison
#check Paper.history_bound
#check graded_prefix
#check Paper.gradient_comparison
#print axioms Paper.singular_comparison
#print LinearResolution
#print Domain.Level.Algorithm
#print Domain.Level.EndpointScheme
#print Domain.Level.EndpointStep
#print FEM.Pair.EndpointSolve
#print FEM.Pair.Balance
#check Domain.Level.endpoint_iff
#print Spatial.HeatEstimates
#check Spatial.Conforming.heat_estimates
#check Spatial.Heat.operator_derivatives
#check Spatial.split_evolution
#check Spatial.split_rate
#check Domain.Level.flux_residual
#check Domain.Level.flux_consistency
#check Domain.MixedPath.nonlinear_le
#print Domain.Level.Linear
#print Domain.Level.Comparison
#print Domain.Level.RatesAt
#print Paper.TimeRates
#print Paper.Rates
#check Domain.Level.negative
#check Domain.Level.RatesAt.maximum
#check Domain.Level.RatesAt.weighted_error
#check Domain.Level.RatesAt.gradients
#check Domain.Level.RatesAt.positive
#check Domain.Level.RatesAt.positive_stages
#check Domain.Level.RatesAt.positive_total
#print axioms Domain.Level.RatesAt.positive
#print axioms Domain.Level.RatesAt.positive_stages
#print axioms Domain.Level.RatesAt.positive_total
#check Domain.MeshFamily.converges

-- The alternative first step and the comparison on the same meshes.
#check Domain.universal_obstruction
#check Domain.Refinement.compact_projections
#check Domain.Refinement.stress_limit
#check Domain.Refinement.weak_star
#check Domain.Refinement.first_load
#check Domain.Refinement.compact_consistency
#check Paper.Schedule.CellLimit.integral
#check Domain.Run.summed_balance
#check Domain.LocalComparison.momentum_limits
#check Domain.LocalComparison.half_integral
#check Domain.Refinement.velocity_failure
#check Domain.Refinement.schur_growth
#check Domain.Refinement.first_zero
#check Domain.MeshFamily.failure
#print Domain.Run
#print Domain.Failure
#print Domain.DeficitSequence
#check Domain.prediction_comparison
#print Domain.Level.UnpredictedStep
#print Domain.Level.UnpredictedScheme
#check Domain.Level.unpredicted_iff
#check Domain.Level.UnpredictedScheme.unique
#check Domain.Level.UnpredictedScheme.multipliers
#print Domain.MixedFailure
#check Domain.DeficitSequence.physical
#print Domain.ComparisonOn
#print Domain.MeshComparison
#print Domain.CommonRefinement
#check Domain.ArticleInputs.prediction_comparison
#check Domain.ArticleInputs.counterexample
#check Domain.counterexample
#print Domain.PredictionComparison

-- Mathematical data and quadrature, independent of floating-point tests.
#check Domain.projection_poisson
#check Experiment.hat_support
#print Experiment.HatData
#check Experiment.hat_jump
#check Experiment.experimental_data
#check Experiment.exact_initial_projection
#check Experiment.patch_union
#check Experiment.tail_closed
#check Experiment.critical_quadrature
#check Experiment.discrete_forms
#check Experiment.reported_five
#check Experiment.reported_fraction
#check Experiment.short_256
#check Experiment.prediction_counts
#check Experiment.Exponent.generation
#check Experiment.Exponent.fraction
#check Experiment.Assembly.weighted_iff
#print Experiment.Assembly.System
#print Experiment.Assembly.Responses
#check Experiment.Tile.pair_vertex
#check Experiment.Tile.Representation.energy
#check Experiment.Tile.stable
#check Experiment.dyadic_stable
#check Experiment.profileCost_pos
#check Experiment.packet_seminorm
#check Experiment.packet_partial_sums
#check Experiment.rough_packet_series
#check Experiment.no_positive_order
#print Experiment.FittedConclusion
#print Experiment.Calculation
#print Experiment.RefinementConclusion
#check Experiment.article_calculation
#check Experiment.article_refinement
#check Experiment.calculation
#print Experiment.FittedStudy
#print Experiment.Measurements
#check Experiment.common_mesh
#check Experiment.refinement
#check Paper.Schedule.submaximum
#check Paper.Schedule.reference_grid
#check Domain.Level.RatesAt.reference_errors

-- Selected individual transitive closures, in addition to the global check.
#print axioms Domain.Vertex.interpolation
#print axioms Domain.AffinePressure.order_one
#print axioms Domain.AffinePressure.order_two
#print axioms Domain.Conforming.describe
#print axioms Domain.Solution.weak
#print axioms Domain.WeakSolution.unique
#print axioms Domain.ClassicalResults.discretization
#print axioms Domain.ArticleInputs.spatial
#print axioms Domain.Level.EndpointScheme.laws
#print axioms Domain.ArticleInputs.convergence
#print axioms Domain.ArticleInputs.manuscript
#print axioms Domain.ArticleInputs.geometric_manuscript
#print axioms Domain.semidiscrete_regularity
#print axioms Domain.ArticleInputs.prediction_comparison
#print axioms Domain.ArticleInputs.counterexample
#print axioms Experiment.article_calculation
#print axioms Experiment.article_refinement
#print axioms Domain.Literature.article
#print axioms Domain.Level.Analysis.interval_agreement
#print axioms Paper.Partition.linear_energy
#print axioms Paper.Flow.derivative_estimate
#print axioms Spatial.split_rate
#print axioms Domain.common_prefix
#print axioms Domain.DeficitSequence.physical
#print axioms Experiment.no_positive_order
#print axioms Domain.convergence
#print axioms Domain.manuscript
#print axioms Domain.geometric_convergence
#print axioms Domain.Mixed.all_meshes
#print axioms Paper.total_error
#print axioms FEM.Red.refining
#print axioms Domain.MeshFamily.failure
#print axioms Domain.prediction_comparison
#print axioms Domain.Mixed.uniform
#print axioms Domain.counterexample
#print axioms Experiment.experimental_data
#print axioms Experiment.critical_quadrature
#print axioms Experiment.Tile.stable
#print axioms Experiment.calculation
#print axioms Experiment.refinement
