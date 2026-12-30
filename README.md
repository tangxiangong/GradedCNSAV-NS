# Second-order error estimates for a weighted Crank–Nicolson SAV finite element method for the Navier–Stokes equations with critical initial data

- [IMAJNA manuscript](latex/main.pdf) and [LaTeX source](latex/main.tex)
- [Typst manuscript](typst/nonsmooth_cn_sav.pdf) and [Typst source](typst/nonsmooth_cn_sav.typ)
- [Julia solver and reproduction instructions](GradedCNSAV/README.md)
- [Lean theorem](lean/CNSAV/Manuscript.lean), [proof map](lean/ProofMap.md), [external results](lean/ExternalInputs.md) and [verification record](lean/verification.txt)

## Problem and result

The domain is a bounded convex polygon in two dimensions. We study the no-slip problem with unit viscosity, no forcing and a fixed initial velocity in $\dot L^2(\Omega)=L^2_\sigma(\Omega)$. This requires zero divergence and zero normal trace in the weak sense. No positive Sobolev regularity of the datum is assumed.

The spatial semidiscretization and time grading follow [Li, Rao, Zhang and Zhou (2025)](https://arxiv.org/abs/2510.00393). The velocity–pressure pair is Taylor–Hood or Stokes–MINI. The advecting field is projected in $L^2$ onto the divergence-free, zero-normal-trace subspace of $\mathrm{RT}_1$.

The method advances the velocity and the exponential scalar auxiliary variable $S(t)=\exp(-t/T)$ from $S_h^0=1$. Both start with two backward Euler steps. The scalar uses the Crank–Nicolson average from the third step onward.

- Through the last predicted node $J$, a linear Oseen problem supplies the transported velocity. The advecting velocity is known. One shifted Stokes solve then suffices for scalar elimination. The velocity weight after the two starts is $t_i/(t_i+t_{i-1})$.
- After $J$, the method returns to the extrapolated CN–SAV equations. Both stage weights are $1/2$. Two Stokes right-hand sides share one matrix. The scalar continues across the interface.

The cutoff $0<t_*<T$ is fixed independently of the two meshes. The main runs use $t_*=T/32$. The shorter fixed-interval comparison uses $t_*=2^{-20}T$ with $\kappa=5$, leaving 243 of 256 steps unchanged after prediction. The first two steps always lie in the predicted part. The cost is two linear solves per step in addition to the RT projection. The initial Oseen matrix depends on the known velocity.

The joint energy law holds for arbitrary positive steps. During prediction, orthogonality of the Oseen solution and the convective load gives nonnegative damping in the scalar error equation. Section 3 also constructs a fixed $L^2_\sigma$ datum for which evaluating both convective factors at the old velocity in the unmodified startup can prevent convergence under independent refinement.

Let $\tau_i=t_i-t_{i-1}$ and $\tau=\max_i\tau_i$. For $3/4<\alpha<1$ and sufficiently small $\tau$ independent of $h$, the main result in Section 3 gives

$$
\|u_h^i-u_h(t_i)\|_2\le C\tau_i^2 t_i^{-2},
\qquad |S_h^i-e^{-t_i/T}|\le C\tau_i^2 .
$$

Here $u_h$ is the semidiscrete velocity. The velocity gradients at the nodes and at the weighted stages satisfy

$$
\|\nabla(u_h^i-u_h(t_i))\|_2+\|\nabla(Q_i-u_h(t_{i-1/2}))\|_2
\le C\tau_i^2 t_i^{-5/2}.
$$

The time weight $\omega_i=\min(t_i,t_J)$ gives one gradient identity for every step after startup. The estimate also gives order two for the stage gradients in the time-integrated norm on each positive-time interval. The total velocity estimate is

$$
\|u_h^i-u(t_i)\|_2\le C_\varepsilon h^{2-2\varepsilon}t_i^{-1+\varepsilon}
                     + C\tau_i^2 t_i^{-2},
\qquad 0<\varepsilon<1/2 .
$$

The proof uses the same time weight for all three regularity tests. The powers $1$, $1<p<3/2$ and $2$ control the mass error, the numerical velocity in the higher norm and the gradient error. The scalar estimate and a smooth solenoidal test field give uniform smallness of the initial stage dissipation. The estimate of the higher norm then absorbs the contributions of both adjacent nodes using only previously computed velocities. The increment of $t^{4\alpha-3}$ controls the singular coefficient in the error estimate. After prediction the two error equations cancel the common convection work. Generating the time nodes takes $O(N)$ operations with $N\asymp T/\tau$ and $N\le T/\min_i\tau_i$.

## Reproduce the results

Use the existing Julia environment described in [GradedCNSAV](GradedCNSAV/README.md). The eleven CSV files in [results](GradedCNSAV/results/) are sufficient to typeset both editions without rerunning the simulations. From the repository root run

```sh
typst compile --root . typst/nonsmooth_cn_sav.typ
just --justfile latex/Justfile check
(cd lean && lake build && lake env lean Audit.lean && lake env lean Statements.lean)
julia --startup-file=no --compiled-modules=existing --project=GradedCNSAV GradedCNSAV/test/runtests.jl
```

After regenerating numerical data run `just --justfile latex/Justfile tables` before the document checks. The [LaTeX guide](latex/README.md) explains the two layouts, table verification and author information.

## Numerical coverage

| Study | Parameter range | Archive |
| --- | --- | --- |
| Time refinement | $m=8$, $\alpha=0.8$, both pairs | [Trials](GradedCNSAV/results/temporal.csv), [references](GradedCNSAV/results/temporal_references.csv) |
| Independent spatial refinement | $m=16$, $\alpha=0.8$, both pairs | [Trials](GradedCNSAV/results/independent.csv), [references](GradedCNSAV/results/independent_references.csv) |
| Grading closer to $3/4$ | $m=8$, $\alpha=0.76$, both pairs | [Trials](GradedCNSAV/results/alternate.csv), [references](GradedCNSAV/results/alternate_references.csv) |
| A fixed datum outside every $H^s$, $s>0$ | $m=8,16,32$, $N=64,128,256$, both pairs | [Projection](GradedCNSAV/results/critical_projection.csv), [time](GradedCNSAV/results/critical_temporal.csv), [space](GradedCNSAV/results/critical_spatial.csv), [midpoint gradients](GradedCNSAV/results/critical_midpoint.csv), [shorter interval](GradedCNSAV/results/critical_short_layer.csv) |

The first three studies double $N$ from 8 to 256 and use same-space references with 512, 1024, 2048 and 4096 steps. The last study exploits vanishing polynomial moments so that a finite sum computes the projection of a single infinite-series velocity exactly on each dyadic mesh. The archive includes the velocity and gradient differences between successive terminal values, exact SAV errors and a midpoint reference refinement check. Equation (4.2) is tested independently using rational barycentric integration in [generate_tables.py](latex/scripts/generate_tables.py).

## Formal scope

[CNSAV.Domain.ArticleInputs.manuscript](lean/CNSAV/Manuscript.lean) gives the estimates in the notation of the main theorem. It takes separate lower and upper grading constants. For the original nodes it computes the maximum step and the cutoff, proves the mixed endpoint equations have a solution and bounds every solution of those equations. The theorem fixes a positive step threshold, one positive temporal constant and a spatial coefficient for each loss exponent before either mesh is chosen. `Level.ErrorBounds` states the resulting inequalities in physical norms. The integrated gradient estimate on a positive-time interval includes the length of the portion of the first step inside the interval.

[CNSAV.Domain.ArticleInputs.convergence](lean/CNSAV/Convergence.lean) treats a fixed mass datum on the polygon. Its conclusion includes existence and uniqueness of the continuous weak solution, its exact energy identity, mixed velocity and pressure uniqueness, weighted smoothing at every derivative order, solvability of the predicted method and the spatial, temporal and total error estimates. The time threshold and constants are chosen before the element pair, diameter and partition. On the same mixed space, [the projection and product bounds](lean/CNSAV/ProjectionOrders.lean) hold simultaneously for $0<r<1/2$. The velocity gradient is the weak gradient on the original domain. The positive discrete operator represents $-A_h$.

[ArticleInputs.geometric_manuscript](lean/CNSAV/Manuscript.lean) takes the conforming partition, a uniform diameter-to-inradius bound and a quasi-uniformity bound. It derives the affine estimates and mixed stability for every MINI mesh and every Taylor–Hood mesh with at least three triangles. The latter condition is automatic below a diameter threshold depending only on the polygon. `ArticleInputs.manuscript` also applies directly with the manuscript's stated inf-sup hypothesis.

The main proofs use one [collection of classical results](lean/CNSAV/ExternalResults.lean). The thirteen fields of `ClassicalResults` concern stationary elliptic problems, interpolation, Sobolev and potential estimates, the scalar product rule, extension and ordinary element approximation. `ArticleInputs` adds the continuous Navier–Stokes solution for fixed solenoidal mass data. The [input list](lean/ExternalInputs.md) gives the spaces, exponents, literature and the point of application for each field. It also compares the hypotheses of [Li–Rao–Zhang–Zhou (2025)](https://arxiv.org/abs/2510.00393) with those used here. Their small-time spatial estimate and their Lobatto time discretization do not enter as hypotheses.

[ClassicalResults.discretization](lean/CNSAV/EndpointEnergy.lean) gives the fractional estimates on one fixed mixed space and the joint energy identity for arbitrary positive time steps. [Domain.semidiscrete_regularity](lean/CNSAV/SemidiscreteRegularity.lean) and [ArticleInputs.spatial](lean/CNSAV/SemidiscreteError.lean) use neither a time grid nor a prediction window. The latter estimates every pair of a continuous weak solution and a mixed or projected trajectory on the finite interval. [ArticleInputs.counterexample](lean/CNSAV/Counterexample.lean) constructs a common stable refinement on each polygon. The same datum and grids give convergence with prediction and a uniform positive error on a positive-time interval without it. [Experiment.article_calculation](lean/CNSAV/ExperimentErrors.lean) and [Experiment.article_refinement](lean/CNSAV/TrialRefinement.lean) concern the actual fitted triangles, finite equations and exact mathematical measurements.

The background can be verified separately. [Literature.article](lean/CNSAV/ContinuumExistence.lean) derives `ArticleInputs` from [three residual hypotheses](lean/CNSAV/Literature.lean), namely H² membership of weak Dirichlet solutions and stationary Stokes velocities and the scalar fractional Leibniz inequality on Schwartz functions. This route proves weak stationary solvability, pressure regularity, the operator bounds and the continuous all-order estimates. It yields `Domain.convergence` and `Domain.manuscript` with the same conclusions as the corresponding `ArticleInputs` theorems. The [proof map](lean/ProofMap.md) links each manuscript statement to the relevant theorem.

| Conclusion | Entry points |
| --- | --- |
| Zero trace, weak normal component and solenoidal approximation | [BoundaryClosure](lean/CNSAV/BoundaryClosure.lean), [WeakNormalTrace](lean/CNSAV/WeakNormalTrace.lean), [InteriorDensity](lean/CNSAV/InteriorDensity.lean), [BoundarySpaces](lean/CNSAV/BoundarySpaces.lean) |
| Weak stationary solves, H¹ pressure, operator bounds and the Stokes graph | [StationaryPressure](lean/CNSAV/StationaryPressure.lean), [EllipticShift](lean/CNSAV/EllipticShift.lean), [StationaryRegularity](lean/CNSAV/StationaryRegularity.lean), [StokesExtension](lean/CNSAV/StokesExtension.lean) |
| Weak solution, energy and uniqueness for mass data | [WeakTrajectory](lean/CNSAV/WeakTrajectory.lean), [EnergyChain](lean/CNSAV/EnergyChain.lean), [WeakUniqueness](lean/CNSAV/WeakUniqueness.lean), [WeakRegularity](lean/CNSAV/WeakRegularity.lean) |
| Global continuous solution and all positive-time derivatives | [StationaryLimit](lean/CNSAV/StationaryLimit.lean), [JetContinuum](lean/CNSAV/JetContinuum.lean), [SelectedEquation](lean/CNSAV/SelectedEquation.lean), [ContinuumExistence](lean/CNSAV/ContinuumExistence.lean) |
| Inball geometry, edge tests at boundary cells and uniform inf-sup bounds | [PhysicalTriangulation](lean/CNSAV/PhysicalTriangulation.lean), [TwoNeighbors](lean/CNSAV/TwoNeighbors.lean), [FaceSelection](lean/CNSAV/FaceSelection.lean), [PatchInfSup](lean/CNSAV/PatchInfSup.lean), [MinimumCells](lean/CNSAV/MinimumCells.lean) |
| Actual spaces, RT projection and Galerkin trajectory | [PhysicalSpaces](lean/CNSAV/PhysicalSpaces.lean), [ClassicalFlux](lean/CNSAV/ClassicalFlux.lean), [LevelAnalysis](lean/CNSAV/LevelAnalysis.lean), [MixedPath](lean/CNSAV/MixedPath.lean), [PhysicalSmoothing](lean/CNSAV/PhysicalSmoothing.lean) |
| Graded mesh, cutoff, Oseen prediction, scalar weights and joint energy | [Grading](lean/CNSAV/Grading.lean), [PredictedRun](lean/CNSAV/PredictedRun.lean), [ResponseFormulas](lean/CNSAV/ResponseFormulas.lean), [JointDissipation](lean/CNSAV/JointDissipation.lean) |
| Intrinsic interpolation on polygons and the plane, critical embedding and smooth density | [PolygonInterpolation](lean/CNSAV/PolygonInterpolation.lean), [PlaneInterpolation](lean/CNSAV/PlaneInterpolation.lean), [CriticalEmbedding](lean/CNSAV/CriticalEmbedding.lean), [FractionalCore](lean/CNSAV/FractionalCore.lean) |
| Subcritical zero extension, reference triangles and continuous interpolation bounds | [StripExtension](lean/CNSAV/StripExtension.lean), [ReferenceExtension](lean/CNSAV/ReferenceExtension.lean), [Agmon](lean/CNSAV/Agmon.lean) |
| Continuous affine elements, nodal velocity error and both orders of pressure approximation | [GluedWeak](lean/CNSAV/GluedWeak.lean), [NodalEstimate](lean/CNSAV/NodalEstimate.lean), [PressureFirst](lean/CNSAV/PressureFirst.lean), [PressureSecond](lean/CNSAV/PressureSecond.lean) |
| Canonical RT₁ moments, cancellation of normal traces and both local orders | [RTConstruction](lean/CNSAV/RTConstruction.lean), [RTNormalBalance](lean/CNSAV/RTNormalBalance.lean), [RTLocalErrors](lean/CNSAV/RTLocalErrors.lean) |
| Mixed endpoint equations and linear solution formulas | [EndpointScheme](lean/CNSAV/EndpointScheme.lean), [EndpointEquivalence](lean/CNSAV/EndpointEquivalence.lean), [EndpointAlgorithm](lean/CNSAV/EndpointAlgorithm.lean) |
| Mixed Stokes projection and the full discrete load | [RitzEquations](lean/CNSAV/RitzEquations.lean), [RitzTheory](lean/CNSAV/RitzTheory.lean), [RitzLift](lean/CNSAV/RitzLift.lean), [LiftDetails](lean/CNSAV/LiftDetails.lean) |
| Discrete interpolation, piecewise H¹ estimates and fractional inverse inequalities | [InterpolationIdentities](lean/CNSAV/InterpolationIdentities.lean), [PolarizedMinimum](lean/CNSAV/PolarizedMinimum.lean), [BrokenScale](lean/CNSAV/BrokenScale.lean), [FixedDegree](lean/CNSAV/FixedDegree.lean) |
| Spatial projection, nonlinear products and evolution error at arbitrary fixed terminal time | [FractionalAssembly](lean/CNSAV/FractionalAssembly.lean), [HeatExistence](lean/CNSAV/HeatExistence.lean), [SpatialRate](lean/CNSAV/SpatialRate.lean) |
| Construction of `AnalyticInputs` and `GradientInputs`, bootstrap and total error | [AnalyticAssembly](lean/CNSAV/AnalyticAssembly.lean), [GradientAssembly](lean/CNSAV/GradientAssembly.lean), [ContinuationAssembly](lean/CNSAV/ContinuationAssembly.lean), [PhysicalRates](lean/CNSAV/PhysicalRates.lean) |
| Node and midpoint gradients, integrated estimates and independent refinement | [PhysicalGradients](lean/CNSAV/PhysicalGradients.lean), [PositiveRates](lean/CNSAV/PositiveRates.lean), [FamilyConvergence](lean/CNSAV/FamilyConvergence.lean) |
| Stable mixed families and the experimental diagonal correction | [RedSequence](lean/CNSAV/RedSequence.lean), [ConjugateL2](lean/CNSAV/ConjugateL2.lean), [MixedStability](lean/CNSAV/MixedStability.lean), [UniformRefinement](lean/CNSAV/UniformRefinement.lean), [TileStability](lean/CNSAV/TileStability.lean) |
| Failure of the unpredicted method on a diagonal of an admissible refining family | [LocalizedLoad](lean/CNSAV/LocalizedLoad.lean), [WeakStress](lean/CNSAV/WeakStress.lean), [MomentumLimit](lean/CNSAV/MomentumLimit.lean), [DomainFamily](lean/CNSAV/DomainFamily.lean), [PredictionComparison](lean/CNSAV/PredictionComparison.lean), [Counterexample](lean/CNSAV/Counterexample.lean) |
| Exact experimental data and discretization | [HatVelocity](lean/CNSAV/HatVelocity.lean), [ExactTruncation](lean/CNSAV/ExactTruncation.lean), [InitialQuadrature](lean/CNSAV/InitialQuadrature.lean), [FormQuadrature](lean/CNSAV/FormQuadrature.lean), [ReportedSwitch](lean/CNSAV/ReportedSwitch.lean), [ShortSwitch](lean/CNSAV/ShortSwitch.lean) |
| Assembly, reference substeps and exact error comparisons | [NormalizedTrials](lean/CNSAV/NormalizedTrials.lean), [AssembledScheme](lean/CNSAV/AssembledScheme.lean), [ReferenceComparison](lean/CNSAV/ReferenceComparison.lean), [ExperimentErrors](lean/CNSAV/ExperimentErrors.lean), [TrialRefinement](lean/CNSAV/TrialRefinement.lean), [MeshDifferences](lean/CNSAV/MeshDifferences.lean) |

[Audit.lean](lean/Audit.lean) checks inclusion of every proof module under `lean/CNSAV` and collects transitive axiom dependencies of every project declaration. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The audit also traces the bodies of selected theorems and of the two definitions that construct `AnalyticInputs` and `GradientInputs`. It checks for the required intermediate proofs in each body, verifies the input fields and checks that the primary results are independent of the supplementary reduction. For each source module the audit requires a path from an audited entry point to a checked theorem or definition body. The auxiliary linear estimates in `DirectStokes` and `DirectRate` have independent checks. The ten paper applications typecheck with the stated assumptions, and the audit rejects paths from these ten proofs to either auxiliary linear module. [Statements.lean](lean/Statements.lean) prints the theorem parameters and the definitions governing the conclusions. The [verification record](lean/verification.txt) gives commands for both checks. The Lean results about quadrature concern polynomial exactness. The floating-point implementation and the values in the numerical tables are checked separately.

### Changes to the Lean interface

* [The article interface](lean/CNSAV/ExternalResults.lean) is `Domain.ArticleInputs Ω`. The static applications `Literature.estimates`, `Literature.prepare`, `Literature.all_orders` and `Domain.common_prefix` use `ClassicalResults Ω`. `ClassicalEstimates.embedding` and `Products.embedding` carry the unrestricted polygonal embedding. Code using `Products.bounded` must now extract the constant and inequality from `Products.embedding` and apply the inequality to the field and its membership proof. `Level.Smoothing.uniform_weight` takes the strong interpolation estimates at the chosen exponent.
* `Domain.convergence` and `Domain.manuscript` now state the named predicates `UniformConvergence` and `ManuscriptConclusion`. Unfold `Level.EndpointConclusions` for the time-grid quantifiers. Its mesh conclusions include `Level.ArbitrarySteps` with [the physical step laws](lean/CNSAV/EndpointEnergy.lean), `Level.IntervalAgreement` and [spatial accuracy](lean/CNSAV/SemidiscreteError.lean) at all loss exponents before selection of a reference trajectory. `Level.Convergence` takes `PrefixBounds d` and includes finite-interval agreement, the forced linear test, initial estimates, both forms of the nonlinear load and the shrinking-interval limit. Proofs destructuring the uniform or geometric theorem receive the new prefix bounds before the assertions about the solution. `ClassicalEstimates.smoothing` also supplies the continuous initial modulus. `Level.Smoothing` records the physical derivative energy and boundedness.
* `Paper.clipped_ratio` uses the time origin, increasing nodes and cutoff bound directly. `Paper.forced_high_step` treats arbitrary sequences. `Spatial.linear_difference`, `Spatial.spatial_step` and `Spatial.spatial_trace` require a complete ambient space for the strong integrals. `Level.Linear` includes `continuous` and `discrete` energy and derivative estimates, and its `mass` field uses the minimum of the contraction bound and the split-integral estimate. The transfer coefficient in `differenceCost` is now 22. `Level.Comparison.consistency` records the minimum of the two physical flux bounds.
* `Domain.prediction_comparison` and `Domain.counterexample` return `MeshComparison` and `CommonRefinement`. `PredictionComparison.physical` records the failure for all mixed solutions. `Experiment.fitted_study`, `Experiment.calculation` and `Experiment.refinement` return `FittedConclusion`, `Calculation` and `RefinementConclusion`. `InitialAssembly` additionally records packet seminorms, divergence of the series and exclusion of every positive Sobolev order.
* `CNSAV.Paper.total_error` now lives in [PhysicalRates](lean/CNSAV/PhysicalRates.lean). Its arguments describe the spatial and temporal problems. The proof derives the spatial error from the stationary comparison and nonlinear estimates. Users starting from a triangulation can apply `CNSAV.Domain.ArticleInputs.convergence` directly.
* `CNSAV.Domain.Literature Ω` is independent of the shape bound. Its consumers take the bound with the mesh assumptions. The fields `poisson` and `stokes` use the qualitative statements in [EllipticShift](lean/CNSAV/EllipticShift.lean). Their `.regularity` theorems recover the quantitative forms. The nodal, scalar and canonical RT₁ approximations are proved by `Literature.element`. The common triangle hull lemma is `CNSAV.FEM.Triangle.cell_hull` and is used by both element assembly and the experimental meshes.
* `CNSAV.Domain.Literature.equation` is now a theorem. `ContinuousTheory` selects a single trajectory for all finite horizons, and `PhysicalSolution.smoothing` records the weighted derivatives. `Solution.physical` uses `RegularTrajectory` on the longer interval and a solenoidal initial datum. `PhysicalSolution` includes the weak solution, its uniqueness and dissipation. `Homogeneous` includes the boundary space identifications, normalized Helmholtz potential and dual extension of the Stokes operator. `Level.FractionalBounds` takes the same continuous inverse `K` as the heat path. Its `lift` field returns the pressure and the mixed equation for the unprojected discrete load.
* `CNSAV.Paper.prefix_comparison` now takes a current-node flag, bounds histories only where used and allows the initial power contribution. The interval statement is `Paper.singular_comparison`. `Paper.history_bound` replaces the separate increment proofs `CNSAV.normalized_increment`, `Paper.gradientWeight_mono` and `Paper.gradient_increment`. `graded_prefix` and `Paper.gradient_comparison` keep their statements. `Paper.nodes_mono` is defined in [HistoryBound](lean/CNSAV/HistoryBound.lean) and `CNSAV.graded_power_increment` in [PowerIncrement](lean/CNSAV/PowerIncrement.lean). Both retain their original types.
* `CNSAV.DiscreteInitial.uniform_local_bounds` exposes the tolerance `localTolerance` in its conclusion. Proofs that previously selected an existential witness should use that value.

## Changes to the previous edition

The critical-data paper replaces the old initial-regularity analysis and supplement in place. The [Julia interface](GradedCNSAV/README.md#api-changes) requires an explicit initial field, uses triangular meshes with TH or MINI, and changes the grading and experiment files. The exponential scalar, damping keyword and observation callback are preserved. The Lean trajectory, step parameters, theorem signatures and module set have changed. In particular, `AnalyticInputs` takes the predictor, scalar sequence and damping parameter as additional arguments. Code constructing `GradientInputs` must provide the Stokes curve and its derivative bounds. The former auxiliary-sequence inputs to `DiscreteInitial.uniform_local_bounds` are replaced by stage dissipation and nodal estimates. `DirectEnergy.two_test_balances` has been replaced by `clipped_balance` and the original mass polarization. `Weights.mean_estimate` and `gap_estimate` take a non-strict upper bound on the clipped time, and `Paper.nodal_stability` derives nonnegativity of the higher energy internally. Old imports and proof applications must be updated.
