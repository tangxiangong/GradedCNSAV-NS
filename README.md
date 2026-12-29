# Second-order error estimates for a weighted Crank–Nicolson SAV finite element method for the Navier–Stokes equations with critical initial data

- [IMAJNA manuscript](latex/main.pdf) and [LaTeX source](latex/main.tex)
- [Typst manuscript](typst/nonsmooth_cn_sav.pdf) and [Typst source](typst/nonsmooth_cn_sav.typ)
- [Julia solver and reproduction instructions](GradedCNSAV/README.md)
- [Lean theorem](lean/CNSAV/LocalRates.lean) and [verification record](lean/verification.txt)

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
(cd lean && lake build && lake env lean Audit.lean)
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

The Lean project uses the [pinned toolchain](lean/lean-toolchain). It represents the discrete solenoidal space with two Hilbert norms for mass and stiffness. Its positive stiffness operator represents $-A_h$ in the paper.

| Estimate or construction | Lean modules |
| --- | --- |
| Coupled SAV equations, joint energy, Schur complement, Oseen prediction | [Discrete](lean/CNSAV/Discrete.lean), [TimeWeightedStep](lean/CNSAV/TimeWeightedStep.lean), [Solvability](lean/CNSAV/Solvability.lean) |
| First-step Schur bound and persistent loss for the unmodified startup | [StartupLoss](lean/CNSAV/StartupLoss.lean) |
| Exponential Taylor defects, sign-changing CN propagation and scalar convergence | [SAV](lean/CNSAV/SAV.lean) |
| Weighted mass and higher-order tests, small initial norms | [WeightedIdentity](lean/CNSAV/WeightedIdentity.lean), [DirectEnergy](lean/CNSAV/DirectEnergy.lean), [ClippedEnergy](lean/CNSAV/ClippedEnergy.lean), [InitialEnergy](lean/CNSAV/InitialEnergy.lean), [DiscreteInitial](lean/CNSAV/DiscreteInitial.lean) |
| Evolution operator error from the stationary Stokes error and individual smoothing bounds | [StokesTransfer](lean/CNSAV/StokesTransfer.lean) |
| Time averaging, product splitting and startup estimates | [MeanConsistency](lean/CNSAV/MeanConsistency.lean), [LocalLoad](lean/CNSAV/LocalLoad.lean), [ErrorEquation](lean/CNSAV/ErrorEquation.lean), [Startup](lean/CNSAV/Startup.lean) |
| Combined test, weighted absorption and CN error cancellation | [TimeWeightedEnergy](lean/CNSAV/TimeWeightedEnergy.lean), [LocalStepBound](lean/CNSAV/LocalStepBound.lean), [Front](lean/CNSAV/Front.lean), [LocalErrorBudget](lean/CNSAV/LocalErrorBudget.lean), [PrefixComparison](lean/CNSAV/PrefixComparison.lean), [Tail](lean/CNSAV/Tail.lean) |
| Positive-time continuation and full accumulated energy | [Continuation](lean/CNSAV/Continuation.lean), [PaperTheorem](lean/CNSAV/PaperTheorem.lean), [NodalStability](lean/CNSAV/NodalStability.lean) |
| Clipped-time gradient identity, mass residual and second-order gradient estimate | [NodalGradient](lean/CNSAV/NodalGradient.lean), [GradientLoad](lean/CNSAV/GradientLoad.lean), [GradientBudget](lean/CNSAV/GradientBudget.lean), [GradientRate](lean/CNSAV/GradientRate.lean) |
| Local rates, midpoint gradients and total error comparison | [RateData](lean/CNSAV/RateData.lean), [LocalRates](lean/CNSAV/LocalRates.lean), [StageError](lean/CNSAV/StageError.lean) |

The predictor, momentum and exponential scalar equations are the fields of `WeightedTrajectory`. The discrete theorems `CNSAV.Paper.local_convergence` and `CNSAV.Paper.midpoint_gradient_convergence` use the mesh inequalities in [PaperData](lean/CNSAV/PaperData.lean). The projection and interpolation bounds, startup and restart estimates, integrated reference equation, local product bounds and bounds on the reference solution enter through `CNSAV.Paper.AnalyticInputs`. The initial dissipation comparison is proved in `CNSAV.DiscreteInitial.comparison`. The higher norm estimate and `CNSAV.Paper.AnalyticInputs.highStep` are derived from the actual trajectory. The proof of the continuation uses those results and the estimates at preceding nodes.

For the pointwise gradient rates, `GradientInputs` supplies the Stokes image of the reference curve, its samples and integral means, bounds for its first two derivatives, and the spatial and extrapolation estimates. The formalization derives the weighted quadrature error and its graded sum. For the linear spatial comparison, `CNSAV.StokesTransfer.evolution_error` uses forward and backward homogeneous solutions, their separate smoothing estimates and the stationary inverse bound to prove the operator error of order $h^2/t$. The proof keeps both endpoint projections. PDE regularity, finite element approximation, the nonlinear spatial estimate, the other reference consistency estimates and the spatial construction in the counterexample are treated in the manuscript. The total-error comparison in Lean takes the spatial bound as input. The audit checks every source module and permits only `propext`, `Classical.choice` and `Quot.sound`.

## Changes to the previous edition

The critical-data paper replaces the old initial-regularity analysis and supplement in place. The [Julia interface](GradedCNSAV/README.md#api-changes) requires an explicit initial field, uses triangular meshes with TH or MINI, and changes the grading and experiment files. The exponential scalar, damping keyword and observation callback are preserved. The Lean trajectory, step parameters, theorem signatures and module set have changed. In particular, `AnalyticInputs` takes the predictor, scalar sequence and damping parameter as additional arguments. Code constructing `GradientInputs` must provide the Stokes curve and its derivative bounds. The former auxiliary-sequence inputs to `DiscreteInitial.uniform_local_bounds` are replaced by stage dissipation and nodal estimates. `DirectEnergy.two_test_balances` has been replaced by `clipped_balance` and the original mass polarization. `Weights.mean_estimate` and `gap_estimate` take a non-strict upper bound on the clipped time, and `Paper.nodal_stability` derives nonnegativity of the higher energy internally. Old imports and proof applications must be updated.
