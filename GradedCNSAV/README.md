# GradedCNSAV

A linear Crank–Nicolson method with an exponential scalar auxiliary variable (SAV) for finite element integration of the two-dimensional no-slip Navier–Stokes equations. The paper assumes unit viscosity and zero external load. The solver also accepts positive viscosity, interval loads and an optional pressure callback.

## Run the solver

Use Julia 1.13.5 with the checked-in manifest. The project depends on Gridap 0.20.12 and LinearAlgebra. In this directory run

```sh
julia --startup-file=no --project=. -e 'using Pkg; Pkg.instantiate()'
julia --startup-file=no --project=. test/runtests.jl
```

The following Julia example uses the first datum of the paper. The experiment file defines the field and mesh. Including it does not run the studies.

```julia
include("experiments.jl")
fe = discretize(domain_mesh(8), rough_velocity; pair=:MINI, initial_degree=8)
nodes = graded_grid(64, 5; T=1.0)
result = evolve(fe, nodes; method=:endpoint)
field = velocity(fe, result.u)
@show result.s result.tau result.eta_E result.eta_C
```

You can also supply a Gridap model of another convex polygon with affine triangular cells and the full no-slip boundary tagged. The initial field must be a two-component velocity. Choose `initial_degree` to resolve its weak projection load.

| Pair | Velocity | Pressure | Minimum quadrature degree for the discrete forms |
| --- | --- | --- | --- |
| `:TH` | continuous quadratic | continuous affine, zero mean | 6 |
| `:MINI` | continuous affine plus cubic bubble in each component | continuous affine, zero mean | 8 |

[RTProjection.jl](src/RTProjection.jl) projects the first argument of the convection form into the solenoidal subspace of RT₁ with zero normal trace. It uses the rotated gradients of continuous quadratic stream functions and a cached scalar stiffness factorization. The tests compare this calculation with a separate conforming RT₁ and discontinuous affine mixed solve.

The [convex hexagon tests](test/weighted_energy.jl) independently assemble the advective load. They compare the cumulative energy against a fixed Stokes test field and evaluate the order-1.25 identity before and after prediction. For the latter they solve the constrained elliptic problems defining the interpolation norms, using spacings 0.5 and 0.25 over the logarithmic interval from −26 to 64. The input and output of the discrete Stokes operator are projected onto the velocity kernel.

## Time stepping and output

`graded_grid(N, κ; T)` requires at least three steps, $\kappa=1/(1-\alpha)>4$ and a positive finite final time admitting a largest step below one. With $\tau=\max_n \tau_n$ the first two steps equal $\tau^\kappa$. A scalar bisection with a telescoped normalization and one pass over the nodes costs $O(N)$ for fixed machine precision. A grid with minimum step $\tau_{\min}$ always has $N\le T/\tau_{\min}$.

`evolve` takes a strictly increasing vector starting at zero. It initializes the exponential SAV at one and advances it once per step. Use `γ=1/last(nodes)` for the paper's reference $S(t)=e^{-\gamma t}$. The default is `γ=1.0`. All archived studies use $T=1$.

The first two steps are backward Euler for both unknowns. The scalar then uses the arithmetic mean at every step. The default `layer_end=last(nodes)/32` is a physical time. The solver predicts through the last node at or before `layer_end`, always including the first two intervals. For fixed $0<t_*<T$ the fraction $J/N$ tends to $(t_*/T)^{1/\kappa}$. The shorter comparison uses `layer_end=last(nodes)*2.0^(-20)` for $\kappa=5$.

- Through step $J$, one linear Oseen solve predicts the transported velocity. Its matrix uses the known convecting field. The velocity weight from step three to $J$ is $t_i/(t_i+t_{i-1})$. A single shifted Stokes response completes elimination.
- On steps $i>J$, both velocity factors are extrapolated, the velocity weight is $1/2$, and two Stokes right-hand sides share the same matrix.
- `:elimination` uses the stage variables. `:endpoint` enforces incompressibility at the new endpoint. `:coupled` assembles the mixed velocity, pressure and scalar stage system directly for comparison.
- A positive `reuse_fraction` allows reuse of a nearby Stokes factorization only when the current residual meets `solve_tol`. Set `corrections` in `discretize` to request iterative refinement.
- `subdivisions` divides each supplied interval before the scheme is applied. The two Euler steps and the cutoff are evaluated on the refined grid.

`observe(n,t,u,s,Q,Σ,D)` receives the new velocity and scalar, the two stage values and the joint dissipation. The returned tuple contains the terminal velocity `u`, terminal SAV `s`, largest time step `tau`, external work `work`, dissipation `sum_D`, and the three normalized diagnostics `eta_E`, `eta_C` and `Gplus`. They measure the maximum step defect, cumulative defect and maximum positive increment in joint energy, relative to $\mathcal H_h^0$. The balance is

$$
\mathcal H_h^N+\texttt{sum_D}=\mathcal H_h^0+\texttt{work},
\qquad \mathcal H_h^i=\|u_h^i\|_2^2+|S_h^i|^2.
$$

For the optional forced problem, `average_load(a,b)` returns the interval mean weak load on all free velocity tests. Use `assemble_velocity_load(fe, field)` for a mass load. The work on the interval is $2\tau_i\langle f_i,Q_i\rangle$. Use `observe_pressure(n,a,b,p)` and `pressure(fe,p)` for the mean-zero pressure. The paper's homogeneous error estimates do not cover forcing or pressure errors.

## Reproduce the paper

Run one Julia process at a time. The experiments use one BLAS thread. Set `CNSAV_RESULTS` to an alternative output directory to preserve the archived files.

```sh
julia --startup-file=no --project=. experiments.jl temporal
julia --startup-file=no --project=. experiments.jl independent
julia --startup-file=no --project=. experiments.jl alternate
julia --startup-file=no --project=. critical_study.jl
```

The first three runs use both element pairs on the oblique parallelogram spanned by $(8,1.2)$ and $(1.6,4)$. The datum is the curl of a compactly supported tensor product of hats. The three $(m,\alpha)$ pairs are $(8,0.8)$, $(16,0.8)$ and $(8,0.76)$. Trials double $N$ from 8 to 256. The archive records the same-space reference changes at 512, 1024, 2048 and 4096 steps, including changes above the five percent reporting threshold. Orders use the actual maximum-step ratios.

The [critical study](critical_study.jl) adds the curls of countably many shrinking triangle bubbles to the same datum. The resulting fixed velocity belongs to $L^2_\sigma$ and to no positive-order Sobolev space. On the mesh $m=2^k$, integration of the first $k$ terms gives its exact finite element projection because every omitted term has zero load against the discrete velocity tests. The study checks this cancellation, compares terminal velocities and their gradients at successive time refinements for $m=8,16,32$ and uses a common continuous cubic space for cross-mesh comparisons at $N=64,128,256$. For the midpoint gradient comparison on $m=8$, it subdivides each time interval into 8 and 16 equal parts in separate reference computations and measures the gradient on $(1/8,1]$. The same driver also evaluates each of the 18 temporal trials with the shorter fixed prediction interval. It writes the actual cutoff node and time together with the errors in [critical_short_layer.csv](results/critical_short_layer.csv). See Sections 4.3 and 4.4 of the paper.

To reproduce all 108 trajectories in a separate directory and compare all eleven CSV files, run the following from `GradedCNSAV/` with the pinned environment. The first three studies use 36 trials and 24 reference runs. The critical study uses 18 trials at each of the two prediction cutoffs and 12 midpoint reference runs. The comparison is byte for byte, so floating-point or solver differences on other platforms can affect it.

```sh
export CNSAV_RESULTS="$(mktemp -d)"
julia --startup-file=no --compiled-modules=existing --project=. -e '
include("critical_study.jl")
BLAS.set_num_threads(1)
for (name, m, κ) in (("temporal",8,5.0),("alternate",8,1/(1-0.76)),("independent",16,5.0))
    temporal_study(name,m,κ,TRIAL_STEPS; directory=ENV["CNSAV_RESULTS"])
    GC.gc()
end
critical_study(ENV["CNSAV_RESULTS"])
'
diff -qr results "$CNSAV_RESULTS"
```

After updating the archive, rebuild the two [manuscript editions](../latex/README.md).

## API changes

- `discretize(model, u0; pair)` requires an explicit initial field. The built-in example mesh is now `polygon_mesh(m)`. The former square-mesh helpers and Scott–Vogelius reduction have been removed.
- `graded_grid` now constructs the critical-data grading and rejects $\kappa\le4$. The old equal-step and weaker-grading experiments are no longer targets.
- `evolve` takes the new `layer_end` keyword and uses the Oseen predictor on that interval. The `γ` parameter, `result.s` and seven-argument observation callback remain available. Unforced results now include `work` and `sum_D` as well.
- The numerical drivers, tables and CSV schemas have changed. The previous forcing, pressure, history and logarithmic growth studies do not apply to this discretization.
