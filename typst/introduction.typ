#import "shared.typ": solL, solV, ltwo, unnum

= Introduction <w-sec-intro>

Let $Omega$ be a bounded convex polygon in $RR^2$. We consider the
two-dimensional Navier–Stokes equations subject to the no-slip
boundary condition
$
  cases(
    partial_t u+u dot.op nabla u-Delta u+nabla p=0 & quad "in" Omega times (0,T]\,,
    nabla dot.op u=0 & quad "in" Omega times (0,T]\,,
    u=0 & quad "on" partial Omega times (0,T]\,,
    u=u_0 & quad "in" Omega times {0}.,
  )
$ <w-pde>
Here $u$ and $p$ are the velocity and pressure of the fluid,
respectively, and $T$ is an arbitrary positive number. We assume
that the initial velocity $u_0$ belongs to the following space
$
  solL={v in L^2 (Omega)^2 : nabla dot.op v=0 "in" Omega, quad
       v dot.op nu=0 "on" partial Omega},
$ <w-solenoidal>
where $nu$ denotes the outward unit normal to the boundary and the
normal component is understood in the sense of traces. Let
#unnum[$ solV={v in H_0^1 (Omega)^2 : nabla dot.op v=0} $]
and denote its dual by $dot(H)^(-1) (Omega)$. It is well known
@GiraultRaviart1986 @LMU2022 that problem @w-pde admits a unique weak
solution satisfying
#unnum[$
  u in C([0,T];solL) inter L^2 (0,T;solV), quad
  partial_t u in L^2 (0,T;dot(H)^(-1) (Omega)).
$]
The pressure is determined by prescribing its mean value to be zero.

For initial values in $solL$, regularity estimates for the solution
of @w-pde involve negative powers of $t$. This makes the estimation
of the temporal discretization error near $t=0$ particularly
important. For the semi-implicit Euler method,
Li, Ma and Ueda @LMU2022 proved a first-order error estimate
in time by using a graded temporal mesh. More recently,
Li et al. @LiRaoZhangZhou2025 proved a second-order error
estimate in time for the two-stage Lobatto IIIC method. In their
method the convecting velocity is extrapolated and projected onto a
divergence-free Raviart–Thomas space, while the transported velocity
is evaluated at the internal stages. The convective load at each
stage is therefore orthogonal to the corresponding stage velocity.

For the Crank–Nicolson method, extrapolating both velocities
makes the convective load known before the new velocity is computed.
The load need no longer be orthogonal to the midpoint velocity.
The scalar auxiliary variable (SAV) of Li, Shen and Liu @LLS2022
allows us to cancel the convective work in the energy estimate
while keeping the system linear. Eliminating the scalar leads to
two Stokes problems with the same matrix.

The exact scalar is a prescribed exponential, but its numerical
value depends on the convective work on every preceding interval.
With initial data in $solL$, even the first step can change the
scalar by an amount of order one. In @sav-unpredicted we construct
a fixed initial velocity for which evaluating both factors at the
old velocity in the first step prevents convergence under independent
refinement of the two meshes.

We use a linear Oseen prediction for the transported velocity on a
fixed initial interval. The prediction and the SAV equation are
chosen so that the convective work contributes a nonnegative
coefficient to the scalar error equation. The scalar starts with
two backward Euler steps and is then discretized by the
Crank–Nicolson method. For the velocity we use a time-dependent
weight in the initial interval after the two starting steps.
For weighted approximations of linear parabolic equations we refer
to Lee and Kim @LeeKim2020. On the remaining intervals
we use the standard Crank–Nicolson averages and extrapolate both
velocities in the convection term. Each step requires two linear
solves, in addition to the projection of the convecting velocity.

Let $u_h^(n+1)$ be the numerical solution at $t_(n+1)$ and let
$tau_(n+1)$ denote the length of the corresponding time interval.
For the Taylor–Hood and Stokes–MINI finite element methods on the
graded temporal mesh @w-grid, we prove the error estimate
#unnum[$
  ltwo(u_h^(n+1)-u(t_(n+1)))
    ⩽ C_epsilon h^(2-2epsilon)t_(n+1)^(-1+epsilon)
       + C t_(n+1)^(-2)tau_(n+1)^2,
  quad 0⩽n⩽N-1,
$]
where $epsilon$ can be arbitrarily small and positive. The maximum
time step is required to be sufficiently small independently of the
spatial mesh size. The time discretization error in
Theorem 3.4 of Li et al. @LiRaoZhangZhou2025
is bounded by
#unnum[$ C_epsilon t_(n+1)^(-2-epsilon)tau_(n+1)^2, quad
 0<epsilon<2alpha-3/2 . $]
For the method considered here, we first integrate the semidiscrete
equation on each time interval. The linear terms in the difference
between the solution and its integral mean then have zero average
in the expansion of the convection term. We estimate the remaining
quadratic term and combine the negative-norm and time-weighted
$L^2$-norm estimates of the error.

The paper is organized as follows. In @w-sec-space we introduce
the finite element method and estimate the spatial discretization
error. In @w-sec-method we present the fully discrete method, derive
regularity estimates for the numerical solution and prove the
temporal error estimates. Numerical examples are given in
@w-sec-numerics, followed by the conclusion in Section 5.
