#import "shared.typ": data, result-table, fixed, sci, unnum, ltwo, solL

= Numerical examples <w-sec-numerics>

== Discretization and error measurement

We take the interior of the parallelogram spanned by $(8,1.2)$
and $(1.6,4)$, unit viscosity and $T=1$. Write
$F(xi,eta)=(8xi+1.6eta,1.2xi+4eta)$.
Subdivide each edge into $m$ equal parts and bisect each resulting
parallelogram along the diagonal of slope $-1$ in parameter coordinates.
We use both Taylor–Hood (TH) and Stokes–MINI (MINI) elements.
On this triangulation $"RT"_0^1 (cal(T)_h)$ is the rotated gradient
of the continuous piecewise quadratic space with zero boundary values. Indeed, the linear part of the divergence of
$x(b dot.op x)$ is $3b dot.op x$, so a solenoidal field is
piecewise affine. Its continuous normal trace gives a continuous
piecewise quadratic stream function on the simply connected polygon,
constant on the boundary. The converse follows by taking tangential
derivatives along each edge. Thus one Poisson factorization can be reused
for all advecting-field projections. Unless otherwise specified we
use $t_*=T/32$. We solve the Oseen and Stokes equations in
@sav-oseen-elimination through $t_J$, and the two Stokes problems
in @w-schur on the subsequent steps. In the implementation we solve for
the endpoint velocity, imposing the divergence constraint directly on $u_h^(n+1)$. We use degree
six quadrature for TH and degree eight for MINI to integrate the
discrete forms.

Let $H_(a,b,c)$ be the continuous piecewise affine hat supported on
$[a,c]$ with value one at $b$. Our first datum is
$
 psi(F(xi,eta))=H_(1/8,3/8,6/8)(xi) H_(2/8,5/8,7/8)(eta),
 quad u_0=(partial_2 psi,-partial_1 psi).
$ <w-hat>
The stream function is compactly supported in the domain. Its curl
is in $solL$ and has tangential jumps across interior lines.
For $m$ a multiple of eight these lines follow element edges.
Degree eight quadrature computes the initial projection load exactly.

For the temporal partition with $N$ steps, set
#unnum[$
 kappa=1/(1-alpha),quad a_n=1+(n-2)/kappa quad (n⩾2),quad
 b_n=a_n^kappa-a_(n-1)^kappa quad (n⩾3).
$]
Determine $tau$ by solving
#unnum[$
  2tau^kappa+tau sum_(n=3)^N b_n/b_N=1,quad
  tau_1=tau_2=tau^kappa, quad tau_n=tau b_n/b_N quad (n⩾3).
$]
The left side is strictly increasing from zero and exceeds one at
$tau=1$. Since $b_n asymp n^(kappa-1)$ and $b_n$ is increasing,
$tau=max tau_n asymp N^(-1)$ and $t_n asymp (n/N)^kappa$.
These steps satisfy @w-grid. By summation,
#unnum[$
 t_i=2tau^kappa+(1-2tau^kappa)(a_i^kappa-1)/(a_N^kappa-1),quad 2⩽i⩽N .
$]
Consequently $J/N arrow.r (t_* /T)^(1/kappa)$. At $N=256$, the choice
$t_*=T/32$ gives $J=126$ for $alpha=0.8$ and $J=110$ for
$alpha=0.76$. The number of linear solves is independent of
$J$, but the Oseen matrix depends on the preceding velocities.

The sum in the equation for $tau$ is $(a_N^kappa-1)/b_N$,
so each bisection for the scalar normalization takes constant work.
With fixed arithmetic precision, generating the nodes costs $O(N)$
operations. The number of steps is $N asymp T/tau$, with
$tau=max_n tau_n$, and always $N⩽T/tau_min$ for $tau_min=min_n tau_n$.

== Temporal convergence

We use $N=8,16,32,64,128,256$ for each pair with $(m,alpha)$ equal to
$(8,0.8)$, $(16,0.8)$ and $(8,0.76)$. Let $E_N$ be the $L^2$ norm
of the difference of terminal velocities on the trial and reference
time grids in the same space. For the SAV we use its prescribed
value to compute the error
#unnum[$ D_N=abs(S_h^N-exp(-gamma T)). $]
Write $tau^([N])$ for the maximum step on the partition with
$N$ intervals. We compute the observed orders from
#unnum[$
 log(E_(N/2)/E_N)/log(tau^([N/2])/tau^([N])),quad
 log(D_(N/2)/D_N)/log(tau^([N/2])/tau^([N])).
$]
The reference study starts with $512,1024,2048$
steps and doubles the finest count if either of the last two successive
differences is at least $5%$ of the finest trial error. All six series
used $4096$ steps in the final reference. The last two changes were below
$4.79%$ and $1.21%$ of the corresponding finest trial error. This
comparison measures sensitivity to time refinement, without identifying
the reference with the exact Galerkin solution.

#let optional-order(x) = if x == "" [—] else { fixed(x) }
#let numerical-table(name, caption) = result-table(
  ([Pair], [$N$], [$tau$], [$E_N$], [Order], [$D_N$], [Order]),
  data(name).map(r => (
    r.pair, r.N, sci(r.tau), sci(r.velocity_error),
    optional-order(r.velocity_order), sci(r.sav_error), optional-order(r.sav_order),
  )),
  caption,
)

#numerical-table(
  "temporal",
  [Terminal velocity errors and SAV errors for $m=8$ and $alpha=0.8$.],
) <w-tab-temporal>

#numerical-table(
  "independent",
  [Terminal velocity errors and SAV errors for $m=16$ and $alpha=0.8$.],
) <w-tab-independent>

#numerical-table(
  "alternate",
  [Terminal velocity errors and SAV errors for $m=8$ and $alpha=0.76$.],
) <w-tab-alternate>

In @w-tab-temporal, @w-tab-independent and @w-tab-alternate, the finest
velocity orders range from $2.023$ to $2.027$, and the SAV orders from
$2.016$ to $2.023$. In the 36 computations,
#unnum[$
 max_n sqrt(t_n) ltwo(nabla u_h^n)<0.711,quad
 sum_n tau_n ltwo(nabla u_h^n)^2<1.836.
$]
No increase in $cal(H)_h^n$ was observed. The largest single-step
or accumulated residual in @w-joint, divided by the initial joint
energy, was below $1.02 dot.op 10^(-14)$.

== A fixed datum with no positive Sobolev regularity

Let $d_j=2^(-j)$ and $K_j=F(op("conv"){(d_j,0),(2d_j,0),(d_j,d_j)})$.
On $K_j$, denote the barycentric coordinates by
$lambda_1,lambda_2,lambda_3$ and set
#unnum[$
psi_j= lambda_1 lambda_2 lambda_3
  (lambda_1-lambda_2)(lambda_2-lambda_3)(lambda_3-lambda_1).
$]
Extend $psi_j$ by zero. Put $v_j=(partial_2 psi_j,-partial_1 psi_j)$,
let $u_(0,*)$ be the datum in @w-hat, and define
$
u_0=u_(0,*)+sum_(j=1)^infinity v_j/(j ltwo(v_1)).
$ <w-critical-data>
The triangles have disjoint interiors. Scaling preserves the $L^2$ norm of
$v_j$, so the series converges in $L^2$. Each stream function vanishes
on its edges, giving zero divergence and weak normal trace for its
extended curl. For large $j$ the background vanishes on $K_j$. For
$0<r<1/2$, the squared fractional seminorm on $K_j$ of the $j$th
normalized velocity term equals $c_r d_j^(-2r)/j^2$ by similarity,
with $c_r>0$ since the reference curl is nonconstant. The sum diverges
for every $0<r<1/2$, and the inclusions of the Sobolev spaces exclude
all larger positive orders as well.

For $m=2^k$ with $k⩾3$, each resolved support $K_j$ for $j⩽k$ is a union of
mesh triangles. In parameter coordinates, each omitted support
for $j>k$ lies in $xi⩾0$, $eta⩾0$, $xi+eta⩽2d_j⩽1/m$.
This is the corner triangle. On that element a Taylor–Hood or MINI
velocity test is polynomial of degree at most three. Integration by
parts moves the derivative from $psi_j$ onto the test, so the moment
is an integral of $psi_j$ times a polynomial of degree at most two.
The barycentric permutations preserve area and act on $psi_j$ by
their sign. The integral therefore pairs $psi_j$ with the alternating
part of the test polynomial. This alternating part vanishes, since
it is divisible by the product of the three distinct linear
differences of barycentric coordinates. Thus the discrete load
from the omitted terms vanishes exactly and the resolved terms
give the $L^2$ projection of the fixed datum @w-critical-data.

We use $m=8,16,32$, $N=64,128,256$ and $alpha=0.8$ for each pair.
Degree twelve quadrature integrates the squared $L^2$ norm of the
truncated initial velocity and the initial loads. Integrating the
polynomial on the reference triangle gives
#unnum[$
 integral_(r,s>0, r+s<1) r^a s^b dif r dif s=(a! b!)/((a+b+2)!),
 quad ltwo(v_1)^2=83/3908520 .
$]
After one step of iterative refinement the largest initial divergence
residual in coefficient coordinates was below $1.13 times 10^(-16)$.
The largest absolute moment of $v_(k+1)$ against vector monomials of
degree at most three in scaled corner coordinates was below
$3.45 times 10^(-20)$.

For fixed $m$ let $A_N$ be the $L^2$ norm of the difference between
the terminal velocities on the $N$- and $N/2$-step grids and let
$A_(N,1)$ be the $L^2$ norm of the gradient of the same difference.
@w-tab-critical-time uses $A_128/A_256$ and the corresponding
step-size ratio to compute the observed velocity order.
The resulting orders range from $1.97976$ to $1.97978$ for the
velocity differences, from $1.97947$ to $1.97950$ for the
gradient differences and from $2.0208$ to $2.0232$ for the SAV.

#result-table(
  ([Pair], [$m$], [$A_256$], [Order], [$A_(256,1)$], [Order], [$D_256$], [Order]),
  data("critical_temporal").filter(r => r.N == "256").map(r => (
    r.pair, r.m, sci(r.velocity_change), optional-order(r.velocity_change_order),
    sci(r.nodal_gradient_change), optional-order(r.nodal_gradient_order),
    sci(r.sav_error), optional-order(r.sav_order),
  )),
  [Successive time differences and SAV errors for
   @w-critical-data at $N=256$.],
) <w-tab-critical-time>

For the spatial comparison, write $B_m^N$ for the terminal velocity
on the $m$-mesh minus the one on the $2m$-mesh, both with
$N$ time steps. We evaluate these differences in the continuous
cubic space on the finest mesh, which represents both velocities
exactly. The ratios in @w-tab-critical-space give the order of the
successive differences. We compute this order and the relative change
under time refinement from
#unnum[$
 log_2 (ltwo(B_8^N))/(ltwo(B_16^N)), quad
 (ltwo(B_m^256-B_m^128))/(ltwo(B_m^256)),
$]
respectively. The latter was below $1.125 times 10^(-3)$ in all four
comparisons.

#let critical-space = data("critical_spatial").filter(r => r.N == "256")
#result-table(
  ([Pair], [$norm(B_8^256)$], [$norm(B_16^256)$], [Order]),
  ("TH", "MINI").map(pair => {
    let items = critical-space.filter(r => r.pair == pair)
    (pair, ..items.map(r => sci(r.velocity_difference)),
        optional-order(items.last().spatial_difference_order))
  }),
  [Successive space differences for @w-critical-data at $N=256$.],
) <w-tab-critical-space>

To examine @w-midpoint-gradient for $m=8$, we subdivide each time
interval into $d=8$ and $16$ equal parts in two separate computations.
Denote the resulting velocities at $t_(n-1/2)$ by $U_(n,d)$.
For $w_n=abs((t_(n-1),t_n] inter (1/8,1])$, put
#unnum[$
  cal(G)_N^2&=sum_(n=1)^N w_n ltwo(nabla (Q_n-U_(n,16)))^2,\
  cal(R)_N^2&=sum_(n=1)^N w_n ltwo(nabla (U_(n,16)-U_(n,8)))^2.
$]
Thus $cal(R)_N$ measures the change in the reference solution in the same
norm as the stage error. The orders in @w-tab-critical-midpoint use
the maximum time steps of the original partitions. The ratio
$cal(R)_N/cal(G)_N$ is below $1.34%$ for all six comparisons.

#result-table(
  ([Pair], [$N$], [$cal(G)_N$], [Order], [$cal(R)_N$]),
  data("critical_midpoint").map(r => (
    r.pair, r.N, sci(r.gradient_error), optional-order(r.gradient_order),
    sci(r.reference_change),
  )),
  [Midpoint gradient errors and changes under reference
   refinement for @w-critical-data.],
) <w-tab-critical-midpoint>

== Length of the prediction interval

We repeat the time refinement of @w-tab-critical-time with a shorter
initial interval. To use the Oseen prediction on an asymptotic
fraction $1/16$ of the steps we set
#unnum[$ t_*=T(1/16)^kappa=2^(-20)T,quad alpha=0.8 . $]
For $N=64,128,256$ this gives $J=2,5,13$, respectively.
At $N=64$ even the first step ends after $t_*$, so the prediction
is used on just the two prescribed starting steps.
In particular, at $N=256$ the last $243$ steps use the usual
extrapolated CN–SAV method. In @w-tab-critical-short the orders of
the velocities and their gradients are $1.979$ to three decimal places,
and the orders of the SAV errors range from $2.020$ to $2.023$.
The value of $t_*$ remains fixed under refinement. The constant in
@w-conv can depend on this value.

#result-table(
  ([Pair], [$m$], [$A_256$], [Order], [$A_(256,1)$], [Order], [$D_256$], [Order]),
  data("critical_short_layer").filter(r => r.N == "256").map(r => (
    r.pair, r.m, sci(r.velocity_change), optional-order(r.velocity_change_order),
    sci(r.nodal_gradient_change), optional-order(r.nodal_gradient_order),
    sci(r.sav_error), optional-order(r.sav_order),
  )),
  [Successive time differences and SAV errors for @w-critical-data
   with $t_*=2^(-20) T$ and $N=256$.],
) <w-tab-critical-short>

== Verification of the discrete estimates <w-verification>

We compare the elimination formulas with a direct solution of the
coupled equations for velocity, pressure and SAV. An independent
mixed $"RT"^1$ solve checks the stream function projection.
On a convex hexagon divided into six triangles we test the Oseen
orthogonality, the scalar feedback in @sav-damping and the
combined identity @w-inverse. Larger initial velocities give
both signs of $1-x_i/2$ in the scalar recurrence. We also check
the comparison with a fixed test field in @sav-discrete-small
and the cancellation in @sav-late-error. For $p=1.25$ we
evaluate the interpolation integrals in the logarithmic variable
by solving the elliptic problems in @w-interpolation.
This permits a direct check of @w-high-test on both sides
of the switch.

The Lean 4 proof of @w-conv uses the positive stiffness
operator $-A_h$. A single collection of classical inputs specifies
the stationary Dirichlet and Stokes results, the Sobolev,
interpolation and scalar product inequalities, the local finite
element approximations and the continuous solution theory for
fixed solenoidal $L^2$ data. The exact statements and sources
are listed in the accompanying proof map and input list.
A separate verification reduces this collection to $H^2$
membership of the weak Dirichlet solution and stationary Stokes
velocity on a convex polygon, and the inhomogeneous fractional
Leibniz inequality for scalar Schwartz functions. In particular,
the separate verification constructs the continuous solution
and its positive-time derivatives by a Galerkin limit.

For both element pairs the proof identifies the physical mixed
spaces and the divergence-free $"RT"^1$ projection.
It derives both mixed Ritz estimates with pressure, the
piecewise fractional estimate and the projected product bounds.
The geometric version proves uniform inf–sup stability for MINI
and for Taylor–Hood on triangulations with at least three
cells. This count holds on every sufficiently fine mesh.
The Galerkin equation gives the integral averages, the weighted
bounds for every derivative order and a common interval of
initial smallness. The proof of @w-space-operator integrates
by parts on the two halves of the time interval. The nonlinear
integral estimate closes for each fixed $T>0$.

On the original graded nodes the proof determines the switch,
verifies the two starting steps and both stage weights, and
derives the linear elimination and joint energy identities.
The consistency and continuation arguments give the total error
and the nodal and midpoint gradient estimates with a step
threshold independent of $h$. In @sav-unpredicted the two
mixed schemes use the same fixed datum and refining sequence.
The lower bound on a positive-time interval holds for every
solution of the unpredicted equations along the selected subsequence.

For the examples, Lean verifies the packet seminorms and
polynomial moments, the projection of @w-critical-data,
stability of the fitted meshes, the switching indices and
the reference subdivisions. It relates the assembled equations
to the measured errors in exact arithmetic. The numerical tables
and floating-point residuals are separate computational checks.

= Conclusion

For initial data in $solL$ we have obtained a second-order temporal
error estimate at positive times for a linear CN–SAV finite element
method. The Oseen prediction makes the initial convective work
proportional to the deviation of the SAV coefficient from one.
The resulting term provides additional damping in the scalar
error equation. After the initial interval the usual extrapolated
CN–SAV method applies, and the common convection term cancels in
the joint error estimate.
