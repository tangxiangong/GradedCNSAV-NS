#import "shared.typ": proposition, lemma, proof, unnum, solL, ltwo, lp

= The fully discrete Crank–Nicolson SAV method <w-sec-method>

In this section we introduce the time discretization and prove the
error estimates. We use a linear Oseen problem to predict the transported
velocity near the initial time. The predicted value is used only in
evaluating the convection term. The velocity and the scalar auxiliary
variable are advanced together by the same two equations at every step.

== The SAV scheme

Let $0=t_0<t_1<dots<t_N=T$, with $N⩾3$, and denote
#unnum[$
  tau_(n+1)=t_(n+1)-t_n, quad tau=max_(0⩽n⩽N-1)tau_(n+1).
$]
We use the graded temporal mesh of Eq. (3.47) of Li et al. @LiRaoZhangZhou2025,
with $3/4<alpha<1$,
$
  tau_1=tau^(1/(1-alpha)), quad
  tau_(n+1)∼(t_n/T)^alpha tau, quad 1⩽n⩽N-1.
$ <w-grid>
The notation $a∼b$ means that the ratio of the two positive quantities
is bounded from above and below by positive constants independent of
$h$ and $tau$. We collect the properties of @w-grid used in the proof.
First, for $n⩾1$,
#unnum[$
  tau_(n+1)/t_n ⩽ C tau t_n^(alpha-1) ⩽ C tau tau_1^(alpha-1)=C.
$]
Consequently $t_(n+1)∼t_n$ for $n⩾1$. By @w-grid,
$
  tau_(n+1)&∼ t_(n+1)^alpha tau && quad (0⩽n⩽N-1),\
  tau_(n+1)&∼ tau_n && quad (1⩽n⩽N-1),\
  t_(n+1)&∼ t_(n-1) && quad (2⩽n⩽N-1).
$ <w-ratios>
In the following estimates we use a uniform lower bound
#unnum[$ q_* = inf_(2⩽n⩽N-1) t_n/t_(n+1)>0, $]
where the infimum is over the family of partitions. In particular,
the number of time steps satisfies
#unnum[$
  T⩽N tau⩽C sum_(n=0)^(N-1) tau_(n+1)(t_(n+1)/T)^(-alpha)
   ⩽ C integral_0^T (t/T)^(-alpha) dif t=(C T)/(1-alpha).
$]
The same properties hold if the first equality of @w-grid is
replaced by equivalence up to constant factors.

Fix an initial interval $[0,t_*]$, with $0<t_*<T$ independent of
the temporal and spatial mesh sizes, and let
#unnum[$
 J=max({2} union {i:t_i⩽t_*}), quad r_i=tau_i/t_i, quad l_i=r_i^2.
$]
The endpoint $t_*$ is prescribed before the computation. The shorter
interval used below in the proof of the regularity estimates need
not be known in order to implement the method.
The first two steps are backward Euler steps. In the initial interval
we use a time-dependent weight for the velocity. We use the standard
Crank–Nicolson average for the scalar from the third step onwards.
More precisely, set
$
 theta_i&=cases(1 & quad i=1\,2\,,
    t_i/(t_i+t_(i-1)) & quad 3⩽i⩽J\,,
    1/2 & quad J<i⩽N\,)
 & quad ϑ_i&=cases(1 & quad i=1\,2\,,
    1/2 & quad i⩾3\,)\
 v^(i,*)&=theta_i v^i+(1-theta_i)v^(i-1),
 & quad D_tau v^i&=(v^i-v^(i-1))/tau_i .
$ <w-theta>
In the following, $t_(i-1/2)$ denotes the midpoint of the interval
$[t_(i-1),t_i]$. For $3⩽i⩽J$, we have
#unnum[$ theta_i-1/2=tau_i/(2(t_i+t_(i-1))), quad
 2t_(i-1/2)v^(i,*)=t_i v^i+t_(i-1)v^(i-1). $]
The first identity will be used in estimating the consistency error.
The second gives a difference of time-weighted nodal energies when
the velocity error equation is tested with the weighted velocity.

We retain the exponential scalar auxiliary variable (SAV)
of Li, Shen and Liu @LLS2022,
#unnum[$ S(t)=e^(-gamma t), quad gamma=1/T. $]
By the skew symmetry of the convection term, the semidiscrete
velocity and the scalar satisfy
$
 partial_t u_h-A_h u_h&=-e^(gamma t)S(t)B_h (u_h,u_h),\
 partial_t S+gamma S&=e^(gamma t)(B_h (u_h,u_h),u_h),\
 u_h (0)&=P_(X_h) u_0, quad S(0)=1.
$ <sav-continuous>

Let $u_h^0=P_(X_h) u_0$ and $S_h^0=1$. To define the predictor on the
interval $[t_n,t_(n+1)]$, write
#unnum[$
 c_(n+1)=theta_(n+1) tau_(n+1), quad
 d_(n+1)=ϑ_(n+1) tau_(n+1), quad R_(n+1)=(I-c_(n+1)A_h)^(-1).
$]
As in the extrapolation of Eq. (3.51) of Li et al. @LiRaoZhangZhou2025,
we use the given value on the first interval. With two backward Euler
starting steps @Rannacher1984, the convecting velocity is obtained from
$
 Y_(n+1)=cases(u_h^n & quad n=0\,1\,,
 u_h^n+tau_(n+1)/(2 tau_n)(u_h^n-u_h^(n-1)) & quad 2⩽n⩽N-1.)
$ <w-predict>
For $n+1⩽J$, compute $P_(n+1) in X_h$ by solving the linear
Oseen problem
$
 (I-c_(n+1) A_h)P_(n+1)+c_(n+1)B_h (Y_(n+1),P_(n+1))=u_h^n.
$ <w-prediction-stages>
For $n+1>J$, let $P_(n+1)=Y_(n+1)$. Thus on the remaining time
intervals both velocities in the convection term are extrapolated
to the midpoint. Set
#unnum[$
 G_(n+1)&=B_h (Y_(n+1),P_(n+1)),& Q_(n+1)&=u_h^(n+1,*),\
 Sigma_(n+1)&=ϑ_(n+1)S_h^(n+1)+(1-ϑ_(n+1))S_h^n,&
 beta_(n+1)&=cases(e^(gamma t_(n+1)) & quad n=0\,1\,,
   e^(gamma t_(n+1/2)) & quad n⩾2.)
$]
For $n=0,dots,N-1$, determine $(u_h^(n+1),S_h^(n+1))$
in $X_h times RR$ by the coupled linear equations
$
 D_tau u_h^(n+1)-A_h Q_(n+1)&=-beta_(n+1) Sigma_(n+1)G_(n+1),\
 D_tau S_h^(n+1)+gamma Sigma_(n+1)&=beta_(n+1)(G_(n+1),Q_(n+1)).
$ <w-step>
Both factors in $G_(n+1)$ are known when @w-step is solved.
In particular, @w-prediction-stages does not advance the scalar.
For $n+1>J$ we recover the extrapolated Crank–Nicolson SAV method.

#proposition[
  For arbitrary positive time steps, @w-step admits a unique solution.
  The discrete energy
  #unnum[$ cal(H)_h^n=ltwo(u_h^n)^2+abs(S_h^n)^2 $]
  satisfies
  $
    &cal(H)_h^(n+1)-cal(H)_h^n
       +(2theta_(n+1)-1)ltwo(u_h^(n+1)-u_h^n)^2\
    &quad+(2ϑ_(n+1)-1)abs(S_h^(n+1)-S_h^n)^2\
    &quad+2tau_(n+1)(ltwo(nabla Q_(n+1))^2+gamma abs(Sigma_(n+1))^2)=0.
  $ <w-joint>
] <w-energy>
#proof[
  By @w-operators, the inner product of the left-hand side of
  @w-prediction-stages with $P_(n+1)$ is
  #unnum[$ ltwo(P_(n+1))^2+c_(n+1)ltwo(nabla P_(n+1))^2. $]
  This proves unique solvability of the prediction problem in $X_h$.
  We test the velocity equation with $2tau_(n+1)Q_(n+1)$ and multiply
  the scalar equation by $2tau_(n+1)Sigma_(n+1)$. The two right-hand
  sides are
  #unnum[$
   -2tau_(n+1)beta_(n+1)Sigma_(n+1)(G_(n+1),Q_(n+1))
   quad "and" quad 2tau_(n+1)beta_(n+1)Sigma_(n+1)(G_(n+1),Q_(n+1)),
  $]
  respectively. Adding and applying the identity
  $
    2(a-b,theta a+(1-theta)b)=norm(a)^2-norm(b)^2+(2theta-1)norm(a-b)^2
  $ <w-polarization>
  with the two respective weights proves @w-joint. In particular,
  $
    ltwo(u_h^m)^2+abs(S_h^m)^2+
     2 sum_(i=1)^m tau_i (ltwo(nabla Q_i)^2+gamma abs(Sigma_i)^2)
     ⩽ltwo(u_0)^2+1.
  $ <sav-stability>

  For solvability, let $i=n+1$ and introduce the two Stokes responses
  #unnum[$ a_i=R_i u_h^(i-1),quad w_i=R_i G_i . $]
  Multiplying the momentum and scalar equations in @w-step
  by $c_i$ and $d_i$, respectively, gives
  #unnum[$
    Q_i=a_i-c_i beta_i Sigma_i w_i,quad
    (1+gamma d_i) Sigma_i=S_h^(i-1)+d_i beta_i (G_i,Q_i).
  $]
  Eliminating $Q_i$ yields
  $
    Sigma_i=(S_h^(i-1)+d_i beta_i (G_i,a_i))/
              (1+gamma d_i+c_i d_i beta_i^2 (G_i,w_i)) .
  $ <w-schur>
  The denominator is positive since
  #unnum[$ (G_i,w_i)=ltwo(w_i)^2+c_i ltwo(nabla w_i)^2⩾0 . $]
  Both averaging weights are positive. Thus $Q_i$ and $Sigma_i$
  determine the endpoint values uniquely.

]

On the initial interval there is no need to solve for $a_i$
separately. In fact, for $i=n+1⩽J$, @w-prediction-stages and skew
symmetry give
$
 a_i=P_i+c_i w_i, quad (G_i,P_i)=0.
$ <sav-orthogonal>
Consequently @w-schur reduces to
$
 Sigma_i&=(S_h^(i-1)+c_i d_i beta_i (G_i,w_i))/
    (1+gamma d_i+c_i d_i beta_i^2(G_i,w_i)),\
 Q_i&=P_i+c_i (1-beta_i Sigma_i)w_i.
$ <sav-oseen-elimination>
Thus one Oseen solve and one Stokes solve suffice on each of the
first $J$ intervals. For $i>J$ we solve two Stokes problems with the
same matrix. Over the whole partition this amounts to $2N$
linear solves and one application of @w-rt-proj per step.
#lemma[
  On a partition satisfying @w-grid, the scalar error and
  the error in the convection coefficient satisfy
  $
    abs(S_h^i-S(t_i))+abs(beta_i Sigma_i-1) ⩽ C tau_i^2, quad 1⩽i⩽J.
  $ <sav-early-rate>
  The constant is independent of the ratio of the mesh sizes.
] <sav-scalar>
#proof[
  Let
  #unnum[$
    s_i&=ϑ_i S(t_i)+(1-ϑ_i)S(t_(i-1)),& sigma^i&=S_h^i-S(t_i),\
    epsilon_i&=beta_i s_i-1,& delta_i&=(S(t_i)-S(t_(i-1)))/tau_i+gamma s_i.
  $]
  Taylor's formula at the right endpoint for $i=1,2$ and at the
  midpoint for $i⩾3$ gives
  $
    epsilon_i&=0, quad abs(delta_i)⩽C tau_i && quad (i=1,2),\
    abs(epsilon_i)+abs(delta_i)&⩽C tau_i^2 && quad (i⩾3).
  $ <sav-consistency>
  Put $sigma^(i,*)=ϑ_i sigma^i+(1-ϑ_i)sigma^(i-1)$.
  The crucial consequence of @sav-orthogonal and @sav-oseen-elimination is
  #unnum[$ (G_i,Q_i)=-c_i (G_i,w_i)(beta_i Sigma_i-1). $]
  Subtracting the equation for the exact samples from the scalar
  equation in @w-step gives
  $
    D_tau sigma^i+(gamma+lambda_i)sigma^(i,*)
        =-delta_i-lambda_i beta_i^(-1)epsilon_i, quad
    lambda_i=c_i beta_i^2(G_i,w_i)⩾0.
  $ <sav-damping>
  To bound $tau_i lambda_i$, we use the inner product induced by
  $I-c_i A_h$. By @sav-orthogonal the two summands of $a_i$ are
  orthogonal in this inner product. Hence
  #unnum[$
    c_i^2(G_i,w_i)
    &=(u_h^(i-1),a_i)-ltwo(P_i)^2-c_i ltwo(nabla P_i)^2\
    &⩽ltwo(u_h^(i-1))^2⩽ltwo(u_0)^2+1 .
  $]
  In particular $x_i=tau_i (gamma+lambda_i)$ is bounded uniformly
  in $h$ and $i$, since $tau_i/c_i⩽2$.

  Solving @sav-damping for $sigma^i$ gives
  #unnum[$
    abs(sigma^i)⩽rho_i abs(sigma^(i-1))+tau_i abs(delta_i)
        +x_i/(1+ϑ_i x_i) abs(epsilon_i),quad
    rho_i=abs(1-(1-ϑ_i)x_i)/(1+ϑ_i x_i).
  $]
  If $1-(1-ϑ_i)x_i⩾0$, the last coefficient equals $1-rho_i$.
  Otherwise $ϑ_i=1/2$ and it equals $x_i (1-rho_i)/2$.
  Thus $0⩽rho_i⩽1$ and
  #unnum[$
   abs(sigma^i)⩽max{abs(sigma^(i-1)),C abs(epsilon_i)}+tau_i abs(delta_i).
  $]
  Since $sigma^0=0$, iteration and @sav-consistency and @w-ratios yield
  #unnum[$
   abs(sigma^i) ⩽ C(max_(1⩽j⩽i) tau_j^2+sum_(j=3)^i tau_j^3) ⩽ C tau_i^2 .
  $]
  The maximum includes both starting defects when $i⩾2$, since
  $tau_j abs(delta_j)⩽C tau_j^2$ for $j=1,2$. The bound
  $max_(j⩽i)tau_j⩽C tau_i$ follows from $tau_j∼tau t_j^alpha$.
  Finally, $beta_i Sigma_i-1=beta_i sigma^(i,*)+epsilon_i$.
  This proves @sav-early-rate.
]

For later use we eliminate $P_i$ in the convective term. With
$chi_i=beta_i Sigma_i-1$, the second
equation of @sav-oseen-elimination gives
#unnum[$ (1+chi_i)P_i=Q_i+chi_i a_i . $]
Therefore the numerical velocity satisfies
$
 D_tau u_h^i-A_h Q_i+B_h (Y_i,Q_i)=-chi_i B_h (Y_i,a_i), quad 1⩽i⩽J .
$ <sav-velocity>
In this form the transported velocity in the principal convection
term is precisely the test velocity in the energy estimate.

== The role of the prediction at the first step

We give a reason for treating the transported velocity differently
near the initial time. The energy identity alone allows a loss of
order one in the scalar at the first step. Such a loss can persist
on the whole time interval.

#proposition[
  Consider @w-step with $P_i=Y_i$ and $theta_i=ϑ_i$ for every $i$,
  including the two backward Euler steps. There exist a fixed
  $u_0 in solL$ and a sequence of spatial and temporal meshes
  with $h,tau arrow.r 0$ for which
  #unnum[$ max_(1⩽i⩽N)abs(S_h^i)⩽1/2 e^(-gamma T). $]
  There is also a closed interval $[s,t] subset (0,T)$ on which
  #unnum[$ max_(s⩽ t_i ⩽t) ltwo(u_h^i-u(t_i)) ↛ 0 . $]
] <sav-unpredicted>
#proof[
  For $v in solL$ and a smooth solenoidal test function $phi$ of
  compact support in $Omega$, write
  #unnum[$ b(v,v,phi)=-integral_Omega (v dot.op nabla phi) dot.op v dif x. $]
  First choose smooth solenoidal vector fields $v$ and $phi$ of
  compact support in the unit disk such that $b(v,v,phi)>0$,
  where the integral is taken over the disk. For example, let
  $v=(partial_2 psi,-partial_1 psi)$, with $psi$ a smooth cutoff
  of $x_1^2 x_2$ equal to this polynomial on the concentric disk
  of radius $1/2$. There the curl of $v dot.op nabla v$ is
  $4x_1 x_2$. Take $phi=(partial_2 zeta,-partial_1 zeta)$ with
  a nonzero nonnegative smooth $zeta$ supported in the first
  quadrant of this smaller disk.

  Choose disjoint disks $B(x_j,r_j) subset Omega$ with
  $r_j=c 2^(-j^2)$, $j⩾1$. This is possible by placing their diameters
  along a segment in $Omega$ and choosing $c$ small enough. Put
  #unnum[$
    u_0(x)=a sum_(j=1)^infinity (2^(-j))/r_j v((x-x_j)/r_j),quad
    phi_j (x)=phi((x-x_j)/r_j).
  $]
  The series converges in $solL$. Choose $a>0$ such that
  $ltwo(u_0)<e^(-gamma T)/4$. The gradients of the $phi_j$ are
  bounded in $L^2 (Omega)$, whereas
  #unnum[$
    b(u_0,u_0,phi_j)=a^2 4^(-j)r_j^(-1)b(v,v,phi) arrow.r infinity .
  $]

  Fix the temporal partition and set $k=tau_1$. For each fixed
  smooth solenoidal test function $z$ of compact support we have
  $
    (G_1,P_(X_h) z) arrow.r b(u_0,u_0,z) quad (h arrow.r 0).
  $ <sav-weak-limit>
  Indeed, $P_(X_h) u_0$ and $P_h^"RT" P_(X_h) u_0$ converge to $u_0$
  in $L^2 (Omega)$ by density and the projection estimates of Section 2.
  By @w-ritz and the inverse inequality,
  $ltwo(nabla (P_(X_h)z-z))⩽C_z h$. Subtracting the piecewise linear
  interpolant of $z$ and applying the inverse inequality once more
  gives $lp(nabla P_(X_h) z,infinity)⩽C_z$. After integration by parts,
  the tensor product of the velocities converges in $L^1 (Omega)$
  and the gradients of the tests converge weakly star in
  $L^infinity (Omega)$. This proves @sav-weak-limit.

  Let $D_h=(G_1,R_1 G_1)$. By Cauchy–Schwarz in the inner product
  induced by $I-k A_h$,
  #unnum[$
    abs((G_1,P_(X_h) phi_j))^2 ⩽
      D_h (ltwo(P_(X_h) phi_j)^2+k ltwo(nabla P_(X_h) phi_j)^2)
      ⩽ C(1+k)D_h .
  $]
  Here @w-space-stable makes $C$ independent of $j$.
  Taking the lower limit as $h arrow.r 0$ and then letting
  $j arrow.r infinity$ gives $D_h arrow.r infinity$ for every fixed
  $k>0$. By @w-schur, with $x_h=k beta_1 sqrt(D_h)$,
  #unnum[$
    abs(S_h^1) ⩽ (1+x_h ltwo(u_0))/(1+x_h^2) arrow.r 0.
  $]
  The first scalar jump in @w-joint now gives
  #unnum[$
    max_(1⩽i⩽N)abs(S_h^i)^2 ⩽ 1+ltwo(u_0)^2-abs(S_h^1-1)^2.
  $]
  For the $j$th partition of a refining family satisfying @w-grid,
  we can therefore choose $h_j⩽1/j$ small enough to obtain
  the stated scalar bound. This constructs a sequence with both
  mesh sizes tending to zero.

  Suppose the velocities converged uniformly at the nodes on every
  compact subinterval of $(0,T)$. Fix $z=phi_1$. By continuity
  of $u$ in $L^2 (Omega)$ at zero, there is a closed interval
  $[s,t] subset (0,T)$ on which $b(u(dot.op),u(dot.op),z)>0$.
  Sum the momentum equations tested with $tau_i P_(X_h) z$ over the
  steps contained in $[s,t]$. By @w-ratios and the assumed
  convergence on a slightly larger interval, $Y_i$ and $Q_i$ converge
  uniformly to $u(t_i)$ in $L^2 (Omega)$. The same holds for
  $P_h^"RT" Y_i$, since the $L^2$ projections converge uniformly on
  compact subsets of $solL$. The argument of @sav-weak-limit then
  gives uniform convergence of $(G_i,P_(X_h)z)$ to $b(u(t_i),u(t_i),z)$
  by compactness of the set of velocity values. In the diffusion
  term we can replace $P_(X_h)z$ by $z$ with an error of order $h$
  by @sav-stability, and integrate by parts. Thus the sum of the time
  difference and diffusion terms tends to
  #unnum[$
    (u(t)-u(s),z)-integral_s^t (u(r),Delta z) dif r
    =-integral_s^t b(u(r),u(r),z) dif r.
  $]
  On the other hand, $abs(beta_i Sigma_i)⩽1/2$ on these steps.
  The upper limit of the absolute value of the summed convection
  terms is at most half the positive integral on the right.
  This contradicts the momentum equation.
]

== Consistency of the velocity and scalar equations
