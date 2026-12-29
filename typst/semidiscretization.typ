#import "shared.typ": solL, solV, ltwo, unnum

= Spatial semi-discretization by the finite element method <w-sec-space>

We denote by $W^(s,p) (Omega)$ the usual Sobolev spaces and write
$H^s (Omega)=W^(s,2) (Omega)$. We use the same notation for norms of
scalar, vector and matrix valued functions. The inner product in
$L^2 (Omega)$ is denoted by $(dot.op,dot.op)$. We write
#unnum[$ L_0^2 (Omega)={q in L^2 (Omega) : integral_Omega q dif x=0}. $]
Throughout this paper $C$ denotes a positive constant which may
differ at different occurrences and is independent of $h$ and the
time steps.

== Weak solution

Let $P_X$ denote the $L^2$-orthogonal projection onto $solL$.
For any $v in L^2 (Omega)^2$ the Helmholtz decomposition gives
$
  v=P_X v+nabla phi, quad phi in H^1 (Omega) inter L_0^2 (Omega).
$ <w-helmholtz>
In fact, $phi$ is determined by
#unnum[$ (nabla phi,nabla chi)=(v,nabla chi) quad forall chi in H^1 (Omega). $]
Consequently $P_X nabla phi=0$. We denote the Stokes operator by
#unnum[$ A=P_X Delta, quad D(A)=solV inter H^2 (Omega)^2. $]
The operator is self-adjoint and negative definite in $solL$.
Its extension to $solV$ satisfies
#unnum[$ ⟨A v,w⟩=-(nabla v,nabla w) quad forall v,w in solV. $]
At positive times the velocity belongs to $D(A)$
(Lemma 3.2 of Li, Ma and Ueda @LMU2022). Applying $P_X$ to the
momentum equation in @w-pde for $t>0$ yields
$
  partial_t u-A u=-P_X (u dot.op nabla u), quad u(0)=u_0.
$ <w-abstract>

We record a solenoidal approximation that will also be used for
the discrete projection. Translate the origin so that
$B(0,2a) subset Omega$ for some $a>0$. For $0<d<1/2$ set
#unnum[$
 cal(J)_d w=rho.alt_(a d) ∗ w_d,quad w_d (x)=w(x/(1-d)),
$]
where $rho.alt_(a d)$ is a standard mollifier supported in $B(0,a d)$.
If $g in solL$, its zero extension $tilde(g)$ is divergence-free
in $RR^2$ by the normal trace condition in @w-solenoidal.
Dilation and convolution preserve this condition. Convexity gives
#unnum[$ (1-d)overline(Omega)+overline(B)(0,a d) subset Omega . $]
Thus $cal(J)_d tilde(g)$ is smooth, solenoidal and compactly supported
in $Omega$. It converges to $g$ in $L^2(Omega)$ by continuity of
dilations and translations in $L^2(RR^2)$.

== Finite element approximation

Let $cal(T)_h$ be a shape-regular and quasi-uniform triangulation of
$Omega$, with $h=max_(K in cal(T)_h) "diam" K$.
Let $P_j (K)$ denote the polynomials of total degree at most $j$
on $K$. We use the Raviart–Thomas finite element spaces
#unnum[$
  "RT"^1 (cal(T)_h)
   &={v_h in H("div",Omega) : v_h|_K in P_1 (K)^2+x P_1 (K)
          quad forall K in cal(T)_h}, \
  "RT"_0^1 (cal(T)_h)
   &={v_h in "RT"^1 (cal(T)_h) :
          nabla dot.op v_h=0, quad v_h dot.op nu|_(partial Omega)=0}.
$]
The $L^2$-orthogonal projection $P_h^"RT"$ onto the latter space is
defined by
$
  (v-P_h^"RT" v,chi_h)=0 quad forall chi_h in "RT"_0^1 (cal(T)_h).
$ <w-rt-proj>

Let $(V_h,Q_h)$ be the Taylor–Hood or Stokes–MINI finite element
pair. The pressure space consists of continuous piecewise linear
functions with zero mean. The velocities are continuous piecewise
quadratic functions for the Taylor–Hood element and continuous
piecewise linear functions enriched with element bubbles for the
Stokes–MINI element, with zero trace in both cases. We use the
uniform inf–sup condition @BoffiBrezziFortin2013 @John2016
#unnum[$
  inf_(0!=q_h in Q_h) sup_(0!=v_h in V_h)
   ((nabla dot.op v_h,q_h))/(ltwo(nabla v_h)ltwo(q_h))⩾c>0.
$]
The discrete divergence-free space and the $L^2$-orthogonal
projection onto this space are defined by
$
  X_h&={v_h in V_h : (nabla dot.op v_h,q_h)=0 quad forall q_h in Q_h}, \
  (v-P_(X_h) v,w_h)&=0 quad forall w_h in X_h.
$ <w-proj>
Both $P_(X_h)$ and $P_h^"RT"$ are defined on $L^2 (Omega)^2$.

Following Section 2.2 of Li et al. @LiRaoZhangZhou2025,
we find $(u_h,p_h) in V_h times Q_h$ such that
$
  cases(
    (partial_t u_h,v_h)+(P_h^"RT" u_h dot.op nabla u_h,v_h)
      +(nabla u_h,nabla v_h)-(p_h,nabla dot.op v_h)=0\,,
    (nabla dot.op u_h,q_h)=0,
  )
$ <w-mixed-semi>
for all $(v_h,q_h) in V_h times Q_h$, with $u_h (0)=P_(X_h)u_0$.
Define the discrete Stokes operator and the bilinear operator on
$X_h$ by
$
  (A_h v_h,w_h)&=-(nabla v_h,nabla w_h), \
  B_h (v_h,w_h)&=P_(X_h) (P_h^"RT" v_h dot.op nabla w_h).
$ <w-operators>
Restricting the first equation of @w-mixed-semi to $X_h$ gives
$
  partial_t u_h-A_h u_h=-B_h (u_h,u_h), quad u_h (0)=P_(X_h) u_0.
$ <w-semi>
The normal component of $P_h^"RT" v_h$ is continuous across element
interfaces and vanishes on $partial Omega$. Since its divergence
is zero, integration by parts on each triangle gives
#unnum[$
  (B_h (v_h,w_h),z_h)=-(B_h (v_h,z_h),w_h)
     quad forall v_h,w_h,z_h in X_h.
$]
Testing @w-semi with $u_h$ and integrating in time, we obtain
$
  ltwo(u_h (t))^2+2 integral_0^t ltwo(nabla u_h (s))^2 dif s
    =ltwo(P_(X_h) u_0)^2⩽ltwo(u_0)^2.
$ <w-semi-energy>
This estimate and local uniqueness for the finite-dimensional
system imply that the semidiscrete solution exists on $[0,T]$.
