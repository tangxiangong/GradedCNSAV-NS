#import "shared.typ": lemma, proof, unnum, ltwo, lp, hnorm, dnorm, solL, solV

== Spatial estimates for the extrapolated load <w-sec-projection>

Let $(z,xi)$ be the solution of the continuous Stokes problem with
right-hand side $f$ and mean-zero pressure. On a convex polygon,
the regularity estimate of Kellogg and Osborn @KelloggOsborn1976 gives
#unnum[
  $
    hnorm(z,2)+hnorm(xi,1) ⩽ C ltwo(f).
  $
]
For $(z,pi) in solV times L_0^2(Omega)$, define the mixed Stokes
projection $(R_h (z,pi),pi_h^R) in V_h times Q_h$ by requiring the errors
#unnum[$
 e=z-R_h (z,pi), quad epsilon=pi-pi_h^R
$]
to satisfy
#unnum[$
  (nabla e,nabla v_h)-(epsilon,nabla dot.op v_h)&=0 &&quad forall v_h in V_h, \
  (nabla dot.op e,q_h)&=0 &&quad forall q_h in Q_h .
$]
In particular $R_h (z,pi) in X_h$. We write $Z_h z=R_h (z,0)$.

The inf–sup condition bounds the gradient and pressure errors by a
constant times the best approximation error in these norms. Taking
the zero approximant for $a=1$ and continuous piecewise linear
approximants for $a=2$ gives
#unnum[$
 ltwo(nabla e)+ltwo(epsilon)⩽C h^(a-1)(hnorm(z,a)+hnorm(pi,a-1)),
 quad a=1,2 ,
$]
whenever the norms on the right are finite. For the Stokes solution
$(w,zeta)$ with load $e$, take piecewise linear approximants
$(w_h,zeta_h) in V_h times Q_h$. By orthogonality and regularity,
#unnum[$
 ltwo(e)^2
 &=(nabla e,nabla(w-w_h))-(epsilon,nabla dot.op (w-w_h))
                     -(zeta-zeta_h,nabla dot.op e)\
 &⩽ C h(ltwo(nabla e)+ltwo(epsilon))(hnorm(w,2)+hnorm(zeta,1))\
 &⩽ C h(ltwo(nabla e)+ltwo(epsilon))ltwo(e).
$]
Consequently,
$
 ltwo(e)+h ltwo(nabla e)⩽ C h^a (hnorm(z,a)+hnorm(pi,a-1)),quad a=1,2 .
$ <w-mixed-ritz>
Since $P_(X_h) z-Z_h z=P_(X_h)(z-Z_h z)$, the inverse inequality and
@w-mixed-ritz with $pi=0$ give
$
 ltwo(z-P_(X_h) z)+h ltwo(nabla(z-P_(X_h) z))
 ⩽ C h^a hnorm(z,a),quad z in solV inter H^a (Omega)^2 .
$ <w-ritz>
The case $a=1$ gives
$
 ltwo(nabla P_(X_h) z)⩽ C ltwo(nabla z) quad (z in solV).
$ <w-space-stable>
For $z in D(A)$ and $pi in H^1(Omega) inter L_0^2(Omega)$,
testing with $v_h in X_h$ and using the inverse inequality gives
$
 A_h R_h (z,pi)&=P_(X_h)(Delta z-nabla pi),\
 ltwo(A_h P_(X_h) z)&⩽ltwo(A_h Z_h z)+C h^(-2)ltwo(P_(X_h) z-Z_h z)⩽C hnorm(z,2).
$ <w-proj-A>
By density and contractivity, $P_(X_h) z arrow.r z$ in $L^2(Omega)$ for
every $z in solL$.

#lemma[
  Let $p=1+r$ with $0<r<1/2$. For all $v_h,a,b in X_h$ and
  $f in H^r (Omega)^2$, the following estimates hold uniformly in $h$.
  $
    hnorm(v_h,p) &⩽ C dnorm(v_h,p), \
    dnorm(P_(X_h) f,r) &⩽ C hnorm(f,r).
  $ <w-frac-stability>
  $
    lp(P_h^"RT" a-a,q) ⩽ C h^(2/q)ltwo(nabla a), quad 2⩽q⩽infinity,
  $ <w-rt-estimate>
  $
    dnorm(B_h (a,b),-1)
      &⩽ lp(P_h^"RT" a,4)lp(b,4) \
      &⩽ C(ltwo(a)ltwo(nabla a)ltwo(b)ltwo(nabla b))^(1/2),
  $ <w-frac-minus>
  and
  $
    dnorm(B_h (a,b),r)
    &⩽ C (lp(a,infinity)+ltwo(nabla a))dnorm(b,p) \
    &⩽ C ltwo(a)^(1-1/p)dnorm(a,p)^(1/p)dnorm(b,p).
  $ <w-mixed>
] <w-frac>

#proof[
  For $v_h in X_h$, let $(z,xi)$ be the continuous Stokes solution
  with load $-A_h v_h$. Then $R_h (z,xi)=v_h$ by @w-proj-A.
  Regularity and @w-mixed-ritz give
  $
   hnorm(z,2)+hnorm(xi,1)&⩽ C ltwo(A_h v_h),\
   ltwo(z-v_h)+h ltwo(nabla(z-v_h))
    &⩽ C h^2 ltwo(A_h v_h)⩽ C h ltwo(nabla v_h).
  $ <w-lift>
  The last inequality follows by testing the definition of $A_h$
  with $A_h v_h$ and using the inverse inequality. In particular,
  $hnorm(z,1)⩽ C ltwo(nabla v_h)$. Interpolating the two bounds
  for the linear map $v_h ↦ z$ gives
  #unnum[$ hnorm(z,p)⩽ C dnorm(v_h,p) . $]

  To estimate the difference, recall that for a piecewise $H^1$
  function $g$ and $0<r<1/2$,
  $
    hnorm(g,r)^2 ⩽ C sum_(K in cal(T)_h)
    (h^(-2r) norm(g)_(L^2(K))^2+h^(2-2r)norm(nabla g)_(L^2(K))^2).
  $ <w-broken>
  Indeed, on the reference triangle zero extension is bounded in
  $H^r$ (Lemma 3.32 and Theorem 3.33 of McLean @McLean2000). Scaling the extension
  bound by the affine element map gives the two terms displayed
  above. In the double integral for the fractional seminorm at most
  two element extensions contribute at each pair of points. This
  proves @w-broken, and for piecewise polynomials of fixed degree
  it gives the inverse bound
  #unnum[$ hnorm(g,r)⩽ C h^(-r)ltwo(g) . $]
  Let $I_h z$ be the continuous piecewise linear interpolant. Since
  $D^2 I_h z=0$ on each element, the inverse inequality and @w-lift imply
  #unnum[$
    (sum_K norm(D^2(z-v_h))_(L^2(K))^2)^(1/2)
    ⩽ hnorm(z,2)+C h^(-1)ltwo(nabla(I_h z-v_h))
    ⩽ C ltwo(A_h v_h).
  $]
  Applying @w-broken to $nabla(z-v_h)$ now yields
  $
   hnorm(z-v_h,p)⩽ C h^(1-r)ltwo(A_h v_h)
   ⩽ C h^(-r)K_(1,h)(v_h)⩽C dnorm(v_h,p) .
  $ <w-frac-ritz>
  For the middle inequality, split $v_h=(v_h-w_h)+w_h$ and minimize
  the following bound over $w_h in X_h$,
  #unnum[$ h ltwo(A_h v_h)⩽ C ltwo(nabla(v_h-w_h))+h ltwo(A_h w_h). $]
  This proves the first bound in @w-frac-stability.

  For the second, decompose $f=g+nabla phi$ as in @w-helmholtz.
  If $f in H^1(Omega)^2$, solve
  #unnum[$
    Delta psi=partial_1 f_2-partial_2 f_1,quad psi|_(partial Omega)=0 .
  $]
  The rotated gradient $(-partial_2 psi,partial_1 psi)$ belongs
  to $solL$ and differs from $f$ by a gradient since the polygon
  is simply connected. Thus it equals $g$. Dirichlet regularity
  on the convex polygon @GrisvardConvex gives
  #unnum[$ hnorm(g,1)+hnorm(phi,2)⩽ C hnorm(f,1) . $]
  For a mean-zero piecewise linear approximant $phi_h in Q_h$
  and $v_h in X_h$ we have
  #unnum[$
    abs((nabla phi,v_h))
    &=abs((phi-phi_h,nabla dot.op v_h))\
    &⩽C h^2 hnorm(phi,2)ltwo(nabla v_h)⩽C h hnorm(f,1)ltwo(v_h).
  $]
  One more inverse inequality gives $ltwo(nabla P_(X_h) nabla phi)⩽ C hnorm(f,1)$.
  Interpolating these estimates with the $L^2$ bounds of the maps
  $P_X$ and $P_(X_h)(I-P_X)$ shows that
  #unnum[$ hnorm(g,r)+dnorm(P_(X_h)nabla phi,r)⩽C hnorm(f,r) . $]

  It remains to estimate $P_(X_h) g$, since $g$ need not have zero
  tangential trace. Use the approximation $cal(J)_d$ of Section 2.1.
  For $0<d<1/2$ it satisfies
  #unnum[$
    ltwo(w-cal(J)_d w)+d ltwo(nabla cal(J)_d w)
    ⩽ C min(norm(w)_(L^2(RR^2)),d norm(w)_(H^1(RR^2))).
  $]
  The first bound, valid for all $w in L^2(RR^2)$, follows by
  differentiating the mollifier.
  For the second, let $abs(y)⩽a d$. Along the segment
  #unnum[$
    x_lambda=(1-lambda)x+lambda (x-y)/(1-d), quad 0⩽lambda⩽1,
  $]
  the speed is at most $C d$ for $x in Omega$ and the Jacobian of
  $x ↦ x_lambda$ lies between one and four. Integrating
  $nabla w(x_lambda) dot.op partial_lambda x_lambda$ and averaging
  in $y$ proves the difference bound, first for smooth $w$ and then
  by density. The gradient bound follows by differentiating $w$
  before convolution.

  Use $P_(X_h) cal(J)_d tilde(g)$ as the trial function in
  @w-interpolation. By @w-space-stable, applying the two bounds
  to the two parts of any $L^2+H^1$ decomposition of $tilde(g)$ gives
  $
    K_(0,d)(P_(X_h) g)
     ⩽C(ltwo(g-cal(J)_d tilde(g))+d ltwo(nabla cal(J)_d tilde(g)))
     ⩽C K(d,tilde(g)),
  $ <w-dilation-projection>
  where the last functional is for $(L^2(RR^2),H^1(RR^2))$.
  For $d⩾1/2$ take the zero trial function. Integrating in $d$
  and using boundedness of zero extension for $r<1/2$ gives
  #unnum[$ dnorm(P_(X_h) g,r)⩽ C norm(tilde(g))_(H^r (RR^2))⩽ C hnorm(g,r) . $]
  This completes the proof of @w-frac-stability.

  For the Raviart–Thomas projection take $v_h=a$ in @w-lift.

  Let $I_h^"RT"$ denote the canonical interpolant in $"RT"^1$.
  Since $z$ has zero trace, this interpolant has zero normal trace.
  Its face and cell moments give the commuting divergence relation by
  integration by parts against each piecewise linear pressure, so it
  is divergence-free. Its approximation estimate @GiraultRaviart1986
  gives
  #unnum[
    $
      ltwo(I_h^"RT" z-z) ⩽ C h ltwo(nabla z).
    $
  ]
  The best-approximation property of $P_h^"RT"$ gives
  #unnum[
    $
      ltwo(P_h^"RT" a-a)
      &⩽ ltwo(I_h^"RT" z-z)+ltwo(z-a) \
      &⩽ C h ltwo(nabla a).
    $
  ]
  The difference is a piecewise polynomial of fixed degree. An
  elementwise inverse inequality proves @w-rt-estimate.
  For $2⩽q<infinity$, the Gagliardo–Nirenberg and inverse
  inequalities therefore yield
  $
    lp(P_h^"RT" a,q)&⩽lp(a,q)+C h^(2/q)ltwo(nabla a)\
      &⩽C_q ltwo(a)^(2/q) ltwo(nabla a)^(1-2/q).
  $ <sav-rt-gn>

  For a test function $v_h in X_h$, integration by parts gives
  #unnum[
    $
      abs((B_h (a,b),v_h))
      &= abs((B_h (a,v_h),b)) \
      &⩽ lp(P_h^"RT" a,4)lp(b,4)ltwo(nabla v_h).
    $
  ]
  Taking the supremum over the test functions and applying the same
  $L^4$ inequality to $b$ proves @w-frac-minus.

  For the higher norm we use the continuous product estimate
  $
    hnorm(a dot.op nabla b,r) ⩽ C (lp(a,infinity)+hnorm(a,1))hnorm(b,p).
  $ <w-product-detail>
  To prove it, extend $a$ and $b$ by zero to $RR^2$. The extensions belong
  to $H^p (RR^2)$ because $a$ and $b$ have zero trace and their gradients
  extend by zero in $H^r (RR^2)$ for $r<1/2$ (Lemma 3.32 and Theorem 3.33 of McLean
  @McLean2000). Write $J^r$ for the multiplier with symbol $(1+abs(xi)^2)^(r/2)$
  and inverse Fourier phase $e^(2 pi i x dot.op xi)$.
  On the extensions, the
  fractional Leibniz inequality in Theorem 1 of Grafakos and Oh @GrafakosOh2014 gives
  #unnum[
    $
      norm(a dot.op nabla b)_(H^r (RR^2))
      &⩽ C norm(a)_(L^infinity (RR^2))norm(nabla b)_(H^r (RR^2)) \
      &quad+C norm(J^r a)_(L^(2/r)(RR^2))norm(nabla b)_(L^(2/(1-r))(RR^2)).
    $
  ]
  The two finite-exponent factors on the last line are controlled by the
  $H^1(RR^2)$ norm of $a$ and the $H^p (RR^2)$ norm of $b$ by Sobolev
  embedding. Mollification in $H^p$ and the $L^infinity$ contractivity of
  mollification justify the inequality for the zero extensions. This proves
  @w-product-detail. Also, applying the embedding of $H^p (RR^2)$ in
  $L^infinity (RR^2)$ to $a(ell dot.c)$ gives
  #unnum[
    $
      norm(a)_(L^infinity (RR^2))
      ⩽ C (ell^(-1)norm(a)_(L^2(RR^2))+ell^(p-1)[nabla a]_(H^r (RR^2))).
    $
  ]
  Choose $ell$ to balance these two terms using the $H^p$ norm in place
  of the fractional seminorm. Restricting to $Omega$ gives
  #unnum[
    $
      lp(a,infinity) ⩽ C ltwo(a)^(1-1/p)hnorm(a,p)^(1/p).
    $
  ]

  The correction $(P_h^"RT" a-a) dot.op nabla b$ is also a piecewise
  polynomial. By @w-broken, @w-rt-estimate, and the two-dimensional
  Sobolev embedding,
  $
    hnorm((P_h^"RT" a-a) dot.op nabla b,r)
    &⩽ C h^(-r)lp(P_h^"RT" a-a,2/r)lp(nabla b,2/(1-r)) \
    &⩽ C ltwo(nabla a)hnorm(b,p).
  $ <w-rt-product>
  Use @w-product-detail and @w-rt-product to estimate
  $(P_h^"RT" a dot.op nabla)b$ in $H^r (Omega)$. The projection estimate
  in @w-frac-stability and Poincaré’s inequality give the first bound in
  @w-mixed. The preceding supremum norm estimate and @w-int-first give
  the second. In particular,
  #unnum[
    $
      dnorm(B_h (a,a),r) ⩽ C ltwo(a)^(1-1/p)dnorm(a,p)^(1+1/p).
    $
  ]
]

The supremum norm estimate in the proof, @w-frac-stability,
@w-rt-estimate and interpolation yield
$
  lp(a,infinity)+lp(P_h^"RT" a,infinity)+ltwo(nabla a)
  ⩽ C ltwo(a)^(1-1/p)dnorm(a,p)^(1/p), quad a in X_h .
$ <w-velocity-infinity>
For the convection load, integration by parts transfers the derivative
to the test function. Taking the supremum over that test function and
using $L^2$ contractivity of $P_h^"RT"$ gives
$
  dnorm(B_h (a,b),-1)
  ⩽ min(ltwo(a)lp(b,infinity),lp(P_h^"RT" a,infinity)ltwo(b)), quad a,b in X_h .
$ <w-conv-infinity>
