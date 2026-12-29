#import "shared.typ": theorem, proof, unnum, ltwo, lp, hnorm, solL, solV

== Error analysis of the semidiscrete scheme <w-sec-spatial-rate>

We first estimate the difference between the two Stokes solution
operators and then use the integral equations for the two velocities.
The following result extends the short-time estimate of
Theorem 2.9 of Li et al. @LiRaoZhangZhou2025
to any fixed final time.

#theorem[
  Let the initial velocity $u_0$ belong to $solL$, and let $T$ be finite.
  For every $0<epsilon<1/2$, the solutions $u$ and $u_h$ satisfy
  #unnum[$
    ltwo(u(t)-u_h (t)) ⩽ C_(epsilon,T,u_0) h^(2-2epsilon)t^(-1+epsilon),
    quad 0<t⩽T.
  $]
  The constant is uniform over the specified spatial meshes.
] <w-spatial-rate>

#proof[
  On $L^2(Omega)^2$ put
  #unnum[$
    E(t)&=e^(t A) P_X,& E_h (t)&=e^(t A_h)P_(X_h), & D_h (t)&=E(t)-E_h (t),\
    K&=(-A)^(-1)P_X,& K_h&=(-A_h)^(-1)P_(X_h),& L&=K-K_h .
  $]
  We write $norm(dot.op)_(2 arrow.r 2)$ for the operator norm on this space.
  If $(z,pi)$ solves the Stokes problem with load $f$, then
  $K f=z$ and $K_h f=R_h (z,pi)$ by @w-proj-A. Thus
  @w-mixed-ritz and Stokes regularity yield
  #unnum[$ norm(L)_(2 arrow.r 2)⩽C h^2 . $]

  We first transfer this bound to the evolution operators by integration
  by parts in time. For $w(t)=E(t)f$ or $E_h (t)f$ the homogeneous
  Stokes equation gives
  #unnum[$
    dif/(dif t) ltwo(w)^2=-2ltwo(nabla w)^2,quad
    dif/(dif t) ltwo(nabla w)^2=-2ltwo(w')^2 .
  $]
  The first identity applies also to $w'$. Hence both norms on the
  right are decreasing. Integrating the first identity from $0$ to
  $t$ and the second from $t/2$ to $t$ gives
  #unnum[$ ltwo(w)+sqrt(t)ltwo(nabla w)+t ltwo(w')⩽ C ltwo(f) . $]
  These calculations hold first for smooth initial values in the
  operator domain and then by density. By the semigroup property,
  $E''(t)=E'(t/2)E'(t/2)$, and similarly for $E_h$. Consequently
  #unnum[$
    norm(E^((j))(t))_(2 arrow.r 2)+norm(E_h^((j))(t))_(2 arrow.r 2)
    ⩽ C t^(-j),quad j=0,1,2 .
  $]

  Fix $t>0$ and set $Phi(s)=E_h (t-s)E(s)$. Since
  $K E'(s)=-E(s)$ and $E'_h (s)K_h=-E_h (s)$,
  #unnum[$ Phi'(s)=E'_h (t-s)L E'(s),quad 0<s<t . $]
  On each half of the interval we move the derivative to the operator
  whose time argument is at least $t/2$. This gives
  #unnum[$
    Phi(t/2)-Phi(0)
    &=[E'_h (t-s)L E(s)]_0^(t/2)
       +integral_0^(t/2)E''_h (t-s)L E(s) dif s,\
    Phi(t)-Phi(t/2)
    &=-[E_h (t-s)L E'(s)]_(t/2)^t
       +integral_(t/2)^t E_h (t-s)L E''(s) dif s .
  $]
  The endpoint limits are taken strongly, with $E(0)=P_X$ and
  $E_h (0)=P_(X_h)$. Each right-hand side is bounded by $C h^2/t$
  in operator norm. The projections at the endpoints need not agree.
  Using $(I-P_(X_h))K_h=0$ and $K(I-P_X)=0$, we obtain
  #unnum[$
    D_h (t)&=(I-P_(X_h))E(t)+Phi(t)-Phi(0)-E_h (t)(I-P_X)\
          &=-(I-P_(X_h))L E'(t)+Phi(t)-Phi(0)-E'_h (t)L(I-P_X).
  $]
  It follows that
  $
    norm(D_h (t))_(2 arrow.r 2)⩽ C min(1,h^2/t).
  $ <w-space-operator>

  Let $eta=epsilon/2$. By interpolation and Stokes regularity,
  #unnum[$
    lp(D_h (t)f,2/(1-epsilon))
     &⩽ C_epsilon ltwo(D_h (t)f)^(1-epsilon)ltwo(nabla D_h (t)f)^epsilon\
     &⩽ C_epsilon h^(2-2epsilon)t^(-1+eta)ltwo(f),\
    lp(nabla E(t)f,2/epsilon)
     &⩽ C_epsilon ltwo(nabla E(t)f)^epsilon hnorm(E(t)f,2)^(1-epsilon)\
     &⩽ C_epsilon t^(-1+eta)ltwo(f) .
  $]
  Both projected operators are self-adjoint by symmetry of the
  Stokes forms and orthogonality of the projections. By duality,
  using the zero trace of $E(t)f$ in the second estimate, we have
  $
    ltwo(D_h (t)g) ⩽ C_epsilon h^(2-2epsilon)t^(-1+eta)lp(g,2/(1+epsilon)),
  $ <w-space-semigroup>
  $
    ltwo(E(t)nabla dot.op F) ⩽ C_epsilon t^(-1+eta)lp(F,1/(1-eta)).
  $ <w-space-div-semigroup>

  We now compare the two convection terms. Define
  $
    m_h (t)=t^eta (lp(u(t),2/(1-epsilon))+lp(P_h^"RT" u_h (t),2/(1-epsilon))).
  $ <w-space-small-coeff>
  Interpolation between $L^2$ and $L^infinity$ gives
  #unnum[$
   m_h (t)⩽ C(sqrt(t)lp(u(t),infinity))^epsilon
       +C(sqrt(t)lp(P_h^"RT" u_h (t),infinity))^epsilon .
  $]
  For the continuous solution we use Lemma 3.2 of Li, Ma and Ueda @LMU2022,
  #unnum[$ ltwo(u(t))+sqrt(t)lp(u(t),infinity)+t hnorm(u(t),2)⩽C . $]
  Together with @w-smoothing and @w-initial-small this shows that
  $m_h$ is bounded and tends to zero as $t arrow.b 0$ uniformly
  in $h$. The Raviart–Thomas interpolant used in the proof of
  @w-rt-estimate reproduces affine fields. Its second-order
  approximation property and best approximation therefore give
  $
   ltwo(u(t)-P_h^"RT" u(t))
   ⩽min(ltwo(u(t)),C h^2 hnorm(u(t),2))⩽C h^(2-2epsilon)t^(-1+epsilon).
  $ <w-space-rt-consistency>

  Put
  #unnum[$
    e_h&=u-u_h,quad F_h=(P_h^"RT" u_h dot.op nabla)u_h,\
    cal(F)_h&=u ⊗ u-u_h ⊗ P_h^"RT" u_h\
       &=e_h ⊗ P_h^"RT" u_h+u ⊗ P_h^"RT" e_h+u ⊗ (u-P_h^"RT" u).
  $]
  Both advecting fields are solenoidal and have continuous normal
  flux across element interfaces. Taking the divergence by rows,
  we obtain from the two variation-of-constants formulas
  #unnum[$
   e_h (t)=D_h (t)u_0-integral_0^t D_h (t-s)F_h (s) dif s
                    -integral_0^t E(t-s)nabla dot.op cal(F)_h (s) dif s .
  $]
  Indeed, one can start at a positive time and pass to zero by
  continuity in $L^2$ and the following bounds. By Hölder's
  inequality, @sav-rt-gn, @w-derivatives and contractivity of $P_h^"RT"$,
  #unnum[$
    lp(F_h (s),2/(1+epsilon))
     &⩽lp(P_h^"RT" u_h (s),2/epsilon)ltwo(nabla u_h (s))⩽C s^(-1+eta),\
    lp(cal(F)_h (s),1/(1-eta))
     &⩽ s^(-eta)m_h (s)(ltwo(e_h (s))+ltwo(u(s)-P_h^"RT" u(s))).
  $]
  The $L^2$ differences are bounded at zero. By @w-space-semigroup,
  @w-space-div-semigroup and @w-space-rt-consistency,
  the terms involving $F_h$ and $u-P_h^"RT" u$ are bounded in $L^2$
  by $C h^(2-2epsilon)$ times
  #unnum[$
    integral_0^t (t-s)^(-1+eta)s^(-1+eta) dif s
       =upright(B)(eta,eta)t^(-1+epsilon).
  $]
  Using also @w-space-operator for the initial term gives
  $
    ltwo(e_h (t))&⩽ C h^(2-2epsilon)t^(-1+epsilon)\
    &quad+C_epsilon integral_0^t (t-s)^(-1+eta)s^(-eta)m_h (s)ltwo(e_h (s)) dif s .
  $ <w-space-volterra>

  For $Lambda>0$ let
  #unnum[$
    M_Lambda=sup_(0<t⩽T)e^(-Lambda t)t^(1-epsilon)ltwo(e_h (t)).
  $]
  This quantity is finite by the energy estimates. Multiply
  @w-space-volterra by $e^(-Lambda t)t^(1-epsilon)$.
  On $s⩽b$ use the beta integral above. On $s>b$ use
  $t^(1-epsilon)s^(-1+eta)⩽ T^(1-epsilon)b^(-1+eta)$ and
  #unnum[$
    integral_0^infinity e^(-Lambda r) r^(-1+eta) dif r
          = Gamma(eta)Lambda^(-eta).
  $]
  Taking the supremum gives
  #unnum[$
    M_Lambda⩽ C h^(2-2epsilon)
    +(C_epsilon upright(B)(eta,eta) sup_(0<s⩽b)m_h (s)
        +C_(b,T)Lambda^(-eta)) M_Lambda .
  $]
  Choose $b$ small and then $Lambda$ large, independently of $h$,
  so that each coefficient in parentheses is at most $1/4$.
  This proves the assertion on $(0,T]$.
]
