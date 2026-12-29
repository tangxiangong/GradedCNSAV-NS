#import "shared.typ": lemma, proof, unnum, solL, ltwo, lp, dnorm, hnorm

== Regularity of the semidiscrete solution <w-sec-smoothing>

For the pointwise $L^2$ and gradient bounds see Lemma 2.6 of Li et al.
@LiRaoZhangZhou2025. We include an energy proof which also estimates
the discrete Stokes image of each derivative. This will allow us
to estimate the consistency error in both velocity tests by the
same Taylor formula.

#lemma[
  Let $u_0 in solL$ and let $u_h$ solve @w-semi. For each integer $j⩾0$,
  $
    &sup_(0<t⩽T) (
      t^(2j) ltwo(partial_t^j u_h)^2+
      t^(2j+1) ltwo(nabla partial_t^j u_h)^2
    ) \
    &quad+integral_0^T t^(2j) ltwo(nabla partial_t^j u_h)^2 dif t \
    &quad+integral_0^T t^(2j+1) (
      ltwo(A_h partial_t^j u_h)^2+ltwo(partial_t^(j+1) u_h)^2
    ) dif t ⩽ C.
  $ <w-derivatives>
  For the same $j$ and $0<t⩽T$,
  $
    ltwo(A_h partial_t^j u_h)&⩽C t^(-j-1), \
    lp(partial_t^j u_h,infinity)+lp(P_h^"RT" partial_t^j u_h,infinity)
    &⩽C t^(-j-1/2).
  $ <w-semidiscrete-regular>
In addition,
  $
    dnorm(partial_t u_h,-1)⩽C t^(-1/2), quad 0<t⩽T.
  $ <w-time-dual>

  The constants may depend on $j$ and are independent of $h$.
] <w-smoothing>

#proof[
  Write $U=u_h$ and set
  #unnum[$
    V_j=partial_t^j U, quad y_j=ltwo(V_j)^2, quad
    g_j=ltwo(nabla V_j)^2, quad d_j=ltwo(A_h V_j)^2.
  $]
  For fixed $h$ the equation is smooth at zero, so all terms with
  positive time weights have zero initial value. By the Stokes form
  and interpolation,
  #unnum[$
    ltwo(nabla v)^2⩽ltwo(v)ltwo(A_h v),quad
    dnorm(v,p)⩽ C ltwo(nabla v)^(1-r)ltwo(A_h v)^r, quad p=1+r.
  $]
  Substitution in @w-velocity-infinity gives
  $
    lp(v,infinity)^2+lp(P_h^"RT" v,infinity)^2&⩽C ltwo(v)ltwo(A_h v),\
    ltwo(B_h (V_k,V_l))^2&⩽ C sqrt(y_k d_k) g_l⩽ C sqrt(y_k d_k y_l d_l).
  $ <w-mass-product>
  We estimate the two integrals of highest order together. In fact,
  differentiating @w-semi and squaring gives
  $
   (g_j)'+d_j+y_(j+1)=ltwo(V_(j+1)-A_h V_j)^2
   =ltwo(sum_(k=0)^j binom(j,k) B_h (V_k,V_(j-k)))^2 .
  $ <w-square>

  For $j=0$, @w-mass-product bounds the right-hand side by
  $1/2 d_0+C y_0 g_0^2$. Hence
  #unnum[$
    (t g_0)'+t(1/2 d_0+y_1)⩽g_0+C y_0 g_0(t g_0).
  $]
  Since $y_0$ is bounded and $g_0$ is integrable by @w-semi-energy,
  Gronwall's inequality gives @w-derivatives for $j=0$.

  Let $j⩾1$ and suppose @w-derivatives holds through $j-1$.
  Separate the two end terms in @w-square and denote the
  remaining sum by $F_j$. Put
  #unnum[$
   F_j=sum_(k=1)^(j-1) binom(j,k) B_h (V_k,V_(j-k)),quad
   D_k=t^(2k)(g_k+t d_k).
  $]
  In particular $F_1=0$. For $k+l=j$ with $k,l⩾1$, the induction
  hypothesis bounds $t^(2k)y_k$ and $t^(2l)y_l$. Thus
  @w-frac-minus and @w-mass-product give
  #unnum[$
    t^(2j)(dnorm(F_j,-1)^2+t ltwo(F_j)^2)
    ⩽ C_j sum_(k=1)^(j-1)sqrt(D_k D_(j-k))
    ⩽ C_j sum_(k=1)^(j-1)D_k .
  $]
  The last sum is integrable by @w-derivatives at lower orders.

  Testing the differentiated equation with $V_j$ eliminates
  $B_h (U,V_j)$. By @sav-rt-gn and Hölder's inequality,
  #unnum[$ abs((B_h (V_j,U),V_j))⩽ C sqrt(g_0 y_j g_j). $]
  Young's inequality gives
  #unnum[$
    (t^(2j)y_j)'+t^(2j)g_j
    ⩽ 2j t^(2j-1)y_j+C g_0(t^(2j)y_j)+C t^(2j)dnorm(F_j,-1)^2 .
  $]
  The first term on the right is integrable by the estimate of
  $V_j$ at order $j-1$. Gronwall's inequality now bounds the
  supremum of $t^(2j)y_j$ and the integral of $t^(2j)g_j$.

  For the two end terms in @w-square, use @w-mass-product to bound
  the sum of their squared norms by $C sqrt(y_0 d_0 y_j d_j)$.
  Applying Young's inequality to absorb $d_j/2$ and multiplying
  by $t^(2j+1)$ yields
  #unnum[$
    (t^(2j+1)g_j)' +t^(2j+1)(1/2 d_j+y_(j+1))
    &⩽ (2j+1)t^(2j)g_j+C y_0(t^(2j)y_j)t d_0\
    &quad+C t^(2j+1)ltwo(F_j)^2 .
  $]
  Each term on the right is integrable. This proves @w-derivatives by
  induction.

  For the pointwise estimate, express $A_h V_j$ from the equation
  and use the same product bounds, absorbing half of $d_j$. We find
  #unnum[$
    d_0⩽ C(y_1+y_0 g_0^2)⩽ C t^(-2),quad
    d_j⩽ C_j (y_(j+1)+y_0 d_0 y_j+ltwo(F_j)^2) quad (j⩾1).
  $]
  If $d_k⩽C_k t^(-2k-2)$ for $k<j$, then @w-mass-product bounds
  $ltwo(F_j)^2$ by $C_j t^(-2j-2)$. The other two terms have this
  order by @w-derivatives. This proves $d_j⩽C_j t^(-2j-2)$ for all $j$.

  Now @w-mass-product gives @w-semidiscrete-regular,
  and @w-semi and @w-frac-minus give
  #unnum[$ dnorm(U',-1)⩽C(1+ltwo(U))ltwo(nabla U)⩽C t^(-1/2). $]

]
The energy identity also yields uniform smallness near the initial time.

#lemma[
  For each fixed $u_0 in solL$, as $b arrow.b 0$ we have
  $
    sup_(0<t⩽b) sqrt(t)(
      lp(u_h (t),infinity)+lp(P_h^"RT" u_h (t),infinity)
      +ltwo(nabla u_h (t))) arrow.r 0
  $ <w-semidiscrete-small>
  uniformly in $h$. The same limit holds for the continuous velocity
  and its gradient, omitting the Raviart–Thomas projection.
] <w-initial-small>
#proof[
  Given $rho>0$, choose a smooth solenoidal $z$ of compact support
  and set $z_h=P_(X_h) z$ so that
  #unnum[$ ltwo(u_h (0)-z_h)⩽ltwo(u_0-z)⩽rho . $]
  By @w-semi-energy,
  #unnum[$
    &ltwo(u_h (t)-z_h)^2+2 integral_0^t ltwo(nabla u_h (s))^2 dif s\
    &quad=ltwo(u_h (0)-z_h)^2+2(u_h (0)-u_h (t),z_h)⩽rho^2+C_z sqrt(t) .
  $]
  Indeed, integrate @w-time-dual and use @w-space-stable.
  For $w_h=u_h (t)-z_h$, @w-mass-product, @w-proj-A and @w-semidiscrete-regular give
  #unnum[$
    &t(lp(w_h,infinity)^2+lp(P_h^"RT" w_h,infinity)^2+ltwo(nabla w_h)^2)\
    &quad⩽ C t ltwo(w_h)ltwo(A_h w_h)⩽C ltwo(w_h)(1+C_z t).
  $]
  For $w=u(t)-z$, continuity at zero gives
  $limsup_(t arrow.b 0)ltwo(w)⩽rho$. The continuous interpolation
  inequality and Lemma 3.2 of Li, Ma and Ueda @LMU2022 give the corresponding bound
  #unnum[$
    t(lp(w,infinity)^2+ltwo(nabla w)^2)
     ⩽C t ltwo(w)hnorm(w,2)⩽C ltwo(w)(1+C_z t).
  $]
  The contributions of $z_h$ and $z$ to the weighted norms are at
  most $C_z sqrt(t)$. Let $b arrow.b 0$ and then $rho arrow.b 0$.
]
