#import "shared.typ": lemma, proof, unnum, dnorm, ltwo, lp

== Error analysis <w-sec-error>

The singular coefficient in the error equations will be estimated
using the following consequence of the mesh grading. Set
$
 mu=4alpha-3 in (0,1),quad l_i^2⩽C tau^4 t_i^(mu-1),quad
 mu tau_i t_i^(mu-1)⩽t_i^mu-t_(i-1)^mu .
$ <w-budget>
The first inequality follows from @w-ratios, the second from the
concavity of $t^mu$.

#lemma[
  Let $1⩽a⩽m$ and let $z_i⩾0$ satisfy
  #unnum[$
    z_n⩽ A t_n^mu+
    sum_(i=a+2)^n tau_i (mu/(2t_i)+B) max_(a⩽l⩽i)z_l,quad a⩽n⩽m ,
  $]
  where $A,B⩾0$ and empty sums are zero. If $4B tau⩽1$, then
  #unnum[$ z_m⩽ 2A t_m^mu e^(4B t_m). $]
] <sav-comparison>
#proof[
  Put $cal(P)_n=max_(a⩽l⩽n)t_l^(-mu) z_l$. By @w-budget,
  #unnum[$
    t_n^(-mu)z_n
     &⩽ A+(mu cal(P)_n)/(2t_n^mu)sum_(i=a+2)^n tau_i t_i^(mu-1)
        +B sum_(i=a+2)^n tau_i cal(P)_i\
     &⩽ A+1/2 cal(P)_n+B sum_(i=a+2)^n tau_i cal(P)_i .
  $]
  The last bound is nondecreasing in $n$, so it bounds $cal(P)_n$
  as well. Absorbing $cal(P)_n/2$ and iterating the resulting
  inequality gives
  #unnum[$
    cal(P)_m⩽2A product_(i=a+2)^m (1-2B tau_i)^(-1)⩽2A e^(4B t_m),
  $]
  where $-log(1-x)⩽2x$ for $0⩽x⩽1/2$.
]

#lemma[
  For $3⩽i⩽J$ set
  #unnum[$ K_i=lp(P_h^"RT" Y_i,infinity)+lp(V_i,infinity). $]
  The residual in @sav-load-split satisfies
  $
   dnorm(f_i,-1)⩽ C K_i (ltwo(W_i)+ltwo(eta^(i-1))
       +ltwo(eta^(i-2))+l_i)+C t_i^(-1/2)l_i .
  $ <w-local-high>
  Moreover, given $epsilon>0$, there is a $b in (0,t_* /2)$,
  independent of the mesh sizes, such that
  $
   sup_(3⩽i⩽J, t_i⩽b) sqrt(t_i)K_i ⩽ epsilon .
  $ <w-coeff>
] <w-load>
#proof[
  The consistency term is bounded by @sav-gradient-consistency.

  On these steps $Phi_i-V_i=W_i+Z_i-V_i$ and $Psi_i=a_i$.
  We apply @w-conv-infinity to the three products in @sav-load-split,
  using @sav-extrapolation, @w-affine and the bounds
  #unnum[$
    abs(chi_i)⩽C tau_i^2⩽C_T l_i,quad
    ltwo(a_i)⩽ltwo(u_h^(i-1))⩽C
  $]
  from @sav-early-rate and @sav-stability.

  This proves @w-local-high. The smallness in @w-coeff
  follows from @w-local-small and @w-semidiscrete-small and the
  comparability of $t_i$ and $t_(i-1)$.
]

#include "theorem.typ"

#proof[
  We first estimate the errors assuming a bound on the two
  preceding velocities at positive times. We then verify that bound
  by induction, using the estimates of the errors and of the numerical
  velocity at the same node.

  For the steps up to $t_J$, choose
  #unnum[$
    C_0⩾sup_(2⩽n<N)(t_n+t_(n+1))^2/(4t_n t_(n+1)) .
  $]
  The supremum is bounded by @w-ratios. We shall fix
  $b$ in @w-coeff below and take $tau⩽b/4$, so both
  starting steps lie in $[0,b]$. Put
  $
   E_i&=C_0 dnorm(eta^i,-1)^2+t_i ltwo(eta^i)^2,\
   H_i&=E_i+1/4 sum_(l=1)^i tau_l (ltwo(eta^l)^2+t_l ltwo(nabla W_l)^2).
  $ <sav-combined-energy>

  _The first two time levels._
  For $i=1,2$, @w-local-X, @w-velocity-infinity, @sav-stability
  and the resolvent estimate for $a_i$ give
  #unnum[$
   ltwo(Y_i)+sqrt(tau_1)(ltwo(nabla Q_i)+lp(Q_i,infinity)+lp(a_i,infinity))⩽ C .
  $]
  Here $Q_i=u_h^i$ and $tau_i∼tau_1$. Even for $Y_1=P_(X_h)u_0$
  we need only its $L^2$ bound. Indeed, by @sav-velocity and @w-conv-infinity,
  #unnum[$
    dnorm(D_tau u_h^i,-1)
      &⩽ltwo(nabla Q_i)+ltwo(Y_i)(lp(Q_i,infinity)+abs(chi_i)lp(a_i,infinity))\
      &⩽ C tau_1^(-1/2).
  $]
  By @w-time-dual and the common initial value,
  #unnum[$
    dnorm(eta^i,-1)⩽ sum_(l=1)^i tau_l dnorm(D_tau u_h^l,-1)
         +C integral_0^(t_i) s^(-1/2) dif s⩽C sqrt(tau_1).
  $]
  Using the $L^2$ and gradient estimates for both velocities yields
  $
   H_1+H_2⩽C tau_1⩽C tau^4 t_1^mu .
  $ <w-start>

  _Estimates in the negative norm and the $L^2$ norm._
  For $3⩽i⩽J$, let $s=t_(i-1)$, $t=t_i$. Test the velocity equation
  in @w-error-eq with
  #unnum[$ 2tau_i (C_0(-A_h)^(-1)+t_(i-1/2)I)W_i . $]
  For the inverse Stokes term use @w-polarization in the negative
  inner product. For the other term use @sav-power-identity with
  #unnum[$
   a(1)=(t+s)/2,quad b(1)=(t-s)/(2s t),quad
   d(1)=((t-s)(t+s)^2)/(2s t).
  $]
  Since $2theta_i-1=(t-s)/(t+s)$, we obtain

  $
   &E_i-E_(i-1)+tau_i/2 (t_i/t_(i-1) ltwo(eta^i)^2+
                        t_(i-1)/t_i ltwo(eta^(i-1))^2)\
   &quad+2tau_i t_(i-1/2) ltwo(nabla W_i)^2+
       (C_0 tau_i)/(t_(i-1)+t_i) dnorm(eta^i-eta^(i-1),-1)^2\
   &quad+tau_i (2C_0-(t_(i-1)+t_i)^2/(2t_(i-1)t_i)) ltwo(W_i)^2\
   &=2tau_i (f_i,(C_0(-A_h)^(-1)+t_(i-1/2) I)W_i).
  $ <w-inverse>
  The last coefficient on the left is nonnegative. The right-hand
  side can be estimated using the same norm of $f_i$ in both terms.
  For any $delta>0$, its absolute value is bounded by
  #unnum[$
   &2tau_i dnorm(f_i,-1)(C_0 dnorm(W_i,-1)+t_i ltwo(nabla W_i))\
   &quad⩽delta tau_i/t_i dnorm(W_i,-1)^2+
      (tau_i t_i)/2 ltwo(nabla W_i)^2+C_delta tau_i t_i dnorm(f_i,-1)^2.
  $]
  By convexity and @w-ratios, with $B_i=E_i+E_(i-1)+E_(i-2)$,
  #unnum[$
    dnorm(W_i,-1)^2 &⩽B_i,\
    t_i (ltwo(W_i)+ltwo(eta^(i-1))+ltwo(eta^(i-2)))^2 &⩽C B_i .
  $]
  Thus @w-local-high gives
  #unnum[$
    t_i dnorm(f_i,-1)^2⩽C K_i^2 B_i+C(1+t_i K_i^2)l_i^2 .
  $]
  Choose $delta=mu/12$, then choose $epsilon$ in @w-coeff so that
  the contribution of $K_i^2 B_i$ is at most $mu B_i/(12t_i)$ before
  multiplication by $tau_i$. On the initial interval $t_i⩽b$ it follows that
  $
    H_i-H_(i-1)⩽tau_i (mu/(6t_i)+C_b)B_i+C tau_i l_i^2
  $ <w-closure>
  with $C_b=0$. This inequality also holds on any subsequent
  steps up to $t_J$ on which $K_i$ is bounded by a fixed constant,
  with $C_b$ depending on this bound.

  Sum @w-closure from $i=3$ to $n$. By @w-budget and @w-start,
  #unnum[$
    H_2+C sum_(i=3)^n tau_i l_i^2⩽ C tau^4 t_n^mu,quad
    B_i⩽3 max_(1⩽l⩽i)H_l .
  $]
  Applying @sav-comparison with $a=1$ and $B=3C_b$ gives, for
  $12C_b tau⩽1$ and every $m⩽J$ through which @w-closure holds,
  $
    H_m ⩽ C tau^4 t_m^mu e^(12C_b t_m).
  $ <sav-prefix>
  This proves @w-target for $t_m⩽b$, since $tau^4 t_m^mu∼t_m^(-3)tau_m^4$.

  _The remaining Crank–Nicolson SAV steps._
  We give the corresponding inequality for $n⩾J$ before verifying
  the bound on the extrapolated velocities. On these steps set
  #unnum[$
    L_i&=ltwo(eta^i)^2+abs(sigma^i)^2,quad i=n+1,\
    U_i&=cal(C)_i-B_h (Y_i,Y_i-V_i)-B_h (Y_i-V_i,V_i)-epsilon_i G_i,\
    g_i&=beta_i (G_i,Z_i-Y_i)-delta_i .
  $]
  Since $(G_i,Y_i)=0$ and $Q_i=Z_i+W_i$, @w-error-eq and @sav-load-split give
  $
    D_tau eta^i-A_h W_i&=U_i-beta_i sigma^(i,*)G_i,\
    D_tau sigma^i+gamma sigma^(i,*)&=g_i+beta_i (G_i,W_i).
  $ <sav-late-error>
  Suppose that the preceding velocities satisfy
  $
    lp(Y_i,infinity)+lp(P_h^"RT" Y_i,infinity)+ltwo(nabla Y_i) ⩽ C_b .
  $ <sav-history-bound>
  Then $ltwo(G_i)⩽C_b$. Also, $t_(J+1)>t_*>2b$ and
  $tau⩽b/4$ imply $t_(i-2)⩾t_(J-1)>b/2$.

  It follows from @w-conv-infinity, @sav-extrapolation, @w-affine,
  @sav-gradient-consistency, @sav-consistency and the bound on $G_i$ that
  #unnum[$
    dnorm(U_i,-1)+abs(g_i)⩽C_b (ltwo(eta^(i-1))+ltwo(eta^(i-2))+tau_i^2).
  $]
  Testing @sav-late-error with $2tau_i W_i$ and $2tau_i sigma^(i,*)$,
  respectively, cancels the two terms containing
  $beta_i sigma^(i,*)(G_i,W_i)$. Both averages now have weight $1/2$.
  Young's inequality gives
  $
    L_i-L_(i-1)+tau_i (ltwo(nabla W_i)^2+gamma abs(sigma^(i,*))^2)
      ⩽C_b tau_i (L_(i-1)+L_(i-2)+tau_i^4).
  $ <sav-late-joint>
  If @sav-history-bound holds for $b<t_i⩽t_m$ with $m>J$,
  then @sav-early-rate and @sav-prefix give
  $L_(J-1)+L_J⩽C_b tau^4$. Sum @sav-late-joint and apply
  @sav-comparison with $a=J-1$ to $L_i$ plus the accumulated
  dissipation since $t_J$ (taken as zero for $i=J-1,J$).
  Since $t_(J-1)>b/2$ and $sum_(i=J+1)^m tau_i^5⩽ T tau^4$,
  we can take $A=C_(b,T)tau^4$ and $B=2 C_b$. It follows that
  $
    max_(J⩽i⩽m)L_i+sum_(i=J+1)^m tau_i ltwo(nabla W_i)^2⩽C_(b,T)tau^4 .
  $ <sav-tail>

  _Verification of the bound on the preceding velocities._
  Let $t_j⩽b<t_(j+1)$. Then $t_(j-1)>b/2$. Throughout the induction
  we use the same exponent $p$ as in @w-linear-energy.
  With $M_i=M_i (u_h)$ as in @w-local, put for $i⩾j-1$
  #unnum[$
    cal(E)_i=M_i+C_1 cal(H)_h^i,quad
    D_i=lp(eta^i,infinity)+lp(P_h^"RT" eta^i,infinity)+ltwo(nabla eta^i),
  $]
  where $C_1$ is the constant on the right of @w-weighted-step.
  Since $omega_i⩾b/2$, interpolation and @w-semidiscrete-regular
  bound the norm of order $p$ of $u_h (t_i)$ by $C_b$ and that of
  $u_h^i$ by $C_b sqrt(cal(E)_i)$. Thus @w-velocity-infinity gives
  $
    D_i ⩽ C_b ltwo(eta^i)^(1-1/p) (1+sqrt(cal(E)_i))^(1/p).
  $ <w-restart>
  For $i=j-1,j$, @w-local-X, @sav-stability and @sav-prefix give
  #unnum[$
    cal(E)_i⩽C,quad ltwo(eta^i)⩽C_b tau^2,quad
    D_i⩽C_b tau^(2(1-1/p)) .
  $]

  For $j<i⩽N$ suppose that $D_l⩽1$ for $j-1⩽l<i$.
  The extrapolation uses only these earlier velocities. Applying
  @w-predict to $u_h^l=u_h (t_l)+eta^l$ therefore gives
  @sav-history-bound through $i$ for all steps after $j$,
  with the same constant $C_b$. In particular $K_l⩽C_b$ on
  $j<l⩽min(i,J)$. Hence @sav-prefix for $i⩽J$ and
  @sav-tail for $i>J$ yield
  #unnum[$ ltwo(eta^i)⩽C_(b,T)tau^2 . $]
  To bound $cal(E)_i$, recall the two expressions for $F_i$ in
  @w-forced with $v^i=u_h^i$,
  #unnum[$
    F_i=cases(-B_h (Y_i,Q_i)-chi_i B_h (Y_i,a_i)&quad i⩽J\,,
              -beta_i Sigma_i B_h (Y_i,Y_i)&quad i>J .)
  $]
  Using $a_i=R_i u_h^(i-1)$ on the whole grid for this estimate,
  @w-mixed, @sav-history-bound and contractivity of $R_i$ give
  #unnum[$
   omega_i^p dnorm(F_i,p-1)^2
   &⩽ C_b omega_i^p (dnorm(Q_i,p)^2+dnorm(a_i,p)^2+dnorm(Y_i,p)^2)\
   &⩽ C_b (cal(E)_i+cal(E)_(i-1)+cal(E)_(i-2)).
  $]
  Add $C_1$ times @w-joint to @w-weighted-step. The stage gradient
  is absorbed by the joint dissipation on both parts of the partition.
  Moving the term $C_b tau_i cal(E)_i$ to the left and taking
  $C_b tau⩽1/2$ gives, after enlarging $C_b$,
  $
    cal(E)_i⩽cal(E)_(i-1)+C_b tau_i (cal(E)_(i-1)+cal(E)_(i-2)).
  $ <w-continuation>
  Taking successive maxima gives
  #unnum[$
    cal(E)_i ⩽ max(cal(E)_(j-1),cal(E)_j) product_(l=j+1)^i (1+2C_b tau_l)
              ⩽C_(b,T) .
  $]
  It follows from @w-restart that
  #unnum[$ D_i⩽C_(b,T)tau^(2(1-1/p))⩽1 $]
  for sufficiently small $tau$ independently of $h$. This closes
  the induction. The nodal gradient bound @w-nodal-stability
  follows from @w-local-X and @w-int-first up to $j$ and the uniform
  bound on $cal(E)_i$ thereafter.

  _The velocity and scalar errors at the nodes._
  Up to $J$, @sav-prefix gives @w-target. For $m>J$, $t_m$ is bounded
  away from zero and $tau_m∼tau$. By Poincaré's inequality and @sav-tail,
  #unnum[$
    &dnorm(eta^m,-1)^2+t_m ltwo(eta^m)^2
     +sum_(i=J+1)^m tau_i (ltwo(eta^i)^2+t_i ltwo(nabla W_i)^2)\
    &quad⩽C_T (max_(J⩽i⩽m)L_i+sum_(i=J+1)^m tau_i ltwo(nabla W_i)^2)⩽C tau^4 .
  $]
  The sum through $J$ is bounded by $4 H_J⩽C tau^4$.
  This proves @w-target also for $m>J$. It follows that
  #unnum[$ ltwo(eta^m)⩽C t_m^(-2)tau_m^2 . $]
  The scalar estimate follows from @sav-early-rate and @sav-tail.

  _The gradient error at the nodes._
  For the residual in @sav-load-split we use one more test.
  With the weights of @w-clip, let
  #unnum[$
    cal(G)_i=omega_i^2 ltwo(nabla eta^i)^2,quad
    t_* /(2T) t_i ⩽ omega_i ⩽ t_i.
  $]
  Indeed, $tau⩽t_* /2$ implies $t_J⩾t_* /2$.

  Applying @sav-power-identity with $lambda=2$ and with
  $s=omega_(i-1)$, $t=omega_i$ in the gradient inner product gives
  $
    &2omega_i omega_(i-1)(nabla (eta^i-eta^(i-1)),nabla W_i)\
    &quad=cal(G)_i-cal(G)_(i-1)-(omega_i^2-omega_(i-1)^2)ltwo(nabla W_i)^2 .
  $ <sav-gradient-identity>
  Thus testing the error equation with $-2tau_i omega_i omega_(i-1)A_h W_i$
  and using $omega_i^2-omega_(i-1)^2 ⩽ 2tau_i t_i$ yields
  $
    &cal(G)_i-cal(G)_(i-1)+tau_i omega_i omega_(i-1) ltwo(A_h W_i)^2\
    &quad⩽2tau_i t_i ltwo(nabla W_i)^2+tau_i t_i^2 ltwo(f_i)^2.
  $ <sav-gradient-test>
  The first term on the right is already estimated in @w-target.

  For the second term use @sav-load-split. The scalar error bound,
  @sav-consistency and @w-ratios give
  #unnum[$
    abs(chi_i)⩽C (abs(sigma^i)+abs(sigma^(i-1))+tau_i^2) ⩽ C tau_i^2 .
  $]
  By @w-local-small, @sav-history-bound, @w-nodal-stability
  and gradient contractivity of $R_i$,
  #unnum[$ lp(P_h^"RT" Y_i,infinity)+ltwo(nabla Psi_i)⩽C t_i^(-1/2). $]
  Together with @sav-gradient-consistency, this gives
  #unnum[$
    t_i (ltwo(cal(C)_i)+ltwo(chi_i B_h (Y_i,Psi_i)))⩽C l_i.
  $]

  For the error in the advecting velocity use $p=1+r$ as before. By

  @w-frac-stability, @w-derivatives, @w-semidiscrete-regular and
  interpolation,
  #unnum[$ lp(nabla V_i,2/(1-r))⩽C dnorm(V_i,p)⩽C t_i^(-p/2). $]
  For any $delta>0$, Hölder's inequality and @sav-rt-gn therefore give,
  for $v_h in X_h$,
  $
    t_i^2 ltwo(B_h (v_h,V_i))^2
    &⩽C t_i^(2-p) ltwo(v_h)^(2r)ltwo(nabla v_h)^(2-2r)\
    &⩽C_delta ltwo(v_h)^2+delta t_i ltwo(nabla v_h)^2 .
  $ <sav-transport-gradient>
  We apply this estimate to $v_h=Y_i-V_i$. For the other product
  we have
  #unnum[$
    t_i^2 ltwo(B_h (Y_i,Phi_i-V_i))^2⩽ C t_i ltwo(nabla (Phi_i-V_i))^2 .
  $]
  When $i⩽J$ the last difference is $W_i+Z_i-V_i$.
  When $i>J$ it is $Y_i-V_i$ and $t_(i-2)⩾t_* /2$ for
  $tau⩽t_* /4$. By @sav-extrapolation and @w-affine, for $ell=0,1$,
  #unnum[$
    ltwo(nabla^ell (Y_i-V_i))
    ⩽ C sum_(k=1)^2 ltwo(nabla^ell eta^(i-k))+C t_i^(-ell/2)l_i.
  $]
  It follows, on choosing $delta$ sufficiently small in @sav-transport-gradient
  and using $omega_(i-k)∼t_i$, that for some fixed $B⩾0$,
  $
    t_i^2 ltwo(f_i)^2
    &⩽ C(l_i^2+t_i ltwo(nabla W_i)^2+sum_(k=1)^2 ltwo(eta^(i-k))^2)\
    &quad+(mu/(4t_i)+B)(cal(G)_(i-1)+cal(G)_(i-2)).
  $ <sav-gradient-load>
  The bounded coefficient $B$ accounts for the extrapolated
  transported velocity on the steps after $J$.

  For $i=1,2$ the startup estimates give
  $cal(G)_i ⩽ C t_i ⩽ C tau^4 t_i^mu$.
  By step comparability and @w-target,
  #unnum[$
    sum_(i=3)^m tau_i sum_(k=1)^2 ltwo(eta^(i-k))^2
    ⩽C sum_(i=1)^m tau_i ltwo(eta^i)^2⩽C tau^4 t_m^mu.
  $]
  Thus, in the sum of @sav-gradient-test, the first line of
  @sav-gradient-load contributes at most $C tau^4 t_m^mu$
  by @w-target and @w-budget. The second
  line gives
  #unnum[$
    cal(G)_m⩽C tau^4 t_m^mu+
    sum_(i=3)^m tau_i (mu/(2t_i)+2B) max_(1⩽l<i) cal(G)_l .
  $]
  By @sav-comparison, $cal(G)_m⩽ C_T tau^4 t_m^mu$.

Since $omega_m∼t_m$, we obtain
  #unnum[$
    ltwo(nabla eta^m)⩽C tau^2 t_m^(mu/2-1)⩽C tau_m^2 t_m^(-5/2).
  $]
  This proves the second estimate in @w-rates.

  _The midpoint errors._
  For $i⩾3$, decompose the error as
  #unnum[$ Q_i-u_h (t_(i-1/2))=W_i+Z_i-u_h (t_(i-1/2)). $]
  By convexity, @w-ratios and @w-rates bound the gradient of $W_i$
  by $C tau_i^2 t_i^(-5/2)$. The other term has the same bound by
  @w-affine. For $i=1,2$ the result follows from @w-derivatives,
  @w-nodal-stability and $tau_i∼t_i$. This proves @sav-point-mid.
  Since $4alpha-5< -1$,
  #unnum[$
    sum_(i=m)^N tau_i ltwo(nabla (Q_i-u_h (t_(i-1/2))))^2
    &⩽C tau^4 sum_(i=m)^N tau_i t_i^(4alpha-5)\
    &⩽C tau^4(t_m^(4alpha-4)+integral_(t_m)^T s^(4alpha-5) dif s)\
    &⩽C tau^4 t_m^(4alpha-4).
  $]
  Taking square roots gives @w-midpoint-gradient.
  Adding @w-spatial-rate to the nodal velocity estimate proves @w-total.
]
