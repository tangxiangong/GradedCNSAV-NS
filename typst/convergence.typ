#import "shared.typ": lemma, proof, unnum, ltwo, lp, dnorm, solL

The first advecting velocity $P_(X_h) u_0$ is bounded only in
$L^2(Omega)$. For the two starting steps we therefore use, with
$p=1+r$ and $0<r<1/2$,
$
 dnorm(c(I-c A_h)^(-1)B_h (v_h,w_h),p)
       ⩽ C ltwo(v_h)dnorm(w_h,p),quad c>0 .
$ <sav-first-resolvent>
To see this, let $L_c f=z_h in X_h$ be defined by
#unnum[$
 c^(-1)(z_h,phi_h)+(nabla z_h,nabla phi_h)
    =⟨f,tilde(phi)_h⟩,quad phi_h in X_h ,
$]
where the tilde denotes extension by zero to $RR^2$. Testing with
$z_h$ and $-A_h z_h$, respectively, gives
#unnum[$
 dnorm(L_c f,1)⩽ C norm(f)_(H^(-1)(RR^2)), quad
 dnorm(L_c f,2)⩽norm(f)_(L^2(RR^2)).
$]
The first estimate uses Poincaré's inequality. On the right the
interpolation space of order $r$ is $H^(r-1)(RR^2)$. Thus
@w-interpolation and the dual of the embedding of
$H^(1-r)(RR^2)$ into $L^(2/r)(RR^2)$ give
#unnum[$
 dnorm(L_c f,p)⩽ C norm(f)_(H^(r-1)(RR^2))⩽ C norm(f)_(L^(2/(2-r))(RR^2)) .
$]
Take $f$ to be the zero extension of $P_h^"RT" v_h dot.op nabla w_h$.
By Hölder's inequality and @w-frac-stability,
#unnum[$
 norm(f)_(L^(2/(2-r))(RR^2))⩽ ltwo(P_h^"RT" v_h)lp(nabla w_h,2/(1-r))
 ⩽ C ltwo(v_h)dnorm(w_h,p) .
$]
This proves @sav-first-resolvent with a constant independent of both
$c$ and $h$.

#lemma[
  For each fixed $u_0 in solL$, let $M_i=M_i (u_h)$ in @w-forced.
  For any $epsilon>0$ there is a $b in (0,t_* /2)$, independent of
  the meshes, such that for $t_m⩽b$,
  $
    max_(1⩽i⩽m)M_i + sum_(i=1)^m tau_i ltwo(nabla u_h^i)^2 ⩽C,
  $ <w-local-X>
  $
    sqrt(t_i)(lp(Y_i,infinity)+lp(P_h^"RT" Y_i,infinity)
      +ltwo(nabla Y_i))⩽epsilon,quad 2⩽i⩽m .
  $ <w-local-small>
] <w-local>
#proof[
  We first show that the stage dissipation tends to zero uniformly
  as $t_m arrow.b 0$. For $rho>0$ choose a smooth solenoidal $z$ of
  compact support with $ltwo(u_0-z)⩽rho$ and put $z_h=P_(X_h) z$.
  By @w-proj-A and the estimate used in @sav-weak-limit,
  #unnum[$ ltwo(A_h z_h)+lp(nabla z_h,infinity)⩽ C_z . $]
  Testing @w-prediction-stages with $P_i$ gives
  #unnum[$ ltwo(P_i)^2+2c_i ltwo(nabla P_i)^2⩽ltwo(u_h^(i-1))^2 . $]
  By @sav-stability and @w-predict both $Y_i$ and $Q_i$ are bounded
  in $L^2(Omega)$. Transferring the derivatives in @w-step to
  $z_h$ therefore yields
  #unnum[$
    abs((D_tau u_h^i,z_h))⩽ltwo(Q_i)ltwo(A_h z_h)
     +C ltwo(Y_i)ltwo(P_i)lp(nabla z_h,infinity)⩽ C_z .
  $]
  Summation and @w-joint give
  $
    &ltwo(u_h^m-z_h)^2+2 sum_(i=1)^m tau_i ltwo(nabla Q_i)^2\
    &quad⩽ rho^2+2(u_h^0-u_h^m,z_h)+1-abs(S_h^m)^2\
    &quad⩽rho^2+C_z t_m,quad m⩽J .
  $ <sav-discrete-small>
  Here @sav-early-rate gives $abs(1-S_h^m)⩽C(t_m+tau_m^2)$.
  The scalar estimate is essential for this use of the joint energy.

  We next show that $M_1$ and $M_2$ tend to zero with their respective
  time levels. For $i=1,2$ put $k=tau_i$. Taking the squared
  $L^2$ norm of $(I-k A_h)R_i v=v$ gives
  #unnum[$
    ltwo(R_i v)^2+2k ltwo(nabla R_i v)^2+k^2 ltwo(A_h R_i v)^2=ltwo(v)^2 .
  $]
  Interpolation of the last two terms yields
  #unnum[$ k^(p/2)dnorm(R_i v,p)⩽C ltwo(v) . $]
  Also $R_i$ is contractive in each discrete norm, by testing in
  the corresponding inner product. Hence, with $a_i=R_i u_h^(i-1)$
  and $Y_i=u_h^(i-1)$, @sav-discrete-small and @w-proj-A imply
  #unnum[$
    ltwo(Y_i-z_h)+k^(p/2)dnorm(a_i,p)⩽C rho+C_z sqrt(t_i).
  $]
  In the prediction equation split $Y_i=(Y_i-z_h)+z_h$.
  Apply @sav-first-resolvent to the first part. For the second part use
  #unnum[$
    ltwo(B_h (z_h,P_i))⩽lp(P_h^"RT" z_h,infinity)ltwo(nabla P_i)
     ⩽ C_z k^(-1/2).
  $]
  It follows that
  #unnum[$
    k^(p/2)dnorm(P_i,p)⩽C rho+C_z sqrt(t_i)+C ltwo(Y_i-z_h)k^(p/2)dnorm(P_i,p) .
  $]
  First take $rho$ small, then $t_i$ small, to absorb the last term.
  Since $t_i∼k$ and $u_h^i=P_i+chi_i (P_i-a_i)$, we obtain
  $limsup_(t_i arrow.b 0) M_i^(1/2)⩽C rho$ uniformly in $h$.
  Letting $rho$ tend to zero proves the assertion for the two starts.

  For $3⩽i⩽J$ write $M_(i-1)^*=max_(1⩽l<i) M_l$.
  By @w-ratios, @w-predict, @w-velocity-infinity and the mass bound,
  $
    t_i (lp(Y_i,infinity)+lp(P_h^"RT" Y_i,infinity)+ltwo(nabla Y_i))^2
      ⩽ C(M_(i-1)^*)^(1/p).
  $ <w-history>
  This also holds for $i=2$. The right-hand side in @sav-velocity
  when written as in @w-forced is
  #unnum[$ F_i=-B_h (Y_i,Q_i)-chi_i B_h (Y_i,a_i). $]
  Since $Q_i$ is a convex combination and $R_i$ is contractive,
  $
    tau_i t_i^p dnorm(F_i,p-1)^2
    &⩽ C tau_i t_i^p (lp(Y_i,infinity)+ltwo(nabla Y_i))^2
       (dnorm(Q_i,p)^2+dnorm(a_i,p)^2)\
    &⩽ C r_i (M_(i-1)^*)^(1/p)(M_i+M_(i-1))
  $ <w-nonlinear>
  by @w-mixed and @w-history. Recall that $r_i=tau_i/t_i$.
  Choose $delta>0$ so small that for $M_(i-1)^*⩽delta$ the
  last term, including the constant in @w-weighted-step, is
  absorbed by half the nodal term on the left. We then have
  $
    M_i-M_(i-1)+c/2 r_i (M_i+M_(i-1))⩽ C tau_i ltwo(nabla Q_i)^2 .
  $ <sav-absorb>
  By the two starting estimates and @sav-discrete-small,
  we can choose $b$ so that $M_1⩽delta$ whenever $t_1⩽b$ and
  #unnum[$
    M_1+M_2+C sum_(l=3)^m tau_l ltwo(nabla Q_l)^2⩽delta
          quad (2⩽m, t_m⩽b).
  $]
  Induction and summation of @sav-absorb give
  $M_m⩽delta$ through this interval. Taking $delta$ sufficiently
  small in @w-history proves @w-local-small.

  Finally, write $u_h^i=Q_i+(1-theta_i)(u_h^i-u_h^(i-1))$ and
  apply @w-int-first to the difference. For $3⩽i⩽m$,
  #unnum[$
    tau_i ltwo(nabla u_h^i)^2
    ⩽ 2tau_i ltwo(nabla Q_i)^2+C r_i (ltwo(u_h^i-u_h^(i-1))^2+M_i+M_(i-1)).
  $]
  The jump coefficient in @w-joint is at least $r_i/2$ on
  these steps. Summing and using @sav-absorb proves
  @w-local-X, since $Q_i=u_h^i$ for $i=1,2$.
]
