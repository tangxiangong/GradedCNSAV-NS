#import "shared.typ": theorem, ltwo, dnorm, solL

#theorem[
  Let $u_0 in solL$, let $0<t_*<T$ be fixed, and suppose @w-grid
  holds. There exists a positive constant $tau_0$ independent of
  $h$ such that for $tau⩽tau_0$ the solution of @w-step satisfies
  $
    max_(1⩽i⩽N)t_i ltwo(nabla u_h^i)^2
     +sum_(i=1)^N tau_i ltwo(nabla u_h^i)^2 ⩽ C.
  $ <w-nodal-stability>
  For $1⩽m⩽N$, the temporal errors satisfy
  $
    &dnorm(eta^m,-1)^2+t_m ltwo(eta^m)^2\
    &quad +sum_(i=1)^m tau_i
    (ltwo(eta^i)^2+t_i ltwo(nabla eta^(i,*))^2)⩽ C t_m^(-3)tau_m^4,
  $ <w-target>
  and
  $
    ltwo(u_h^m-u_h (t_m))&⩽ C t_m^(-2)tau_m^2,\
    ltwo(nabla (u_h^m-u_h (t_m)))&⩽ C t_m^(-5/2)tau_m^2,\
    abs(S_h^m-e^(-gamma t_m))&⩽ C tau_m^2 .
  $ <w-rates>
  For the velocity at the midpoints we have
  $
    ltwo(nabla (Q_m-u_h (t_(m-1/2))))⩽C t_m^(-5/2)tau_m^2
  $ <sav-point-mid>
  and
  $
    (sum_(i=m)^N tau_i ltwo(nabla (Q_i-u_h (t_(i-1/2))))^2)^(1/2)
   ⩽C t_m^(-2) tau_m^2.
  $ <w-midpoint-gradient>
  Consequently, for any $0<epsilon<1/2$,
  $
    ltwo(u_h^m-u(t_m))⩽ C_epsilon h^(2-2epsilon) t_m^(-1+epsilon)
      +C t_m^(-2) tau_m^2.
  $ <w-total>
  The constants can depend on $alpha$, $t_*$, $T$, the fixed initial velocity,
  the domain and the uniform constants in the spatial and temporal
  mesh assumptions.
] <w-conv>
