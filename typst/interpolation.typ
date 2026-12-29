#import "shared.typ": unnum, ltwo, dnorm

== Interpolation inequalities for discrete functions

In estimating the numerical solution we shall use the embedding of
$H^(1+r)(Omega)$ into $L^infinity (Omega)$ for $r>0$. We introduce
the corresponding discrete norms by interpolation. This also permits us
to test the discrete equation in these norms by solving an auxiliary
elliptic problem.

For $v_h in X_h$, let
#unnum[
  $
    dnorm(v_h,0) &= ltwo(v_h), & dnorm(v_h,1) &= ltwo(nabla v_h), \
    dnorm(v_h,2) &= ltwo(A_h v_h), & dnorm(v_h,3) &= ltwo(nabla A_h v_h).
  $
]
The discrete negative norm is given by
#unnum[
  $
    dnorm(v_h,-1)
    &= sup_(0 != w_h in X_h) ((v_h,w_h))/ltwo(nabla w_h) \
    &= ((-A_h)^(-1) v_h,v_h)^(1/2).
  $
]
In particular,
#unnum[$
  dnorm(A_h v_h,-1)=ltwo(nabla v_h), quad
  ltwo(nabla (-A_h)^(-1)v_h)=dnorm(v_h,-1).
$]
For $ell=0,1,2$ and $0<r<1$, define
$
  K_(ell,d) (v_h)^2
    &= min_(z_h in X_h) (dnorm(v_h-z_h,ell)^2+d^2 dnorm(z_h,ell+1)^2), \
  dnorm(v_h,ell+r)^2
    &= integral_0^infinity d^(-2r) K_(ell,d) (v_h)^2 (dif d)/d.
$ <w-interpolation>
We denote the inner product of order $ell$ by $(dot.c,dot.c)_(ell,h)$.
Since
#unnum[
  $
    (-A_h v_h,w_h)_(ell,h)=(v_h,w_h)_(ell+1,h),
  $
]
the variational equation for the minimizer in @w-interpolation and the
value at the minimum are, respectively,
#unnum[
  $
    (I-d^2 A_h)z_h &= v_h, \
    K_(ell,d) (v_h)^2 &= (v_h-z_h,v_h)_(ell,h).
  $
]
The same inverse occurs at each order and commutes with $A_h$.
Polarizing the last equality and integrating with respect to $d$ gives,
for $p=1+r$,
$
  (-A_h v_h,v_h)_(p,h) &= dnorm(v_h,p+1)^2, \
  abs((f_h,v_h)_(p,h)) &= abs((f_h,-A_h v_h)_(r,h))
    ⩽ dnorm(f_h,r)dnorm(v_h,p+1).
$ <w-interpolation-test>
Here we have used
#unnum[
  $
    dnorm(A_h v_h,r)=dnorm(v_h,2+r),
  $
]
which follows from the same formula for the minimum.

We give the details of two interpolation inequalities to be used in the
time discretization. By the monotonicity of $K_(ell,d)$ with respect to
$d$, integration over $[d,2d]$ yields
#unnum[
  $
    K_(ell,d) (v_h) ⩽ C_r d^r dnorm(v_h,ell+r).
  $
]
For $d⩾1$, Poincaré's inequality and the triangle inequality give the
reverse bound for the lower order norm,
#unnum[
  $
    dnorm(v_h,ell) &⩽ C K_(ell,d) (v_h), \
    dnorm(v_h,ell) &⩽ C_r dnorm(v_h,ell+r).
  $
]
Taking $z_h=0$ and $z_h=v_h$ as trial functions, we obtain
#unnum[
  $
    K_(ell,d) (v_h) ⩽ min(dnorm(v_h,ell),d dnorm(v_h,ell+1)).
  $
]
Splitting the integral in @w-interpolation at the point where the two
upper bounds agree gives
#unnum[
  $
    dnorm(v_h,ell+r) ⩽ C_r dnorm(v_h,ell)^(1-r)dnorm(v_h,ell+1)^r.
  $
]
For $ell=1,2$, we use the minimizing $z_h$ and write
#unnum[
  $
    dnorm(v_h,ell)^2
    &=(v_h,v_h-z_h)_(ell,h)+(v_h,-A_h z_h)_(ell-1,h) \
    &⩽(dnorm(v_h,ell)+d^(-1)dnorm(v_h,ell-1))K_(ell,d) (v_h) \
    &⩽C_r (dnorm(v_h,ell)+d^(-1)dnorm(v_h,ell-1))d^r dnorm(v_h,ell+r).
  $
]
Choosing $d$ to balance the two terms in parentheses gives
#unnum[
  $
    dnorm(v_h,ell) ⩽ C_r dnorm(v_h,ell-1)^(1-1/p)dnorm(v_h,ell+r)^(1/p).
  $
]
In particular, the case $ell=1$ and Young's inequality yield
$
  ltwo(nabla v_h) &⩽ C ltwo(v_h)^(1-1/p)dnorm(v_h,p)^(1/p), \
  t ltwo(nabla v_h)^2 &⩽ C (ltwo(v_h)^2+t^p dnorm(v_h,p)^2).
$ <w-int-first>
Combining the case $ell=2$ with the upper bound for the interpolation norm
gives
#unnum[
  $
    dnorm(v_h,p)
    &⩽ C ltwo(nabla v_h)^(1-r)ltwo(A_h v_h)^r \
    &⩽ C ltwo(nabla v_h)^(1/p)dnorm(v_h,p+1)^(1-1/p).
  $
]
Consequently, for any $gamma>0$,
$
  t^(p-1)dnorm(v_h,p)^2
  ⩽ gamma t^p dnorm(v_h,p+1)^2+C_gamma ltwo(nabla v_h)^2.
$ <w-int-high>
