#import "shared.typ": ltwo, lp, unnum, dnorm

For $i=n+1$ let
#unnum[$
 eta^i&=u_h^i-u_h (t_i), & W_i&=eta^(i,*)=Q_i-Z_i,\
 Z_i&=theta_i u_h (t_i)+(1-theta_i)u_h (t_(i-1)),&
 chi_i&=beta_i sigma^(i,*)+epsilon_i .
$]
Here $eta^(i,*)$ uses $theta_i$, whereas $sigma^(i,*)$ uses $ϑ_i$.
For $i⩾3$ denote the integral mean and the extrapolation of
the semidiscrete solution by
#unnum[$
 V_i&=I_i u_h, quad I_i v=1/tau_i integral_(t_(i-1))^(t_i)v(s) dif s,\
 X_i&=u_h (t_(i-1))+tau_i/(2tau_(i-1))(u_h (t_(i-1))-u_h (t_(i-2))).
$]
By @w-ratios and @w-predict, for $ell=0,1$,
$
 dnorm(Y_i-X_i,ell)⩽C sum_(k=1)^2 dnorm(eta^(i-k),ell) .
$ <sav-extrapolation>
We estimate the reference values in one additional norm. Recall
that the discrete norm of order two is $ltwo(A_h dot.op)$.
For $ell=0,1,2$, @w-derivatives, @w-semidiscrete-regular and
$t_(i-2)∼t_i$ yield
#unnum[$
 sup_(t_(i-2)⩽s⩽t_i) dnorm(partial_t^j u_h (s),ell)
 ⩽ C t_i^(-j-ell/2),quad j=1,2 .
$]
On affine functions the integral mean, trapezoidal mean and
extrapolation all give the midpoint value. Taylor's formula about
the midpoint therefore bounds each error by the second derivative
bound times $C tau_i^2$. Here we use both inequalities
#unnum[$
 t_i-t_(i-2)⩽C tau_i,quad tau_i abs(theta_i-1/2)⩽tau_i^2/(2t_i).
$]
The first controls the length of the extrapolation interval.
The second, together with the first derivative bound, controls
the change from the trapezoidal mean to $Z_i$.
Consequently, with $l_i=(tau_i/t_i)^2$,
$
 &dnorm(X_i-V_i,ell)+dnorm(Z_i-V_i,ell)+dnorm(Z_i-u_h (t_(i-1/2)),ell)\
 &quad⩽ C t_i^(-ell/2)l_i,quad ell=0,1,2 .
$ <w-affine>

Put $R(s)=u_h (s)-V_i$ on $[t_(i-1),t_i]$. Since $I_i R=0$,
$
 I_i B_h (u_h,u_h)=B_h (V_i,V_i)+I_i B_h (R,R).
$ <w-covariance>
Integrating the first derivative estimates in
@w-derivatives and @w-semidiscrete-regular yields
#unnum[$
 sup_(t_(i-1)⩽s⩽t_i)
 (ltwo(R)+sqrt(t_i)(ltwo(nabla R)+lp(P_h^"RT" R,infinity)))⩽ C tau_i/t_i .
$]
By @w-conv-infinity and $L^2$ contractivity of $P_(X_h)$ this gives
$
 sqrt(t_i)dnorm(I_i B_h (R,R),-1)+t_i ltwo(I_i B_h (R,R))⩽C l_i .
$ <sav-covariance>

We subtract the integral mean of @w-semi and the sampled scalar
equation from @w-step. Writing
#unnum[$ cal(C)_i=A_h (Z_i-V_i)+I_i B_h (R,R), $]
we obtain
$
 D_tau eta^i-A_h W_i &= cal(C)_i+B_h (V_i,V_i)-(1+chi_i)G_i,\
 D_tau sigma^i+gamma sigma^(i,*)&=beta_i (G_i,Q_i)-delta_i .
$ <w-error-eq>
Since the negative norm of $A_h v_h$ is the gradient norm of $v_h$,
@w-affine and @sav-covariance give
$
 sqrt(t_i)dnorm(cal(C)_i,-1)+t_i ltwo(cal(C)_i)⩽C l_i.
$ <sav-gradient-consistency>
For use in both velocity tests put
#unnum[$
 (Phi_i,Psi_i)=cases((Q_i,a_i)&quad 3⩽i⩽J\,,
                     (Y_i,Y_i)&quad i>J .)
$]
By @sav-velocity on the first part and $P_i=Y_i$ on the second,
the velocity residual has the common form
$
 f_i:=D_tau eta^i-A_h W_i
 &=cal(C)_i-B_h (Y_i,Phi_i-V_i)-B_h (Y_i-V_i,V_i)\
 &quad-chi_i B_h (Y_i,Psi_i) .
$ <sav-load-split>
