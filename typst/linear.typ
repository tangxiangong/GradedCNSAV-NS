#import "shared.typ": lemma, proof, unnum, ltwo, dnorm

== Regularity estimates for the numerical solution <w-sec-linear>

In @w-joint the gradient is estimated at the stages, whereas the
extrapolation uses nodal values. To relate the two we use a time
weight which becomes constant at the end of the prediction interval.
Put
#unnum[$
 omega_i=min(t_i,t_J), quad Delta omega_i=omega_i-omega_(i-1).
$]
Both choices of the velocity weight in @w-theta give
$
 (omega_i+omega_(i-1))v^(i,*)=omega_i v^i+omega_(i-1)v^(i-1),quad i⩾3 .
$ <w-clip>
We need a weighted form of @w-polarization. For $0<s⩽t$
and $1⩽lambda⩽2$, let

#unnum[$
 W&=(t x+s y)/(t+s),& a(lambda)&=1/2 s t (s^(lambda-2)+t^(lambda-2)),\
 b(lambda)&=1/2 (s^(lambda-2)-t^(lambda-2)),&
 d(lambda)&=(t^2-s^2)/(s t) a(lambda).
$]
In any real inner product we have
$
 2a(lambda)(x-y,W)
 &=t^lambda norm(x)^2-s^lambda norm(y)^2\
 &quad+b(lambda)(t^2 norm(x)^2+s^2 norm(y)^2)-d(lambda)norm(W)^2 .
$ <sav-power-identity>
Indeed, expansion of the square of $t x+s y$ gives
#unnum[$ 2s t (x-y,W)=t^2 norm(x)^2-s^2 norm(y)^2-(t^2-s^2)norm(W)^2 . $]
Multiplying by $a(lambda)/(s t)$ gives @sav-power-identity.
We use $lambda=p$ for the numerical velocity and $lambda=1,2$
for the velocity and gradient errors, respectively.

#lemma[
  Let $1<p<3/2$. For a sequence in $X_h$ put
  $
    F_i=D_tau v^i-A_h v^(i,*),quad M_i (v)=omega_i^p dnorm(v^i,p)^2 .
  $ <w-forced>
  Then, for $3⩽i⩽N$,
  $
   &M_i (v)-M_(i-1)(v)+c (Delta omega_i)/omega_i (M_i (v)+M_(i-1)(v))
      +c tau_i omega_i^p dnorm(v^(i,*),p+1)^2\
   &quad⩽C tau_i (ltwo(nabla v^(i,*))^2+omega_i^p dnorm(F_i,p-1)^2),
  $ <w-weighted-step>
  where $c>0$ and $C$ are independent of $h$ and the time steps.
] <w-linear-energy>
#proof[
  Take $s=omega_(i-1)$, $t=omega_i$, $x=v^i$, $y=v^(i-1)$ and
  $k=tau_i$. By @w-clip, $W=v^(i,*)$. Testing @w-forced with
  $2k a(p)W$ in the inner product of order $p$ and using
  @w-interpolation-test and @sav-power-identity gives
  $
    &M_i (v)-M_(i-1)(v)+b(p)(t^2 dnorm(x,p)^2+s^2 dnorm(y,p)^2)
       +2k a(p) dnorm(W,p+1)^2\
    &quad=d(p)dnorm(W,p)^2+2k a(p)(F_i,W)_(p,h).
  $ <w-high-test>
  With $q=s/t⩾q_*$, we have
  #unnum[$
    a(p)/t^p=(q^(p-1)+q)/2 in [q,1],quad
    1-q^(2-p)⩾(2-p)(1-q)⩾1/2 (1-q).
  $]
  Since $t-s=Delta omega_i⩽k$, it follows that
  $
    b(p)s^2=1/2 s^p (1-q^(2-p))⩾q_*^2/4 (t-s) t^(p-1),quad
    d(p)⩽2/q_* k t^(p-1).
  $ <w-weight-loss>
  By @w-int-high, @w-interpolation-test and Young's inequality,
  #unnum[$
    d(p)dnorm(W,p)^2
     &⩽1/2 k a(p)dnorm(W,p+1)^2+C k ltwo(nabla W)^2, \
    2k a(p)abs((F_i,W)_(p,h))
     &⩽k a(p)(dnorm(W,p+1)^2+dnorm(F_i,p-1)^2).
  $]
  Substitution proves @w-weighted-step. In particular, both nodal
  terms are available while $t_i⩽t_J$. After the switch $s=t$ and
  both $b(p)$ and $d(p)$ vanish.
]
