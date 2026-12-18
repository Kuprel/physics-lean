# 9. Variances and Gaussian equality states on the line

`position-momentum-uncertainty`

Let $s>0$, $Qf=xf$ and $Pf=-is f'$ on their maximal domains in
$L^2(\mathbb R)$. The derivative is weak. Let $\|f\|_2=1$ and suppose
only that $q=Qf$ and $p=Pf$ belong to $L^2$. Use the inner product
linear in the second argument. Write $\mu=\langle f,q\rangle$,
$\nu=\langle f,p\rangle$ (both real), $u=q-\mu f$, $v=p-\nu f$.
The variances are $V_Q=\|u\|^2$, $V_P=\|v\|^2$ and the symmetrized
covariance is $C=\operatorname{Re}\langle u,v\rangle$.

## The form identity

The translation group $T(t)f(x)=f(x-st)$ has derivative $-ip$ at
zero. Pointwise multiplication gives $QT(t)f=T(t)q+st T(t)f$.
Using symmetry and moving a translation across the pairing gives
$$
\langle q,T(t)f\rangle
=\langle T(-t)f,q\rangle+st\langle f,T(t)f\rangle.
$$
Only $f$ is differentiated. At zero,
$-i\langle q,p\rangle=-i\langle p,q\rangle+s$.
Subtracting the real centering correction leaves
$\operatorname{Im}\langle u,v\rangle=s/2$. Consequently
$$
V_Q V_P-C^2\ \ge\ |\langle u,v\rangle|^2-C^2=s^2/4.
$$
The form is meaningful even when $QPf$ and $PQf$ are undefined.

## Equality

The nonzero imaginary part makes both centered vectors nonzero.
Cauchy–Schwarz is sharp exactly when $v=c u$ for some complex $c$.
Then $\operatorname{Im}(c)V_Q=s/2$ and $p=cq+(\nu-c\mu)f$.
In the weak sense,
$$
f'=(Ax+B)f,\qquad A=ic/s,\quad B=i(\nu-c\mu)/s.
$$
In particular $\operatorname{Re} A=-1/(2 V_Q)<0$.

Put $w(x)=\exp(-Ax^2/2-Bx)$. Testing against $w$ times a smooth
compactly supported function shows $(wf)'=0$ distributionally.
This multiplication is valid locally, with no bound on $w$ at infinity.
To see that $wf$ is constant, any smooth compactly supported test with
integral zero is a derivative of a test of the same kind, by integrating
from a point left of its support. Subtract from an arbitrary test a
fixed bump of integral one times its integral. The pairing with $wf$
is therefore the pairing with a constant. Uniqueness for locally
integrable functions gives, almost everywhere,
$$
f(x)=D\exp(Ax^2/2+Bx),\qquad D\ne 0.
$$
The real part of the exponent gives a translated decaying Gaussian,
and its imaginary part gives a phase of degree at most two.

Conversely, the classical derivative of this representative is
$(Ax+B)f$. Integration by parts on compact tests identifies it with
the weak derivative. Thus $p$ is a complex linear combination of $q$
and $f$, and centering gives $v=c u$. This proves equality. Finally
$\sqrt{V_Q}\sqrt{V_P}\ge s/2$ is sharp exactly when the determinant
is sharp and $C=0$.

The Lean proof uses [domain and translation identities](../../../math/LineCommutator.lean),
[the variance calculation](../../../math/LineVariance.lean),
[weak equations](../../../math/WeakLineODE.lean) and
[Gaussian characterization](../../../math/LineGaussians.lean).
The [SI instance](../../../physics/LineUncertainty.lean) takes $s=\hbar$.
