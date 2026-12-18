# 10b. Hermite basis and motion of a Gaussian

`schrodinger-wave-equation`, second bullet

Use $s,m,\omega>0$ and put $a=m\omega/s$. On the Schwartz space of
the line take $Xf(x)=xf(x)$ and $Df=f'$. Write $R=aX-D$ and $L=aX+D$.

## Construction and completeness

Set $h_0(x)=\exp(-ax^2/2)$ and $h_{n+1}=Rh_n$. These functions are
Schwartz. More generally every derivative of
$C\exp(Ax^2/2+Bx)$ is a polynomial multiple of the packet. For
$\mathrm{Re}(A)<0$, completing the square bounds the absolute value
times $e^{d|x|}$ for every real $d$. This controls every polynomial
weight. The product rule gives the Rodrigues formula
$h_0 h_n=(-1)^n D^n e^{-ax^2}$.

Integration by parts makes $R$ and $L$ formal adjoints. From
$[D,X]=1$ we obtain $[L,R]=2a$, $Lh_0=0$ and
$Lh_{n+1}=2a(n+1)h_n$. Hence $RLh_n=2an h_n$.
Symmetry gives orthogonality and
$\|h_n\|^2=(2a)^n n!\|h_0\|^2>0$. Moreover

$$
H=-\frac{s^2}{2m} D^2+\frac{m\omega^2}{2}X^2
  =\frac{s^2}{2m}(RL+a),\qquad
H h_n=s\omega(n+1/2)h_n .
$$

If $f$ is orthogonal to every $h_n$, then it is orthogonal to every
$X^r h_n$ by $2aX=R+L$ and induction on $r$. All moments of
$g=\overline{h_0}f$ vanish. Each $e^{d|x|}g$ is integrable by
Cauchy–Schwarz since $e^{d|x|}h_0$ is square-integrable. Thus the
series for $e^{zx}$ integrates absolutely against $g$ and its integral
vanishes for every complex $z$. Imaginary $z$ give the zero Fourier
transform, so $g=0$ almost everywhere. Since $h_0>0$ this forces
$f=0$. The normalized functions $b_n=h_n/\|h_n\|$ form a Hilbert basis.

In this basis take the self-adjoint real multiplier with eigenvalues
$E_n=s\omega(n+1/2)$ and domain $\sum E_n^2 |f_n|^2<\infty$. By
symmetry and the eigenfunction equation it agrees with $H$ on every
Schwartz test. Finite Hermite sums form a core by graph-norm truncation,
so it equals the closure of $H$. Lean uses the invariant-core theorem
for the same conclusion. Evolution $U_t$ has coefficients
$e^{-it E_n/s}f_n$. Thus for every $f\in D(H)$ and $g=Hf$ we obtain

$
HU_t f=U_t g,\qquad \frac{d}{dt}U_t f=-\frac{i}{s}U_t g
$

in the Hilbert space norm. The first identity follows coefficient by
coefficient. The generator graph of $U$ has second component $g/s$,
which gives the derivative at zero. Translating in time gives the
derivative for all $t$. Every packet above is Schwartz, so this strong
equation holds for all of them.

## Rotation on the common domain

Let $q=Xf$ and $p=Pf$ with $P=-isD$ in the closed graphs. In the weak
pairing against $\phi$, moving $R$ to the right gives $a q+i p/s$.
Moving $L$ gives $a q-i p/s$. The same identities after evolution are

$$
a X U_t f \pm i P U_t f/s=e^{\mp i\omega t}U_t(aq\pm i p/s).
$$

To justify the domains, first test against $b_n$. Raising goes up
one index and lowering goes down one, with $Lb_0=0$. The phase ratios
are exactly the displayed factors. For any Schwartz $\phi$, Parseval
expands $\langle R\phi,U_t f\rangle$ and
$\langle L\phi,U_t f\rangle$ in absolutely summable series. Moving the
operator onto $b_n$ in each coefficient shifts the index and proves
the same weak identities against $\phi$. The closed graph tests for
$X,P$ then give the two vectors on the left. Adding and subtracting,

$$
X U_t f=U_t(q\cos\omega t+p\sin\omega t/(m\omega)),\qquad
P U_t f=U_t(p\cos\omega t-m\omega q\sin\omega t).
$$

Unitarity gives the classical orbit for both means, and the exact
variance $\mathrm{Var}_f(X\cos\omega t+P\sin\omega t/(m\omega))$
for the evolved position.

## Why the packet stays Gaussian

A normalized Gaussian has both moments finite. By the
[sharp uncertainty theorem](09-uncertainty.md), its two centered
vectors are complex-linearly dependent. Real rotation and unitary
transport preserve that dependence. The evolved centered position
is nonzero by the commutator identity, so the equality criterion
gives a Gaussian at every time. Normalization and rescaling extend
preservation to every nonzero packet.

Lean proves [Schwartz decay](../../../math/GaussianSchwartz.lean),
[ladder identities](../../../math/HermiteLadder.lean),
[Rodrigues and normalization](../../../math/HermiteRodrigues.lean),
[completeness](../../../math/HermiteMoments.lean),
[discrete spectral evolution](../../../math/DiscreteEvolution.lean),
[the eigenbasis](../../../math/HermiteBasis.lean),
[graph closure](../../../math/OscillatorCore.lean),
[weak testing](../../../math/HermiteShift.lean),
[rotation](../../../math/OscillatorRotation.lean) and
[packet motion](../../../math/OscillatorPackets.lean).
The [SI applications](../../../physics/SchrodingerUnits.lean)
specialize both parts of problem 10 to $s=\hbar$.
