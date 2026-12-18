# 10a. Wave operators and the first Born term

`schrodinger-wave-equation`, first bullet

Let $s,m>0$, $c=s^2/(2m)$, $H_0=-c\Delta$ and $H=H_0+\lambda V$ on
$L^2(\mathbb R^3)$ with $V$ real, smooth and compactly supported. The
parameter $s$ is the freely chosen scale in the differential operator.
Use the time parameter of $\exp(-itH)$. A common positive rescaling of
time leaves the two wave limits unchanged. The [SI specialization](../../../physics/SchrodingerUnits.lean)
proves both limits with $t/\hbar$ in the two unitary groups.

## Existence at arbitrary real coupling

Write $F(t)=e^{-itH_0}$, $G(t)=e^{-itH}$ and $B=\lambda V$. The bounded
perturbation construction gives $D(H)=D(H_0)$ and

$$
\frac{d}{dt}G(-t)F(t)u=iG(-t)BF(t)u.
$$

The interaction-picture integral equation gives this strong derivative
for every $u$. For a dense family take packets with transforms
$e^{-|\xi|^2+2\pi i a\cdot\xi}$. Orthogonality to all such packets
forces the Fourier transform of an $L^1$ product with the nonvanishing
Gaussian to vanish. Injectivity and Plancherel give totality.

Free propagation changes the Gaussian width to
$z=1+itc(2\pi)^2$. Fourier inversion gives a prefactor of modulus
$(\pi/|z|)^{3/2}$ multiplying a translated Gaussian of modulus at
most one, since $\mathrm{Re}(1/z)>0$. Hence
$\|BF(t)u\|_2\le \|B\|_2 C_c(1+|t|)^{-3/2}$ on these packets, where
$\|B\|_2$ here denotes the $L^2$ norm of the multiplying function.
Integrating the derivative gives Cauchy limits at both ends of the
line. The operators $G(-t)F(t)$ are isometries, so the two limits
extend by density to all of $L^2$.

Lean proves the [strong extension](../../../math/StrongIsometryLimit.lean),
[Cook criterion](../../../math/CookCriterion.lean),
[totality](../../../math/FourierPackets.lean),
[decay](../../../math/GaussianDispersion.lean) and
[wave operators](../../../math/ShortRangeScattering.lean).

## Outgoing solution and normalization

Put $p=|k|>0$, $a=\lambda m/(2\pi s^2)$, $e_k(x)=e^{ik\cdot x}$ and
$g_p(x)=e^{ip|x|}/|x|$. The distributional identity is
$(-\Delta-p^2)g_p=4\pi\delta_0$. To see the boundary value, pair
$e^{-z|x|}/|x|$ with Schwartz functions in the right half-plane.
The integrand is dominated by $|\phi(x)|/|x|$ and the derivative by
$|\phi(x)|$. The screened Poisson identity for positive real $z$
extends by analyticity. Letting $z\to-ip$ from the right gives the
claimed identity. Translation and Fubini now apply it to compact
continuous densities. Absolute integrability follows by splitting
at distance one and using the supremum and $L^1$ norms of the test
function.

Solve $u=V(e_k-a g_p*u)$ on bounded continuous functions with support
in a ball of radius $R$ containing the support of $V$. One may cut the
kernel off at $2R$ in this equation. Its convolution has norm bounded
by $M=\int_{|x|<2R}|x|^{-1}dx$. With $D=M\|V\|_\infty$, choose
$|\lambda|$ small enough that $|a|D\le1/2$. The contraction theorem
gives a unique solution, with

$$
\|u\|_\infty\le2\|V\|_\infty,\qquad
\|u-Ve_k\|_\infty\le2|a|D\|V\|_\infty .
$$

The untruncated equation defines $\psi=e_k-a g_p*u$ everywhere.
Since $u=V\psi$ and $4\pi c a=\lambda$, it satisfies
$(-c\Delta+\lambda V)\psi=cp^2\psi$ in Schwartz tests. Uniqueness
is for the outgoing Lippmann–Schwinger equation.

## Far field and error

For a unit vector $n$, $|rn-y|-r\to-n\cdot y$ and
$r/|rn-y|\to1$. On $|y|<R$ the ratio is bounded by 2 once $r>2R$.
Dominated convergence yields the scattering amplitude at $k'=pn$,

$$
f(k',k)=\lim_{r\to\infty}re^{-ipr}(\psi(rn)-e_k(rn))
       =-a\int e^{-ik'\cdot y}u(y)\,dy .
$$

Replacing $u$ by $Ve_k$ costs at most
$2|a|^2\,\mathrm{vol}(B_R)D\|V\|_\infty$. This gives

$$
f(k',k)=-\frac{\lambda m}{2\pi s^2}
 \int e^{i(k-k')\cdot y} V(y)\,dy+O(\lambda^2)
$$

with the same constant in every direction.

Lean proves the [kernel bounds](../../../math/BornKernel.lean),
[contraction estimate](../../../math/BornSolution.lean),
[far-field limit](../../../math/FarField.lean),
[uniform remainder](../../../math/BornEstimate.lean),
[point source](../../../math/HelmholtzKernel.lean),
[convolution equation](../../../math/HelmholtzSource.lean) and
[combined stationary scattering theorem](../../../math/BornScattering.lean).
