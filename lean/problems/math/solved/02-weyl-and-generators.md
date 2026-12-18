# 2. The canonical representation and its generators

`uncertainty-relation`

Let $E$ be a finite-dimensional real Euclidean space. Take the inner
product on complex Hilbert spaces to be linear in the second argument.
Write physical momentum displacement as $2\pi\hbar p$. This change of
variables is invertible for every fixed $\hbar\ne0$. The symmetric Weyl
relations become, for $z=(q,p)$ and $w=(r,s)$,

$$
W(z)W(w)=e^{i\pi\sigma(z,w)}W(z+w),\qquad
\sigma(z,w)=p\cdot r-q\cdot s.
$$

Here $W(0)=I$ and $W(z)^*=W(-z)$. Regularity gives strong continuity
on each coordinate line. Writing $W$ as a finite product of the coordinate
groups times a continuous scalar phase gives joint strong continuity
by the triangle inequality and unitarity. Use Lebesgue measure in
orthonormal coordinates throughout.

## A Gaussian vector in every representation

Put $g(z)=e^{-\pi |z|^2/2}$ and $Pv=\int g(z)W(z)v\,dz$. This vector
integral converges in norm with bound $\|g\|_1\|v\|$. The substitution
$z\mapsto-z$ gives $P=P^*$. For every $a$ one has

$$
P W(a) P=g(a)P .
$$

Indeed the integral for the left side acting on $v$ has norm majorant
$g(z)g(w)\|v\|$. Set $b=z+a+w$ and $u=z-(b-a)/2$. These are translations
and a change of order of integration with absolute Jacobian one. The
integrand becomes

$$
e^{-\pi|b-a|^2/4}
e^{-\pi|u|^2+i\pi\sigma(u,b+a)} W(b)v .
$$

For the phase use
$\sigma(z,a)+\sigma(z+a,w)=\sigma(u,b+a)$.
Since $(q,p)\mapsto(p,-q)$ is orthogonal, the integral of the second
exponential over $u$ is $e^{-\pi|b+a|^2/4}$ by the Fourier transform
of the Gaussian. Multiplication gives $g(a)g(b)$, as claimed.

Thus $P^2=P$. It is nonzero on any nonzero representation. Otherwise
for any $v$, the integral

$$
W(-a)PW(a)v=\int e^{-2\pi i\sigma(a,z)}g(z)W(z)v\,dz
$$

would vanish for every $a$. Nondegeneracy of $\sigma$ gives all
frequencies. Fourier inversion at zero for this continuous integrable
function with zero transform gives $v=0$ (one may take each scalar
matrix element first). Choose a unit vector $\Omega$ in the range.
Compression now gives $\langle\Omega,W(a)\Omega\rangle=g(a)$.
In an irreducible representation its orbit has dense span since the
closed span is invariant and contains $\Omega$.

## Identification with the Schrödinger model

On $L^2(E)$ put

$$
(S(q,p)f)(x)=e^{2\pi i p\cdot(x-q/2)}f(x-q).
$$

Translation preserves measure and the multiplier has modulus one.
Multiplying the two phases gives the displayed Weyl relation, including
the inverse $S(-q,-p)$. Strong continuity follows first on smooth
compactly supported functions by dominated convergence and then on
$L^2$ by density. For $d=\dim E$ the vector
$\phi(x)=2^{d/4} e^{-\pi |x|^2}$ satisfies

$$
\langle\phi,S(q,p)\phi\rangle
=2^{d/2}e^{-\pi |q|^2/2}
\int e^{-2\pi|y|^2+2\pi i p\cdot y}\,dy=g(q,p)
$$

by $y=x-q/2$. In particular it has norm one. Orthogonality of $h$
to all $S(0,p)\phi$ forces the Fourier transform of $\bar\phi h$
to vanish. This product is in $L^1$ by Cauchy–Schwarz and in $L^2$
since $\phi$ is bounded. Plancherel and $\phi>0$ imply $h=0$.
Thus this orbit too is total.

The two orbits have the same Gram matrix
$e^{-i\pi\sigma(z,w)}g(w-z)$. Mapping $W(z)\Omega$ to $S(z)\phi$
therefore preserves the norm of each finite linear combination, so is
well defined and extends to a surjective isometry. The Weyl relations
give intertwining on the orbit and hence everywhere. This proves
uniqueness. It also gives irreducibility of the model directly by the
following argument. A nonzero invariant closed subspace contains a
unit vector in the range of its own Gaussian projection. In the model
$P$ has range $\mathbb C\phi$, because $P\phi=\phi$ and
$PS(z)\phi=g(z)\phi$ on a total family. Thus the subspace contains
$\phi$ and its entire orbit.

## Domains and closure

For $v\in E$ let $Q_v f=(v\cdot x)f$ and $P_v f=-i\hbar\partial_v f$
on $\mathcal S(E)$. Use the unitary Fourier transform with kernel
$e^{-2\pi i x\cdot\xi}$. On these tests, $\mathcal F P_v\mathcal F^{-1}$
is multiplication by $2\pi\hbar\,v\cdot\xi$.

For a real linear multiplier $m$, the maximal multiplication operator
$M_m$ on $\{f\in L^2:mf\in L^2\}$ is self-adjoint. It is symmetric by
integration. If $h$ is in the adjoint domain with image $k$, testing
against every $L^2$ function supported on each bounded ball gives
$k=mh$ there, hence everywhere almost surely. Its graph norm is the
$L^2$ norm with weight $1+|m|^2$. Truncation to balls followed by
smooth compactly supported approximation in a slightly larger ball
converges in that norm because the weight is bounded there. Thus
$\mathcal S$ is a core. Applying this first to $v\cdot x$ and then
to $2\pi\hbar\,v\cdot\xi$, and using $\mathcal F\mathcal S=\mathcal S$,
gives essential self-adjointness of both restrictions.

In position space the second maximal domain is exactly
$\{f\in L^2:\partial_v f\in L^2\text{ weakly}\}$. Indeed the distribution
identity $\mathcal F(\partial_v f)=2\pi i(v\cdot\xi)\widehat f$ and
Plancherel give both implications since $\hbar\ne0$. Equivalently a
pair $(f,k)$ is in the closed momentum graph precisely when
$\langle P_v u,f\rangle=\langle u,k\rangle$ for every Schwartz $u$.
Compactly supported smooth tests suffice by smooth cutoff approximation
in the Schwartz topology.

Finally $e^{-itM_m}$ multiplies by $e^{-itm}$. On the maximal domain
its strong derivative at zero is $-iM_m$ by dominated convergence
using $|e^{-itm}-1|\le |tm|$. Conversely any convergent difference
quotients have a subsequence converging almost everywhere, identifying
the derivative and forcing $mf\in L^2$. Consequently the position
group multiplies by $e^{-itv\cdot x}$ and the momentum group sends
$f(x)$ to $f(x-t\hbar v)$, by the Fourier translation identity. Taking
$t=a/\hbar$ gives displacement $av$ in physical units.

## Lean

* [Gaussian kernel](../../../math/WeylGaussian.lean) and
  [operator compression](../../../math/WeylProjection.lean) establish the
  nonzero projection. [Gram extension](../../../math/WeylEquivalence.lean)
  identifies any two regular irreducible systems.
* [The concrete model](../../../math/WeylSchrodinger.lean) and
  [Stone–von Neumann](../../../math/StoneVonNeumann.lean) prove the Weyl
  law, strong continuity and irreducibility on Euclidean $L^2$. The formal
  proof of irreducibility uses a second argument. If $h$ is orthogonal to
  the orbit of $u$, Fourier injectivity gives $\overline{u(x-q)}h(x)=0$
  for almost every $x$ at each $q$. Fubini interchanges the two almost
  everywhere quantifiers. A single $x$ with $h(x)\ne0$ outside the
  exceptional set would then force $u=0$ almost everywhere.
* [Scaled coordinates](../../../math/WeylScale.lean) proves the
  result for every nonzero real scale starting with continuity along
  lines. [Canonical units](../../../physics/CanonicalUnits.lean) applies
  it to the reduced Planck constant from the project's C2 input.
* [Canonical domains](../../../math/CanonicalDomains.lean) uses the
  invariant-core theorem for both graph closures. It gives the maximal
  position graph, the weak derivative graph in Schwartz tests and
  the phase and translation formulas on all of $L^2$.
