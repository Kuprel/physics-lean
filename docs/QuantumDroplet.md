# A bounded quantum field for the oscillator dictionary

**Scope.** The two [oscillator Hilbert spaces](OscillatorDictionary.md)
and their Hamiltonians are fixed independently. The result concerns the
linear occupation field in the [droplet calculation](DropletDictionary.md).
The source chart has one time coordinate, two real plane coordinates and
one log-height coordinate. It describes neither a general string source
nor an arbitrary local four-dimensional Yang–Mills operator.

## From traces to point measurements

Let \(\Delta\) be the matrix Laplacian. On the polynomial core use
[the following recursion](../lean/math/NormalTraces.lean) before removing the center.

\[
 J_{a,0}f=\operatorname{Tr}(Z^a) f,\qquad
 J_{a,b+1}=\frac{[\Delta,J_{a+1,b}]-a(a+1)J_{a-1,b}}{2(a+1)} .
\]

The last term vanishes for \(a=0\). Multiplying the diagonal restriction
by the Vandermonde intertwines these operators with
\(\sum_i X_i^a\partial_i^b\). A [finite Taylor expansion](../lean/math/CoordinateTaylor.lean)
evaluates one variable. A [truncated reproducing kernel](../lean/math/MatrixProbe.lean)
pairs the result against the bra. Each cutoff uses the corresponding
polynomial's total degree plus \(N-1\). The [final projection](../lean/math/MatrixCompression.lean)
removes the trace component while preserving every traceless test pairing.
After multiplication by the Gaussian the [matrix element](../lean/math/MatrixSymbol.lean)
agrees with the fermionic transition density at every point.

Pauli exclusion and [Cauchy–Schwarz](../lean/math/HusimiBound.lean) bound each
matrix element by the product of the vector norms. [Riesz representation](../lean/math/DenseEffect.lean)
therefore yields a unique [positive contraction](../lean/math/OccupationEffect.lean)
on each completion. Polarizing the Gaussian by replacing \(|z|^2\)
with \(\bar z w\) gives a [complex derivative estimate](../lean/math/HusimiPolarization.lean).
Before rescaling, the change in the [operator norm](../lean/math/OccupationContinuity.lean)
is bounded by \(2e^2|w-z|\) for \(|w-z|\le1\), uniformly in \(N\).

## A source on the upper half-space

Write \(A_N(z)\) for a plane measurement at \(\sqrt N z\) and
\(p=(x,s)\), \(y=e^s\). All spatial integrals use \(d^2x\,ds\)
in the source chart and \(d^2z\) on the plane. Use the normalized
[positive kernel](../lean/math/UpperExtension.lean)

\[
 P(p,z)=\frac{y^2}{\pi(|z-x|^2+y^2)^2},\qquad
 B_N(p)=\int P(p,z) A_N(z)\,d^2z.
\]

The [two bulk operators](../lean/math/QuantumDroplet.lean) are continuous
positive contractions. For any smooth compact complex spacetime
source \(J(t,p)\) the matrix drive uses the [induced plane current](../lean/math/DropletSource.lean)
\(j(t,z)=\int P(p,z)J(t,p)\,dp\). It preserves the integral and
decreases or preserves the spatial \(L^1\) norm. The fermion drive uses
\(J\) directly against \(B_N\). Fubini applies in operator norm.

Conjugate the spatial integral by the respective free evolution and
multiply by \(-i\). The [vector Dyson series](../lean/math/ScatteringResponse.lean)
sums the time-ordered evolution. Compact time support makes the outgoing
interaction-picture vector eventually constant as the integration window
grows. The [exact unitary](../lean/math/DropletDuality.lean) identifies these
vectors for every initial state. In particular the two normalized vacuum
functionals agree at every positive rank.

## Fluctuations and response at large rank

Let \(D\) be the indicator of the unit disk, \(u_N\) the mean plane
occupation and \(d_N=e^{-N}N^N/N!\). The [binary estimate](../lean/math/EffectVariance.lean)
gives \(\|(A_N(z)-D(z))\Omega_N\|^2\le|u_N(z)-D(z)|\).
It gives [exponential decay off the rim](../lean/math/OccupationLimit.lean).
In the interior the classical value \(b(p)=\int P(p,z)D(z)\,d^2z\)
is strictly between zero and one. [Averaging the vector error](../lean/math/UpperVariance.lean)
and using \(\int |u_N-D|=2\pi d_N\) gives

\[
 \|(B_N(p)-b(p))\Omega_N\|^2 \le 2d_N/y^2.
\]

The [ordered product estimate](../lean/math/EffectProducts.lean) adds the
individual vector errors and is uniform in the times. All fixed vacuum
correlations of this field at positive heights factorize in the limit.
For any fixed smooth compact \(J\), a [differential inequality](../lean/math/ScatteringLimit.lean)
with [rank-independent constants](../lean/math/SpatialLimit.lean) also yields the
[full limit](../lean/math/DropletResponse.lean)

\[
 Z_N(J) \longrightarrow \exp\!\left(-i\int dt\int dp\,J(t,p)b(p)\right).
\]

The outgoing vector tends in norm to that scalar times its own vacuum
in each rank's space. The scalar need not have modulus one for complex
sources. A [smooth compact calibration](../lean/math/DropletCalibration.lean)
has limiting response \(-1\). The [regression checks](../lean/checks/CheckQuantumDroplet.lean)
use the same predicate as U23 with the oscillator data.

The kernel is a choice of linear observable motivated by
[Lin, Lunin and Maldacena](https://arxiv.org/abs/hep-th/0409174).
The proof supplies no quantization of the nonlinear metric, no flux
quantization and no construction of the complete interacting theories.
