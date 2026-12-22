# Interior probes of the scalar sector

The [scalar two-point calculation](ScalarModes.md) extends to a driven
experiment in a restricted model. For the scalar modes use the vacuum
and normalized one-particle wave functions. For the matrix oscillator
use the vacuum and [normalized traces orthogonal to products](SingleTrace.md).
The observable at a point is a [self-adjoint transition](../lean/math/PacketTransition.lean)
between the vacuum and a linear combination of those states. It has
rank at most two and annihilates states orthogonal to both vectors.

## Finite ranks

The [spatial chart](../lean/math/PacketChart.lean) uses two real coordinates
\(a,b\) and one angle \(\psi\) on its real cover. Write
\(x=(1+e^a)^{-1}\), \(y=(1+e^b)^{-1}\) and \(z=\sqrt{xy}\,e^{i\psi}\).
These waves are constant on both three-spheres. Time dependence comes
from the free evolution. A source is a smooth compactly supported
complex density in \(t,a,b,\psi\).

The outgoing vector from one application to the vacuum has coefficients
\[
 \frac{k+1}{4\sqrt{k}} z^k,\qquad 2\le k\le N.
\]
The rank factor multiplying the [original vector](../lean/math/ChiralPacket.lean)
cancels the inverse rank in its kinetic normalization. The same
[unitary](../lean/math/PacketTransport.lean) matches these independently
specified transitions, the vacuum and the free time evolutions. It
matches the [outgoing vector and vacuum amplitude](../lean/math/PacketDictionary.lean)
for every current, including all orders of the Dyson series. Both
amplitudes are one at zero source.

## Infinite tower

The uncapped scalar experiment uses the entire series starting at two.
The transition vectors converge [uniformly on compact sets](../lean/math/PacketUniform.lean)
by a geometric majorant. The projection of the current support onto the
spatial chart is compact, hence maps inside some closed disk of radius
strictly below one. The pointwise operators can grow near the edge.

[Stability](../lean/math/SpatialContinuity.lean) of the driven equation and
[isometric transport](../lean/math/SpatialEmbedding.lean) imply the
[large-rank limit](../lean/math/PacketLimit.lean). For every fixed current, the
outgoing matrix states, carried back and included in the full scalar
Fock space, converge in norm to the uncut outgoing state. The normalized
vacuum amplitudes converge as well.

## One local source can still separate all the ranks

For a real test shape \(g\) let \(c_2\) be the coefficient of \(s^2\)
in the vacuum amplitude at source \(sg\). Let \(v_1\) be the coefficient
of \(s\) in the outgoing vector. The [first two evolution equations](../lean/math/ResponseSecond.lean)
give \(2\operatorname{Re} c_2=-\|v_1\|^2\).
The [first-order amplitudes](../lean/math/SpatialExcitation.lean) are spacetime
integrals. Every single-mode integrand before smearing is nonzero at
every point of this chart. A [smooth test](../lean/math/PacketAmplitudes.lean)
in any open patch can excite all of them simultaneously. Each higher
cutoff adds orthogonal components, so the real quadratic coefficient
[decreases strictly](../lean/math/PacketLoss.lean).

Analyticity in strength yields [one arbitrarily small real current](../lean/math/PacketRank.lean)
in the patch that distinguishes every pair of finite ranks and the
infinite limit. The [checks](../lean/checks/CheckPacketSources.lean) compare
the results with the U23 predicate. The test is existential and
requires exact complex readings. No fixed positive error tolerance
suffices to distinguish arbitrarily large ranks.

The cutoff and the class of transitions are modeling choices. This
comparison leaves the dynamics of interacting type IIB theory, the
microscopic boundary operators and physical source matching in
[U23](../todo.txt) open.
