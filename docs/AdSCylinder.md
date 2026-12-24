# Global AdS₅ and the four-dimensional cylinder

A boundary scalar of dimension $\Delta$ has descendants with energy
$E=\Delta+\ell+2n$. Does a wave in the interior predict how strongly
each one contributes to a two-point measurement? In this linearized
calculation the answer is yes. Only the overall normalization at one
level needs to be fixed. We use unit radii, the probability measure on
the three-sphere and the positive-frequency, log-free radial family.

## The radial normalization

Write $p=\Delta-2\ge0$, with $p,n,\ell$ integers, and $x=\cos^2\rho$.
The [bulk solution](../lean/math/AdSKleinGordon.lean) with leading
coefficient one is
\[
 f(x)=x^{\Delta/2}(1-x)^{\ell/2} P_n^{b,a}(x),
 \qquad b=p+1,\quad a=\ell+2.
\]
Here $P(0)=1$. The squared mass is $\Delta(\Delta-4)$. The two
factors of the radial current and measure are $2E$ and
$\tfrac12 x^{-2}(1-x)\,dx$. Their product gives the norm
\[
 M_{pn\ell}=E\int_0^1 x^{-2}(1-x) f(x)^2\,dx.
\]
This integral is the definition used by Lean.

For $J_n(b,a)=\int_0^1 x^{b-1}(1-x)^{a-1}P_n^{b,a}(x)^2\,dx$,
[differentiating the coefficients](../lean/math/AdSJacobiMass.lean) gives
\[
 (P_{n+1}^{b,a})'=-\frac{(n+1)(n+a+b)}{b}P_n^{b+1,a+1}.
\]
[Green's identity](../lean/math/AdSGreen.lean) and the wave equation
therefore give $J_{n+1}(b,a)=(n+1)(n+a+b)J_n(b+1,a+1)/b^2$.
The boundary flux vanishes for both parameters positive. Iterating down to a
[beta integral](../lean/math/D3Beta.lean) proves
\[
 M_{pn\ell}^{-1}=\binom{n+p}{p}\binom{n+p+\ell+1}{p}.
\]
At the double root $\Delta=2$ every norm is exactly one. At
$(\Delta,n,\ell)=(4,2,1)$ it is $1/90$.

## The independent coefficient calculation

Let $t$ be the cosine of the angular separation and $q$ the radial time
ratio. The boundary input is the unit-normalized conformal two-point
function $[q/(1-2qt+q^2)]^\Delta$. Choose $x+y=2qt$, $xy=q^2$
for the two variables of its binomial expansion. Write $B_r(a)=
\binom{a+r}{r}$. Remove $q^\Delta$ and multiply by $\Delta-1$.
The coefficient of $x^a y^b$ is
$(p+1)B_{p+1}(a)B_{p+1}(b)$.

For $a=n+\ell$ and $b=n$, subtract the adjacent coefficient at
$(a+1,b-1)$, using zero when $b=0$. The
[binomial identities](../lean/math/CylinderSeries.lean) give
$(\ell+1)B_p(n)B_p(n+\ell+1)$. Telescoping reconstructs every original
coefficient. Thus the boundary answer is exactly $(\ell+1)/M_{pn\ell}$
in the scaled convention. The [checks](../lean/checks/CheckAdSKleinGordon.lean)
include the factor $180$ at $(4,2,1)$.

## Summing all levels

The [regrouping](../lean/math/CylinderKernel.lean) sends a monomial of
angular degree $\ell$ and radial index $n$ to exponents
$(n+i,n+\ell-i)$ for $0\le i\le\ell$. Its inverse subtracts the radial
index from each exponent. The sum of the absolute values over each
finite group is the absolute value of the original coefficient times
the norm of its monomial. This proves absolute convergence for
$|x|,|y|<1$. There is no angular division at either endpoint.

With $x=q e^{i\theta}$, $y=q e^{-i\theta}$ and $t=\cos\theta$, the
[character recurrence](../lean/math/CylinderZonal.lean) gives
$\sum_{i=0}^\ell x^iy^{\ell-i}=q^\ell U_\ell(t)$.
Set $s_{pn\ell}=M_{p00}/M_{pn\ell}$, where the lowest radial norm
is $M_{p00}=1/(p+1)$. The [sum theorem](../lean/math/AdSCylinderSum.lean)
proves, for every complex $|q|<1$ and $-1\le t\le1$,
\[
 \sum_{n,\ell\ge0} s_{pn\ell}(\ell+1)U_\ell(t)q^{2n+\ell+p+2}
 = \left(\frac{q}{1-2qt+q^2}\right)^{p+2}.
\]
The [tests](../lean/checks/CheckAdSCylinderSum.lean) include the two
endpoints. The open disk leaves a time separation or a regulator.
The formula alone does not justify a pointwise limit on the unit circle.

This computes relative weights for a prescribed conformal scalar and
the [linearized bulk equations](ScalarModes.md). Establishing those
inputs and the higher correlation functions in the two interacting
theories is part of [U23](U23Roadmap.md).

## Two Hilbert space constructions

Represent $S^3$ by unit quaternions with Haar probability measure.
For $x\in S^3$ write $A_{\ell,x}(y)=U_\ell(x\cdot y)$. The
[projection theorem](../lean/math/CylinderProjection.lean) extends
the integral identity for exponential weights to continuous functions
of the angular cosine. Its proof approximates a continuous function
on $[e^{-2},1]$ by polynomials after changing variables to $e^{t-1}$.
The [addition formula](../lean/math/CylinderHarmonics.lean) gives
\[
 \langle A_{\ell,x}, A_{j,y}\rangle =
 \mathbf{1}_{\ell=j}\frac{U_\ell(x\cdot y)}{\ell+1}.
\]
In particular each axis vector has norm one.

An insertion has coordinates $(z,x)$ with $|z|<1$. Remove the common
lowest time power so the creation vector also exists at $z=0$.
In the [bulk construction](../lean/math/CylinderPackets.lean), component
$(n,\ell)$ is $z^{2n+\ell}\sqrt{s_{pn\ell}}(\ell+1)A_{\ell,x}$.
A boundary constituent has only the component index $\ell$, with vector
$z^\ell\sqrt{\ell+1} A_{\ell,x}$. Use any orthonormal basis of this
one-constituent space to form the [symmetric tensor](../lean/math/CylinderPowers.lean)
of $\Delta$ identical copies. Lean verifies the exchange relation and
the inner product in the word Hilbert space.

With $q=\bar z w$, each construction gives the same inner product
$(1-2q x\cdot y+q^2)^{-\Delta}$. The bulk adds a one-dimensional vacuum
summand. The boundary vacuum is the empty word. They have norm one
and are orthogonal to every excited packet, including the center.
The [checks](../lean/checks/CheckCylinderPowers.lean) cover the actual
Hilbert vectors and their matrix elements.

## Time and sources

For each real time $a$, translate the preparation by replacing $z$ by
$e^{-ia}z$ and multiplying the excited packet by $e^{-i\Delta a}$.
The vacuum stays fixed. Thus a bulk mode carries the phase of energy
$\Delta+2n+\ell$. The [stationarity proof](../lean/math/CylinderDynamics.lean)
uses the nonvanishing denominator throughout the disk to establish
continuity for all real translations.

The [extension argument](../lean/math/PacketFamily.lean) works on each
closed span of preparations. The unique linear isometry fixed there
by its action on the preparations is onto the other closed span. It
intertwines the two strongly continuous groups, hence the entire
Hamiltonian graphs. This includes both directions of domain membership.

The [dictionary](../lean/math/CylinderDictionary.lean) uses any finite
list of transitions $|i\rangle\langle j|$ between preparation vectors.
Each can be driven by its own smooth compactly supported complex function
of time. The vacuum functionals agree and equal one for the silent
source. These [checks](../lean/checks/CheckCylinderDictionary.lean)
have no cutoff in radial or angular momentum. The observables are
bounded. Arbitrary local fields at spacetime points, the entire
multi-particle Fock space and interacting gauge or string dynamics
are outside this theorem.

## Two clocks

A spin with amplitudes $a,b$ is represented by $a$ times the vacuum
plus $b$ times the packet at $z=0$. In both spaces the [clock
theorem](../lean/math/CylinderClock.lean) proves that the amplitudes
after time $u$ are $a,b e^{-i\Delta u}$ and that the vector is in
the domain of the Stone generator. Its energy expectation is
$\Delta |b|^2$.

Use the dimensions 3 and 4. Read the first clock at $\tau/4$ and
the second at $\eta/4$. The auxiliary model supplies proper time
$\tau$ and conformal time $\eta$. At scale $a$ use the sum of the
two generator expectations divided by $4$ and $4a$, respectively.
At fixed states, dividing by volume gives density and differentiating
the energy with respect to volume gives minus the pressure.
[These computations](../lean/physics/CylinderStress.lean) agree exactly
with the [two-spin model](QuantumFeedback.md) at every time. The
conversion between times and the calibrated response of a homogeneous
expanding universe are supplied. This universe is separate from the
AdS background used to calculate the spectrum.

Use excited populations $24/25$ and $7/25$. At the first event suppose
$0<\eta_s\le\pi$ and $\tau_s\le4\pi/3$. At the second suppose
$0\le\eta_t\le\pi$. Boundary returns of $499/625$ for the light
clock and $577/625$ for the rest clock at the first event, then
$247/625$ for the light clock at the second, force a rest return of
**601/625 on both sides**. They also determine the coupling $75/\pi^2$,
the scale $19/3$ and the scalar curvature $1458/(6859\pi^2)$ at
the second event.

The [forecast and existence theorems](../lean/physics/CylinderForecast.lean)
include a nonzero tolerance. If the three inputs are each within
$1/1000$ of those values, the fourth lies in $[594/625,608/625]$.
Holding the scale at one gives at most $578/625$. The
[axiom checks](../lean/checks/CheckCylinderForecast.lean) include
both the exact and the interval claims.

## Recovering an equal-time slice

Use real packet parameters $0\le r,s<1$ and unit quaternions $x,y$.
The [normalization argument](../lean/math/CylinderBorn.lean) proves
that the packets are nonzero, then computes the squared absolute
inner product of the two unit vectors. It is
\[
 P=\left(\frac{1-2rs\,x\cdot y+r^2s^2}{(1-r^2)(1-s^2)}\right)^{-2\Delta}.
\]
Put $u=(T,V)=((1+r^2)/(1-r^2),2rx/(1-r^2))$ and define $v=(S,W)$
in the same way with $s,y$. These points satisfy $T^2-\|V\|^2=1$
and $T>0$. The [embedding](../lean/math/CylinderSlice.lean) puts them
on the unit AdS₅ quadric with the second time coordinate zero.
Every point of this future sheet occurs. At $r=0$ the direction
is immaterial.

Write $C(u,v)=TS-V\cdot W$. In the frame centered at $v$, the spatial
coordinates of $u$ are $V-(T+C(u,v))W/(1+S)$. The Euclidean inner
product in this frame gives the [triangle inequality](../lean/math/AdSRapidity.lean)
for $d(u,v)=\operatorname{arcosh} C(u,v)$. Every pair lies on a complete
unit-speed line. The algebraic identity $C(u,v)=2P^{-1/(2\Delta)}-1$
then recovers all distances at known $\Delta$.

For two labelled families, equality of the full probability tables
holds **if and only if** one global distance-preserving bijection of
this sheet matches every labelled pair. The [rigidity proof](../lean/math/AdSFrameRigidity.lean)
moves one point in each family to the origin. The remaining spatial
vectors have equal Gram matrices. The isometry between their spans
extends to an orthogonal map of four-space, including when the data
are degenerate. Moving back gives the desired global map. The
[certified statement](../lean/math/CylinderGeometry.lean) allows
different packet constructions on the two sides. The
[checks](../lean/checks/CheckCylinderGeometry.lean) include both
directions. The length unit is the chosen AdS radius.

## A local pulse reads the rank in the free singlet model

Take \(N\ge2\) and \(D=N^2-1\). Keep a disk label \(|z|<1\), a point
\(a\) of the three-sphere and a pulse area \(u>0\) fixed. The packet
\(x\) at that point has \(\|x\|^2=(1-|z|^2)^{-2}\). When \(z\ne0\),
different angular points give different one-particle packets.

[The current](../lean/math/CylinderLocalSource.lean) couples two legs
at the same point. Use a nonnegative smooth angular weight of Haar
integral one supported within distance \(1/(n+1)\) of \(a\). Multiply
by the imaginary pulse coefficient for the doubled packet, compressed
in time by a factor \(\epsilon_n>0\) with the area held fixed.
The scalar coefficient extends to a smooth compactly supported function
on time times the ambient quaternion space. Its time support lies
inside \([-2\epsilon_n,2\epsilon_n]\). The squared integral of the
angular weight diverges, so a uniform bound in that norm would fail.

For every \(\epsilon_n\to0\), [joint localization](../lean/math/QuadraticLocalKick.lean)
recovers the instantaneous rotation strongly on each initial vector.
One first rescales time to a common interval and proves convergence
on the dense family of finite words. On that interval packet motion
freezes as the angular integral concentrates. Uniqueness of the bounded
weak solution identifies the limit. [QuadraticSqueeze](../lean/math/QuadraticSqueeze.lean)
solves that rotation on the vacuum by testing the squeezing solution
against every word. The limiting return probability is
\[
  P_N(z,u)=\cosh\!\left(\frac{2u}
       {\sqrt{2D}\,(1-|z|^2)^2}\right)^{-D}.
\]

[The rank proof](../lean/math/CylinderLocalRank.lean) compares the two
Hilbert-space evolutions. At equal rank the return probabilities match
at every resolution. At different ranks their limits are strictly
ordered and a positive gap separates the readings at all sufficiently
fine resolutions. This experiment recovers the rank from a limiting
probability. It gives no common finite resolution for all ranks.
The result concerns the free singlet sectors with a regulated packet
label. Neither the interacting theory nor the full string dictionary
is constructed by this argument.
