# Light arrivals as a quantum clock

[Interactive example](../relational/OrbitSurvey.html) · [Clock forecast](ClockForecast.md) · [Two metric functions](RadialGeometry.md) · [Lean check](../lean/checks/CheckClockArea.lean) · [Two input pairs](OneAxisSurvey.md)

A single flash can reach an orbiting laboratory many times. Some rays circle the central object in the direction of the laboratory's motion. Others circle it in the opposite direction. Start a fresh quantum probe when one image arrives and stop it when the next image of the same family arrives. A transition probability can test the resulting interval without a timestamp from another clock.

For a [worked set of uncertain clock readings](ClockForecast.md), Lean gives the following predictions for a new comparison. The receiver is near radius 9. The earlier input data include no arrival times and no angular image. Each bound holds for all starting angles in the model.

| First winding index of the pair | Gap with the motion | Probability with | Gap against the motion | Probability against |
|---|---:|---:|---:|---:|
| $n\ge1$ | 30.84–33.03 | 90.5%–97.8% | 20.97–22.37 | 34.1%–42.0% |
| $n\ge3$ | 32.54–33.03 | 96.5%–97.8% | 22.09–22.37 | 39.6%–42.0% |
| Limit, exact reference example | ≈33.01009 | ≈97.693% | ≈22.35506 | ≈41.399% |

The probability is the chance of passing a specified quantum comparison. The proof neither models the flux of photons nor estimates how easy it is to detect an image. The measurement protocol presumes a way to distinguish the two families and recognize consecutive arrivals within each. Index labels are required for the finite bounds. Their origin is specified below.

## The setup

Use [the static spherical metric](ClocksOnly.md#assumptions-and-coordinates) with $x=r^2$, time coefficient $-F(x)$ and inverse radial coefficient $d(r)F(x)$. The first prediction table assumes $d=1$ and dominant energy. The general arrival formulas below allow a positive independent $d$ with the regularity specified there.

A flash at $\sqrt h<s<\sqrt p$ travels outward through the photon sphere to a freely orbiting receiver at $o>\sqrt p$. All rays considered are in the orbital plane. At the receiver set

$$
x=o^2,\qquad a=A(x)=F'(x),\qquad Q=F(x)-xa,\qquad
\omega=\sqrt a,\qquad v=a/Q,\qquad b=A(p).
$$

The circular motion has coordinate angular speed $\omega$ and proper time increment $\sqrt Q\,dt$. The vertical oscillator has squared frequency $v$. Instability of some circular orbits is allowed in this idealization.

For a ray of energy $E$ and angular momentum $L$, the radial equation is

$$
\dot r^2=d(r)\left(E^2-L^2 F(r^2)/r^2\right).
$$

The maximum of $F(r^2)/r^2$ is $b$. [Strict passage](../lean/math/EventPassage.lean) has $L^2 b<E^2$. At equality there is a [circular ray](../lean/math/EventPassage.lean). The corresponding cap includes the boundary by convention. An equality ray on the circle cannot propagate from inside to the receiver.

Set $E=1$, write $u=|L|<1/\sqrt b$, and take $V=\sqrt{1-u^2F(r^2)/r^2}$. The [angular advance and travel time](../lean/math/EventRadialTravel.lean) are

$$
\Phi(u)=\int_s^o\frac{u\,dr}{r^2\sqrt{d(r)}V},
\qquad T(u)=\int_s^o\frac{dr}{F(r^2)\sqrt{d(r)}V}.
$$

The varying factor affects finite arrivals. For $0\le u<w<1/\sqrt b$, the [strict comparison](../lean/math/EventFlashRange.lean) is

$$
0<\Delta\Phi,\qquad u\Delta\Phi<\Delta T<w\Delta\Phi ,
$$

where differences are evaluated at $w$ minus values at $u$. The angular integral grows without bound near the critical impact.

## Matching actual arrivals

Let $\delta\in[0,2\pi]$ be the receiver's angular offset when the radial front would reach its orbit. For sign $\sigma=+1$ with the motion or $-1$ against it, solve

$$
\Phi(u)-\sigma\omega\big(T(u)-T(0)\big)
=\delta_\sigma+2\pi n,\qquad
\delta_+=\delta,\quad\delta_-=2\pi-\delta,\quad n=0,1,\ldots
$$

The index is the integer in this unwrapped equation. A coordinate path can sweep more or less than the right side because the receiver moves. At alignment, a radial image may sit at index zero. The two endpoint conventions for $\delta$ relabel an aligned family.

The [receiver proof](../lean/math/EventFlashReceiver.lean) gives a unique impact in each case, since $\omega<\sqrt b$. The [oriented geodesics](../lean/math/EventRadialSky.lean) start at the same emission and actually intersect the same moving receiver. If $u_n$ and $u_{n+1}$ are solutions for one sign, form $\tau_\sigma(n)=\sqrt Q[T(u_{n+1})-T(u_n)]$.

[The interval bounds](../lean/math/EventFlashDelay.lean) follow by inserting $\Delta\Phi=2\pi+\sigma\omega\Delta T$ into the strict comparison. Each sequence is positive and strictly increasing. Its limiting proper gaps are

$$
C=\frac{2\pi\sqrt Q}{\sqrt b-\sqrt a},\qquad
D=\frac{2\pi\sqrt Q}{\sqrt b+\sqrt a}.
$$

These limits have no dependence on $s,\delta$ or the radial factor $d$. Two immediate [inverse checks](../lean/math/EventFlashClock.lean) are

$$
\pi(1/D-1/C)=\sqrt v,\qquad
o^2=\frac{CD}{4\pi^2\sin^2\alpha}.
$$

The first can be predicted from [two local probabilities](../lean/math/EventFlashTest.lean) measuring the vertical tide. It uses no pressure condition. For the exact example $v=1/486$, so the inverse-gap difference must be $1/(\pi\sqrt{486})$. The second recovers areal radius using the shadow's angular radius as an additional observation.

## A finite prediction

Write $w=1/s-1/o$, $z=\delta_\sigma+2\pi n>0$, $\Omega=\sigma\omega$. For $d=1$, choose $K\ge1$ with $-\Omega\le(K-1)\sqrt b$. The [finite estimate](../lean/math/EventFlashFinite.lean) is

$$
0<\left(\Omega+\frac{2\pi\sqrt Q}{\tau_\sigma(n)}\right)^2-b
<\left(\frac{K w}{z}\right)^2 .
$$

For a [free radial coefficient under dominant energy](../lean/math/EventRadialFinite.lean), the same upper bound holds when the difference on the left is multiplied by $d(o)$. The monotonicity of $d$ gives the cancellation needed for that statement.

For the example with the two uncertain reference clocks and two local comparisons, $K=1$ with the motion and $K=1.2$ against it suffice. The [proper gap bounds](../lean/physics/EventFlashForecast.lean) use $z\ge2\pi n$. The [normal probe](../lean/math/EventFlashSignal.lean) compares its unshifted input to a negative unit position shift of the evolved reference. The probability at duration $\tau$ is

$$
Z(v,\tau)=\exp\!\left[-\pi\{v+(1-v)\cos^2(\sqrt v\,\tau)\}\right].
$$

The [proved separation](../lean/math/EventFlashGates.lean) exceeds 54.5 percentage points for any with-motion index at least three and any against-motion index at least one. Each probability increases with index in this particular regime. Oscillatory dependence on duration precludes assuming this in general.

The [exact realization](../lean/physics/EventFlashExample.lean) takes a Schwarzschild source at $s=5/2$ and receiver at $o=9$. The viewer uses sources at or above $11/4$ so the [hidden shell](RadialGeometry.md#an-invisible-shell) leaves the entire displayed series unchanged. The [halo example](ClocksOnly.md#a-prediction-at-a-missing-orbit) uses a different orbit and reverses the ordering. Comparing the two examples changes more than just the matter distribution.

## The inner area and an arrival record

In the single-function class, one usable table gives $a,Q$ and one limiting gap $C$ gives $b=(\sqrt a+2\pi\sqrt Q/C)^2$. Under dominant energy,

$$
h\le \frac{4}{27b}\le H=\frac{4(1-Q)^3}{27a}.
$$

[Equality of the two estimates](../lean/math/EventFlashDecision.lean) holds exactly when the data identify the area, forcing the vacuum profile. If they differ, there is an open interval of possible areas even with all finite arrivals preserved from sources having a common lower cutoff strictly outside the inner zero. This conclusion changes for an independent $d$.

For the general dominant-energy case, a usable table taken across a with-motion interval of index $j\ge n\ge1$ gives $\bar a,\bar q,\tau$. With $\widehat k=(\sqrt{\bar a}+2\pi\sqrt{\bar q}/\tau)^2$, the [finite upper bound](../lean/math/EventAreaGates.lean) reads $h\widehat k<4/27+1/(2\pi n)^2$.

## A separate critical-ray calculation

In the reciprocal metric, a single [critical ray outside the sphere](../lean/math/EventRaySpiral.lean) winds indefinitely toward the limiting orbit in one time direction. For a full turn near the circle the outward coordinate time increment approaches $2\pi/\sqrt b$. The change in $\log(r-\sqrt p)$ approaches $2\pi\kappa$, where $\kappa=p\sqrt{-2J(p)}$ and $\kappa^2=1-(D_{\rm matter}+T_{\rm matter})(p)$ in the [source notation](TwoClockArea.md#why-equality-is-decisive). This [one-turn theorem](../lean/math/EventOpticalTurn.lean) concerns two points along one ray. The arrival theorem concerns distinct rays leaving the same event.

## Numerical and literature checks

The [offline viewer](../relational/OrbitSurvey.html) solves each unwrapped equation by bisection. It changes variables to $y=1/r$, factors $b-y^2F$ at its double zero and uses $y=1/\sqrt p+\sqrt{1/u^2-b}\sinh t$ to resolve long windings. Subtracting the radial flight time inside the integral avoids cancellation for nearly radial paths. The curves are polar plots in areal radius, not images in a telescope. Run `node relational/check.mjs` from the repository root to check the numerical examples separately.

[Bozza and Mancini](https://arxiv.org/abs/gr-qc/0305007) study time delays among relativistic images. There is also prior work on [propagation from inside the photon sphere](https://arxiv.org/abs/2503.06895) and [photon ring autocorrelations](https://arxiv.org/abs/2010.03683). The specific question here is how a moving observer's calibrated probabilities constrain arrivals and radial geometry. These comparisons establish no priority claim.
