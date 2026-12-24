# One quantum axis and one flash

[Open Two readings in the viewer](../relational/OrbitSurvey.html#predict) · [Three receivers](TwelveProbabilities.md) · [Light paths](../relational/OrbitSurvey.html) · [Roadmap](RelationalRoadmap.md) · [Lean check](../lean/checks/CheckGateSurvey.lean) · [Audit](audits/one-axis-2026-12-19.json)

Two pairs of transition probabilities, taken at the first and fourth gaps between arrivals of light, can force a **more than 391-fold contrast** in a later measurement. The prediction is conditional. Its inputs include neither a timestamp nor a distance. It is a statement about the ratios of quantum probe responses. It says nothing about the intensities of the two light beams.

There is also a reconstruction theorem. With a dense family of circular orbits and the full record of arrivals from one flash at each orbit, one normal probe axis suffices to recover both metric functions outside the photon sphere, up to the normalization of static time. This is an ideal limit. The 391-fold test uses finite data.

## What to try

Open **Two readings**. Start with the halo. Turn either gain up or down. The two numbers being divided change together and the predicted bound stays fixed. Reveal the later ratios. Move the prediction angle to change the receiver's starting position without changing the orbital radius. Switch to the vacuum example to see the test withhold a prediction when a condition fails.

Below the test are five synthetic receivers. The decoder gets their records in a scrambled order and estimates the middle radius. Reduce their spacing to see how the intersection interval narrows. Ten gaps stand in for an infinite sequence. The plotted interval, finite differences and inferred values in this part are numerical approximations without certified error bars. The [three-receiver protocol](TwelveProbabilities.md) gives separate rigorous finite bounds for three of the outputs. The [checks](../relational/check.mjs) reproduce the numerical examples and compare the ray sums with an independent integral.

## The finite test

Consider one circular freely falling receiver outside the photon sphere. A source between the inner zero of the lapse and the photon sphere emits a flash. For the input, the receiver passes the source's radial direction as the radial light front arrives. Call this arrival zero. Count subsequent images going against the receiver's motion within the same family. Ignore arrivals from the other direction when numbering them.

For each selected gap, use a calibrated Gaussian probe on an axis normal to the orbit. In one preparation use the reference input, in the other shift the input by one position unit. Compare each against the negative unit position displacement of the evolved reference. Let the resulting probabilities be $X,Y$ and put $R=Y/X$. The pair may be multiplied by a common positive gain. Each gap may have its own gain.

The phase inferred from a ratio is

$$
\theta(R)=\arccos\!\left(\frac{-\log R/\pi-1}{2}\right).
$$

| Gap in the input | Required phase |
|---|---|
| Arrivals 0 and 1 | $\theta_0\ge\pi/3$ |
| Arrivals 3 and 4 | $1.499<\theta_3\le0.481\pi$ |

Count the two gaps in between. Their probabilities can be omitted. The two input conditions force the angular rate of the circular photon orbit divided by the orbital rate of the receiver to lie strictly between 3.1 and 3.2.

Now compare the two directions at the same gap index $n\ge3$. Use the same source and receiver radii. The prediction holds for **every** initial azimuth under the [arrival convention](FlashClocks.md#matching-actual-arrivals). In particular one can reserve the gap from arrival 4 to 5 for this test. With $+$ denoting light traveling with the orbit and $-$ light against it,

$$
R_+>e^{0.9\pi},\qquad R_-<e^{-\pi},\qquad
\boxed{R_+>391 R_-}.
$$

If the first pair is also absolutely calibrated, use it to determine the squared normal oscillation frequency

$$
v=\frac{-\log X/\pi-\cos^2\theta}{1-\cos^2\theta}.
$$

When $v\le0.001$, the **reference probabilities** satisfy $X_+<0.06$ and $X_->0.98$. The bound on $v$ is in the chosen probe units. Unknown common gains still permit the ratio test. They do not supply the absolute probabilities.

The [combined implication](../lean/math/EventFastPairs.lean), [phase bounds](../lean/math/EventPhaseContrast.lean) and [probability bounds](../lean/math/EventPhaseSignal.lean) require no mass estimate and no matter inequality beyond the probe's [local bound](#which-assumptions-remain). A failure of either input condition is inconclusive. If the inputs pass, a violation of the output bound would contradict the specified model and observation protocol taken together. Applying this test to uncertain data requires controlling errors at both thresholds. A [different four-probability test](FourProbabilities.md) has its own error budget.

The [analytic example](../lean/math/EventPhaseRealization.lean) satisfies the input conditions. It uses $F(r^2)=(r-5)/(r+4)$, $D(r)=1+1/r^2$, source radius 6 and observer radius 20. In the default numerical run the first and fourth ratios are approximately 0.003948 and 0.029417. At gap 4 the two later ratios differ by a factor of about 661. The reference probabilities are about 5.13% and 98.57%. The proof concerns inequalities. The displayed decimal predictions come from quadrature.

### Input errors

Select **4th with errors**. Let $L(t)=-\pi(1+2\cos t)$. For each pair the two reported readings may have a common unknown positive gain. After removing that gain, each natural logarithm may still be wrong by up to $\epsilon$ in either direction. No distribution of errors is assumed.

For the [error-tolerant version](../lean/math/EventPhaseNoise.lean), require the measured log ratio at gap 0 to be at least $L(\pi/3)+2\epsilon$. Require the measured log ratio at gap 3 to be strictly above $L(1.499)+2\epsilon$ and at most $L(0.481\pi)-2\epsilon$. The later measured ratio of ratios must exceed $391\exp(-4\epsilon)$. In particular,

$$
\epsilon=0.0003\quad\Longrightarrow\quad R_+^{\rm reported}>390 R_-^{\rm reported}.
$$

Lean verifies [the margins](../lean/math/EventPhaseMargins.lean) and [the full test](../lean/math/EventPhaseRobust.lean) for the halo example with the worst allowed errors. In the viewer, the errors on the two later pairs have opposite signs to reduce the contrast. The exact 6% and 98% bounds apply to true calibrated reference probabilities.

### A later alternative

The [first and tenth](../lean/math/EventTwoPairs.lean) test replaces gap 3 by gap 9, allows a slightly wider upper endpoint $0.482\pi$ and predicts the same 391-fold contrast from index 9 onward. Its rate interval is $(3.099,3.2)$. In both versions the inputs are two pairs, or four probabilities. Two later pairs are used to test the prediction.

## Which assumptions remain?

This is a model in three spatial dimensions with one time dimension. Its forward description uses the [static spherical class](RadialGeometry.md). Write $x=r^2$ in terms of areal radius. In one choice of time scale,

$$
ds^2=-F(r^2)\,dt^2+\frac{dr^2}{D(r)F(r^2)}+r^2d\Omega^2.
$$

$F$ vanishes at $h>0$, is bounded above by one and has $A=F'>0$ and $F''<0$ on the stated exterior. The photon circle has squared radius $p>h$ with $F(p)=pA(p)$. Set $b=A(p)$, $Q(x)=F(x)-xA(x)$ and $\omega=\sqrt{A(x)}$. The independent radial function $D$ is positive and differentiable in the open exterior. The local probe assumes $D(r)Q(r^2)<1$ at each measured station. A dominant energy hypothesis suffices for this and is unnecessary if the local inequality is supplied directly.

The observer model includes circular geodesics, outward light propagation, identification of the radial arrival, reliable ordering and separation of the two image families, the specified probe evolution, and a normal axis. The alignment is a physical condition on the initial configuration. Neither an external time schedule nor the numerical angular separation of two experiments is supplied to the decoder. The probability comparisons are inputs, which would generally require repeated preparations to estimate. No experiment has been performed.

The result does not derive spherical symmetry or a Lorentzian spacetime from arbitrary lists of probabilities. It shows exactly which metric information is forced when such lists admit a realization in this class.

## Why two ratios are informative

Let $m=\sqrt b/\omega>1$ denote the rate ratio. Let $T$ be the travel time relative to the radial ray at the receiver, $Z=\sqrt b\,T$ and $\Phi$ the angle swept by the ray. The ray has impact parameter $u$ and radial speed factor

$$
V_u(r)=\sqrt{1-u^2 F(r^2)/r^2}.
$$

At $u_*=1/\sqrt b$ the angular and time integrals individually diverge at the photon sphere. A [regular combination](../lean/math/EventCriticalAction.lean) has an integral with denominator $1+V_u$, which stays positive. If $s$ is the common source radius and $o$ the receiver radius, put

$$
S(o)=\int_s^o \frac{dr}{\sqrt{b D(r)}\,r^2(1+V_{u_*}(r))}.
$$

For each finite ray [two inequalities](../lean/math/EventActionInterval.lean) hold,

$$
\Phi-Z\le S,\qquad Z^2+2ZS\le\Phi^2 .
$$

The first follows from a tangent bound on the optical action $u\Phi-T$. For the second, set $t=u\sqrt b$ and $a=\sqrt{1-t^2}$. A [pointwise square completion](../lean/math/EventImpactCircle.lean) and [integration](../lean/math/EventActionBounds.lean) give $Z+S\le t\Phi+aS$ and $a\Phi\le S$. The first of these implies $(Z+S)^2\le\Phi^2+S^2$.

Write $x_0=\theta_0/(2\pi)$ and $y=\theta_j/(2\pi)$ in turns. With $B=S/(2\pi)$, the [finite bounds](../lean/math/EventPhaseRate.lean) are

$$
(m x_0)^2+2m x_0 B\le (1-x_0)^2,\qquad
j^2\big[(1-y)^2-m^2y^2\big]\le B^2.
$$

Eliminating $B$ gives the [fourth-gap rule](../lean/math/EventPhaseEarly.lean). The [comparison of opposite directions](../lean/math/EventPhaseOrder.lean) then transfers the bound to the unobserved family. The [window](../lean/math/EventPhaseContrast.lean) is $(2.86,3)$ radians with the motion and $(1.499,1.55)$ against it.

For any $j>0$ the estimate $M_j=(1-y)/y$ satisfies a more general [stopping rule](../lean/math/EventPhasePrecision.lean),

$$
0<M_j^2-m^2\le\frac{(1-2x_0)^2}{4 x_0^4 j^2}.
$$

Only the first ratio and one later ratio are needed. This bound concerns squared angular rates and exact phases. It gives a finite stopping index for any positive target precision. The prefactor can be large when the first phase is small. A different [quadratic test](../lean/math/EventPhaseTest.lean) uses the full sequence between two chosen endpoints and [eventually certifies](../lean/math/EventPhaseDecision.lean) every strict lower bound on $m$ at or above 1.

## Recovering an outer metric

The input consists of pairs at each consecutive gap, starting at the radial front. Stations have unlabelled radii dense outside the photon sphere. The source radius is common but unknown. The probes can use different in-plane orientations from gate to gate, provided they respect the normal-axis condition. Each gap itself uses one probe orientation. Absolute calibration fixes $v$ at each station.

1. **Time**. For light against the orbit each finite phase is strictly between zero and $\pi$, so [one pair](../lean/math/EventGatePair.lean) determines the proper duration $\theta/\sqrt v$ without a cycle ambiguity.
2. **The time coefficient and radii**. At each station put $z=1/v$, $c=\lim_j\theta_j/(2\pi)$ and $m=1/c-1$. The function $(z+x)/m^2$ is a [tangent](../lean/math/EventAxisLines.lean) to $W(x)=F(x)/b$. The slope orders the receivers. Two tangents meet strictly between the two squared radii. Taking infima of crossings with outer stations [recovers the radii](../lean/math/EventAxisEnvelope.lean), the photon sphere and $W$.
3. **The radial coefficient**. The cumulative phase deficit $\sum_{i<n}(2\pi-\theta_i/c)$ [increases to](../lean/math/EventAxisDeficit.lean) $S(o)$. The proof uses the [critical limit](../lean/math/EventCriticalLimit.lean). The common lower endpoint of the integral drops out of its derivative, so the [recovered radial function](../lean/math/EventAxisPath.lean) is

$$
H(r)=D(r)F(r^2)=
\frac{W(r^2)}
{\big[r^2(1+\sqrt{1-W(r^2)/r^2})\,S'(r)\big]^2}.
$$

The [combined theorem](../lean/math/EventAxisMetric.lean) covers the photon sphere by a right derivative. It identifies the normalized metric functions for every compatible realization. Its [source calculation](../lean/math/EventAxisSource.lean) gives the mixed Einstein tensor and the associated effective density and pressures under the stated field equation. This does not supply an independent quantum matter law.

[Countable realizations](../lean/math/EventAxisAvailable.lean) can omit a specified orbit. After the survey, [one pair at a new receiver](../lean/math/EventAxisMarker.lean) identifies its radius and predicts its shadow and both limiting light periods. The [omitted example](../lean/math/EventAxisOmission.lean) has squared radius 400, $W(400)=160$, $H(20)=401/640$ and squared sine of the shadow radius $1/3$.

An optional [second protocol](../lean/math/EventAxisDepth.lean) compares nearby starting azimuths once and twice the same small angular step from alignment. The [relative offsets](../lean/math/EventAxisStream.lean) telescope, and [the small-angle delay](../lean/math/EventRadialResponse.lean) gives the separate integral $\int_s^o dr/(r^2\sqrt{bD(r)})$ without a numerical angle calibration. The single-flash reconstruction above does not require these extra settings.

## The inner area remains ambiguous

With the dominant energy inequalities the inferred mass at the photon sphere bounds the area associated with the inner lapse zero. [Equality and counterexamples](../lean/math/EventAxisArea.lean) show that the bound is sharp. One fixed countable array of pairs admits every area from $1521/1600$ to $1$ times the upper bound, even when the exterior mass is bounded. The matter can differ in a shell below the emission radius. These observations alone cannot fix a unique inner area or a microscopic entropy.
