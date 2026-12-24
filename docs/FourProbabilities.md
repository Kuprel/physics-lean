# A light test with four probabilities

[Try it in the viewer](../relational/OrbitSurvey.html) · [The ray calculation](FlashClocks.md) · [Roadmap](RelationalRoadmap.md) · [Two input pairs](OneAxisSurvey.md)

Start a quantum clock at one arrival of light and stop it at the next arrival from the same direction. Repeat with a different input preparation. The ratio of the two probabilities puts a bound on a second pair for light that went the other way around the central object.

**The test uses one flash geometry and one orbit.** It needs no measured distance, mass, image size, elapsed time, initial azimuth, finite-mass assumption or limit of many windings. It uses the specified static spherical metric class, circular geodesic, normal-axis probe, signed settings, separated ray families and their indices. The probe needs [$D(r)Q(r^2)<1$](OneAxisSurvey.md#which-assumptions-remain) at the orbit, a mild upper bound on the radial pressure there that dominant energy implies. The optical part of the calculation allows an independent radial metric function. No experiment has been carried out.

## Which four numbers?

Use the [unwrapped arrival convention](FlashClocks.md#matching-actual-arrivals) with indices starting at zero. Consider the same emission event for all paths. An index refers to the selected winding family, regardless of intervening images from the other family.

| Pair | Start and stop | Reference $X$ | Shifted $Y$ |
|---|---|---|---|
| Against the orbital motion | Arrivals 2 and 3 | Unshifted input | Unit position shift of the input |
| With the orbital motion | Arrivals 0 and 1 | Unshifted input | Unit position shift of the input |

Use the negative unit position shift of the evolved reference as the comparison output in all four cases. The shifts are on an axis perpendicular to the orbital plane. With $R_-=Y_-/X_-$ and $R_+=Y_+/X_+$, the [exact implication](../lean/math/EventGateSlide.lean) is

$$
\boxed{R_-<e^{-2\pi}\quad\Longrightarrow\quad R_+<e^{-\pi}.}
$$

Numerically the cutoffs are approximately 0.00186744 and 0.04321392. Each ratio cancels any gain common to the two entries of its own pair. The two gains may differ. A ratio is a quotient of probabilities and can exceed one.

If the premise holds and the conclusion fails, the combination of geometry, orbit, optics, ordering and probe model cannot explain the four numbers. A failed premise gives no conclusion. The labels “first” and “second” here refer to the order of the analysis. The with-motion data can be withheld for testing even though their light may have arrived earlier. Estimating the probabilities requires repeated preparations.

## A version with errors

Allow four independent deviations in the natural logarithms, each at most $\epsilon$ in magnitude after a constant offset for each pair. The [measured ratios](../lean/math/EventGateError.lean) must satisfy

$$
\widehat R_-<e^{-2\pi-2\epsilon}\quad\Longrightarrow\quad
\widehat R_+<e^{-\pi+2\epsilon}.
$$

Take $\epsilon=0.04$. The cutoffs become approximately **0.00172387** and **0.04681308**. Use the exponential expressions at the boundary. [A realization](../lean/math/EventGateExample.lean) at Schwarzschild radius 9 in mass-one units guarantees the premise even with the worst errors in this budget. It works for all initial phases. The source used for that witness is at radius $5/2$.

For comparison the viewer uses a source at radius $23/8$ and initial angle 85° in its vacuum exterior setting. Floating-point integration gives the following values.

| Direction | $X$ | $Y$ | $Y/X$ |
|---|---:|---:|---:|
| Against the motion | 0.41399077 | 0.00064664 | 0.00156196 |
| With the motion | 0.96502855 | 0.02275713 | 0.02358182 |

The against-motion pair triggers the prediction. The withheld pair passes it. In the halo setting the first ratio is about 0.0294 and the premise fails. Both examples are synthetic. The comparison tests mutual consistency within an assumed model and does not by itself select a unique geometry.

## Why the clock can read its own interval

Write $v>0$ for the squared vertical oscillator frequency and $\theta=\sqrt v\,\tau$ for its phase during a proper interval $\tau$. With $c(P)=-\log P/\pi$, [the normal oscillator](../lean/math/EventGatePair.lean) gives

$$
c(X)=v+(1-v)\cos^2\theta,\qquad
c(Y)-c(X)=1+2\cos\theta .
$$

The ratio reveals $\cos\theta$. The against-motion interval is always shorter than half a period. Thus $0<\theta_-<\pi$ and there is no ambiguity when taking the inverse cosine. With absolute calibration as well, recover

$$
v=\frac{c(X)-\cos^2\theta}{1-\cos^2\theta},\qquad
\tau=\theta/\sqrt v .
$$

This recovers elapsed proper time and the tide from the same two numbers. Absolute calibration matters for this last step. Only the ratio is needed for the implication above.

## Why the other direction is bounded

Let $\omega$ be the orbital angular speed in static time, and let $\Delta T$ be the coordinate arrival gap. The oscillator phase is exactly $\omega\Delta T$. For consecutive images, their change of unwrapped ray angle is $2\pi+\theta_+$ with the motion and $2\pi-\theta_-$ against it.

The average time per angle lies [strictly between the two ray impacts](../lean/math/EventGateSlope.lean). It [increases when both endpoints increase](../lean/math/EventGatePrefix.lean), even for overlapping intervals. Under the trigger, $\cos\theta_->1/2$ implies $\theta_-<\pi/3$. The accumulated time before a gate is controlled by its angular offset and its own gap. This puts both impacts of the earlier with-motion gate below the respective impacts against the motion whenever the starting indices satisfy $3n+4\le2j$. In particular $n=0,j=2$ works.

Consequently

$$
\frac{\theta_+}{2\pi+\theta_+}<
\frac{\theta_-}{2\pi-\theta_-},
\qquad
\theta_+<\frac{\pi\theta_-}{\pi-\theta_-}<\frac{\pi}{2}.
$$

So the other cosine is positive, giving the announced ratio bound. A [related two-sided prediction](../lean/math/EventGateWindow.lean) puts all with-motion phases of index $n\ge j+2$ strictly **above** the same threshold $\pi\theta_-/(\pi-\theta_-)$. A later phase can wrap around the circle, so that inequality on its own does not give a fixed sign for the cosine.
