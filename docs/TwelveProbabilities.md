# Twelve probabilities and one shadow

[Open the interactive example](../relational/OrbitSurvey.html#three) · [Research roadmap](RelationalRoadmap.md) · [Lean check](../lean/checks/CheckFiniteSurvey.lean) · [Audit](audits/finite-receivers-2026-12-19.json)

A laboratory is in circular free fall. Two others are nearby. Give each one a quantum probe and a flash of light. In the [specified spherical model](OneAxisSurvey.md#which-assumptions-remain), **four probabilities per laboratory** can bound the middle orbit's radius, a coefficient of the metric and the angular radius of its shadow. The calculation gets no image of the shadow. An independent measurement of that angular radius can test the prediction.

## Try the example

Start on **Proved example**. Sort the three reports by inferred radius. The viewer labels the receivers A, B and C in the order the data arrived. In this run B is inside, C is in the middle and A is outside. Reveal the model to see the orange edge. The green ring is the range allowed by the prediction.

| Quantity at the middle receiver | Strict bounds in Lean | Synthetic model |
|---|---:|---:|
| Areal radius in the calibrated units | 19.45 to 20.58 | 20 |
| Normalized time coefficient | 157.7 to 162.5 | 160 |
| Angular radius of the shadow | 34.1° to 36.5° | $180\arcsin(1/\sqrt 3)/\pi$ degrees, about 35.2644° |

Changing the emission radius leaves these proved ranges intact throughout the slider's range when the error budget is zero. Increase the log error budget. The test can become inconclusive even with the same central readings. In **Explore**, move the neighbors closer and change the later gap. The resulting intervals are numerical evaluations of the inequalities. The page uses ordinary floating-point arithmetic. The proof of the fixed bounds uses exact rational tests and analytic estimates for the rays.

## What is actually measured?

At each station label the radial arrival zero. Use only the subsequent images traveling against the direction of motion. Start and stop a calibrated normal probe at arrivals 0 and 1. Repeat at arrivals 32 and 33. Count the intervening arrivals. There are no probability inputs from their 31 gaps. At each selected gap compare the reference and a unit-shifted preparation to the same output. Denote their transition probabilities by $X$ and $Y$.

This protocol uses temporal order, alignment at the radial front, image identification and a choice of probe units. It needs neither numerical timestamps nor radial coordinates as data. Twelve counts of individual events would not determine twelve probabilities. The latter are ideal quantities that would generally require many repetitions to estimate. The examples are synthetic. Brightness and the feasibility of detecting the 33rd image are outside the calculation.

Let $u$ be the phase in turns inferred from a pair, and $z$ the local scale inferred from the first pair.

$$
c=\frac{-\log(Y/X)/\pi-1}{2},\qquad
u=\frac{\arccos c}{2\pi},\qquad
z=\frac{1-c^2}{-\log X/\pi-c^2}.
$$

Every denominator above is positive for a compatible record. Calibration of the first pair matters for $z$. The phase alone is unchanged by a positive gain shared by the two entries of a pair.

Write $x$ for the first phase, $y$ for the later phase, and $j$ for the later gap index starting at zero. Here $j=32$. In the following table the rows are in **inferred radial order**. These are sufficient input tests. The last column is a consequence.

| Orbit | Minimum $x$ | Allowed $y$ | Allowed $z$ | Inferred squared rate $v$ |
|---|---:|---:|---:|---:|
| Inner | 0.172 | [0.246445, 0.246462] | [1096.30, 1096.37] | (9.3453, 9.3496) |
| Middle | 0.1666 | [0.240238, 0.240255] | [1199.975, 1200.025] | (9.997, 10.0018) |
| Outer | 0.1615 | [0.234272, 0.234289] | [1309.69, 1309.76] | (10.6783, 10.6835) |

The [forecast](../lean/physics/EventThreeReceivers.lean) applies to **every compatible realization** passing the first three input columns. It does not assume a common source radius, or an energy inequality beyond the probe's [local bound](OneAxisSurvey.md#which-assumptions-remain). The [existence proof](../lean/physics/EventFiniteHalo.lean) supplies a concrete geometry in which these conditions hold. The three receiver radii in that construction are 19.5, 20 and 20.5. Each source radius may vary independently over $[6,8)$. This construction supplies a check against empty hypotheses. It is separate from the proof of the prediction.

## How the bounds work

Use $t=r^2$ as the squared areal radius in the forward model, $F(t)$ as the time coefficient and $b$ as its derivative at the photon sphere. Fix the static time convention by writing $W(t)=F(t)/b$. The squared angular speed of the photon orbit divided by that of a receiver is $v=b/F'(t)>1$. Here $v$ denotes a rate ratio squared. The local vertical frequency squared is $1/z$.

1. **Bound each rate**. From the [optical action inequalities](OneAxisSurvey.md#why-two-ratios-are-informative), the following quadratic in $s$ is nonpositive at $s=v$. Use a positive lower bound $a$ for $x$ and an upper bound $c_1\le 1$ for $y$.

$$
g(s)=4s a^2j^2\big[(1-c_1)^2-s c_1^2\big]
      -\big[(1-a)^2-s a^2\big]^2.
$$

If $g(1)>0$ and $g(L)>0$, concavity gives $v>L$ for $L\ge 1$. A positive lower bound $c_0$ for $y$ gives $v<[(1-c_0)/c_0]^2$. These are [finite tests](../lean/math/EventFinitePhase.lean).

2. **Place the stations**. The [strict concavity](../lean/math/EventFiniteLines.lean) of $W$ makes $(z+t)/v$ the line tangent to its graph at the receiver's unknown squared radius. The labels $z$ order those radii. At a trial $t$, replace each line by its range using the bounds on $z$ and $v$. If the inner station's highest line lies below the middle station's lowest line, $t$ is below the middle squared radius. The analogous comparison with the outer station gives an upper bound.

3. **Predict the shadow**. At the middle squared radius $t_*$ the [metric and shadow formulas](../lean/math/EventFiniteForecast.lean) are

$$
W(t_*)=\frac{z+t_*}{v},\qquad
\sin^2\alpha=\frac{z}{t_*(v-1)}.
$$

The proof converts the squared sine interval into degree bounds by [trigonometric inequalities](../lean/math/EventAngularBands.lean). A reliable angle outside the predicted interval, with the input and protocol conditions met, would contradict the conjunction of those assumptions.

## Arbitrary target precision

The [finite prediction theorem](../lean/math/EventTwelveProbabilities.lean) gives the following order of choices.

1. Fix an admissible subject, a dense family of possible reference orbits with one common source radius, and any open neighborhood of the true triple $(r,W,\sin^2\alpha)$.
2. There exist two reference stations, one on either side of the subject, and a box of intermediate quantities. The subject can be absent from the reference family.
3. For every sufficiently late second gap, the three stations pass the [explicit check](../lean/math/EventFiniteBox.lean). Every compatible geometry giving those twelve entries has its subject triple in the requested neighborhood.
4. For that choice there is a positive tolerance on the twelve entries within which the conclusion still holds. The [continuity proof](../lean/math/EventFiniteStable.lean) allows the tolerance to depend on the target, station selection and index.

This is a finite witness for an ideal survey. Finding adequate neighbors can require additional observations. No universal gap index, error tolerance or procedure for finding the right stations in twelve measurements is asserted. The theorem gives arbitrary accuracy with changing choices. A fixed set of twelve numbers need not determine any of the three outputs exactly. It gives no bound on the second metric function on its own. The [48-entry extension](FiniteMetric.md) addresses the second function under extra conditions.

## Logarithmic errors

For an individual pair, let the true and reported natural logs of both entries differ by at most $e$. Each measured cosine can then be wrong by at most $e/\pi$. The [interval construction](../lean/math/EventFiniteErrors.lean) propagates that uncertainty through the inverse cosine and label. The [uncertain forecast](../lean/physics/EventFiniteNoise.lean) requires each resulting interval to fit inside the corresponding input cuts. The [next audit](audits/finite-metric-2026-12-19.json) covers these two modules. The viewer uses an extra small numerical margin. A failed cut withholds the prediction.

## Related work

[Bozza and Mancini](https://arxiv.org/abs/gr-qc/0305007) studied lensing time delays as a distance estimator. [Kocherlakota and collaborators](https://arxiv.org/abs/2307.16841) discuss the use of image delays for a shadow-size estimate in spherical geometry. [Gao](https://arxiv.org/abs/2503.06895) studies outgoing light from inside a photon sphere. Other inverse problems use [orbital frequencies](https://arxiv.org/abs/2106.12564) or a [deflection profile](https://arxiv.org/abs/2609.16844). The specific result to compare here is the twelve-entry theorem with inferred radial labels, finite inequalities and stability over compatible realizations. Priority for that result has not been established.
