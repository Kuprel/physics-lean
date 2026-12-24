# How six clocks constrain a second shadow

[Clocks and light](ClocksLight.md) · [Research roadmap](RelationalRoadmap.md) · [Lean check](../lean/checks/CheckSphericalSurvey.lean)

Imagine six small laboratories circling the same object. They send their
quantum transition tables with the times, distances and directions left
off. One also sends the angular radius of the shadow in its sky. How
large can the shadow look from a second laboratory?

For the [six records below](#the-six-record-test), the prediction is
**between 21.93° and 22.48°**. The calculation uses no mass, orbital
distances or vacuum field equation. It does use a common calibration
and a class of spherical metrics. Lean checks both the exact bounds on the squared sine and
[the bounds in degrees](../lean/math/EventAngularBands.lean).
Allowing 40 parts per million of relative error on the inputs gives
**21.50°–22.94°**.

| Data available | What follows if the model fits |
|---|---|
| One time-free table | Elapsed proper time and two coefficients of a line tangent to the unknown metric function. |
| Two tables and one angular radius | A strict upper bound on the other angle when the second intercept is larger. In the example this gives less than 46.69°. |
| Six tables and one angular radius | Lower and upper bounds for the second angle. No value of the second angle enters the calculation. |
| A dense set of tables, with no angular readings | Every sampled areal radius, the photon sphere, the metric function outside and on it, and a light threshold at every sampled orbit. |

## What the model assumes

The observables are the [42 probabilities per table](ClocksLight.md#what-a-record-means)
for an ideal three-axis Gaussian probe in free fall. They come from
repeated comparisons at one endpoint per orbit. Each orbit may have
its own elapsed time and initial orientation. The probe preparation
sets the origin and signed shifts. Its kinetic normalization sets the
unit of time. The endpoint must pass the same invertibility tests as
in the single-orbit calculation.

The forward calculation uses a static, spherically symmetric metric with
one unknown function. In units with $c=1$, let $x=r^2$ for areal radius
$r$, so a symmetry sphere has area $4\pi x$. The metric is

$$
ds^2=-F(x)\,dt^2+\frac{dr^2}{F(x)}+r^2\,d\Omega^2 .
$$

The relation between the time and radial coefficients is a restriction
beyond spherical symmetry. The [profile assumptions](../lean/math/EventSphericalProfile.lean)
are $0<h<p$, $F(h)=0$, $F(p)=pF'(p)$, and on $x\ge h$,

$$
F'(x)>0,\qquad F''(x)<0,\qquad F(x)\le 1 .
$$

The circles used for the clocks satisfy $x>p$. Stability against
perturbations of an orbit is not required. The data do not include
the function, $h$, $p$, an ordering of the orbits or their coordinates.
The forward model still supplies the form of the metric, the dynamics of
the probe and the rule for light. The [separate chart problem](EventGeometry.md)
starts earlier, with a set of events and reading profiles.

## Why a clock gives a tangent line

The [connection](../lean/math/EventSphericalJet.lean),
[curvature components](../lean/math/EventSectional.lean),
[equatorial frame](../lean/math/EventSphericalFrame.lean),
[boosted tides](../lean/math/EventSphericalTides.lean) and
[parallel transport](../lean/math/EventSphericalTransport.lean) give
the local model. The radial derivative identities are checked
[separately](../lean/math/EventSurveyExample.lean). In the orbit's
rotating frame the squared rotation rate and vertical tidal coefficient
are $a=F'(x)$ and $v=a/(F(x)-xa)$.

The table recovers a rotation generator $W$ and initial tidal matrix $K$
in the unknown laboratory frame. Form the [rotation-invariant readings](../lean/math/EventSphericalReading.lean)

$$
a=-\tfrac12\operatorname{tr}(W^2),\qquad
v=\operatorname{tr}(K)+\frac{\operatorname{tr}(W^2K)}a,\qquad
q=\frac av.
$$

Keeping the trace of $K$ allows non-vacuum examples. The
[elapsed-time calculation](../lean/math/EventSphericalClock.lean)
works in this larger family too. Each pair $(a_i,q_i)$ gives the line

$$
L_i(s)=q_i+a_i s,\qquad
q_i=F(x_i)-x_i F'(x_i).
$$

The line touches $F$ at the hidden $x_i$ and lies strictly above it
everywhere else on the exterior. If $a_i>a_j$, then $q_i<q_j$ and
the [crossing](../lean/math/EventEnvelope.lean) brackets the locations,

$$
x_i< z_{ij}=\frac{q_j-q_i}{a_i-a_j}<x_j .
$$

This is how neighboring records constrain an unknown distance. No
clock has to report one.

## From the lines to a light measurement

The unique maximum of $F(x)/x$ occurs at $p$. Write $b=F'(p)$ for
its value. At each intermediate radius the [optical criterion](../lean/math/EventSphericalSky.lean)
asks whether the radial energy equation permits a real velocity.
Transforming the resulting cone to the orbiting frame gives

$$
S_i=\sin^2\alpha_i=\frac{q_i}{x_i(b-a_i)} .
$$

Here $\alpha_i$ is the angular radius of the closed limiting cap in the
local sky. This criterion establishes a threshold. The full construction
of null paths in [the Schwarzschild calculation](ClocksLight.md#where-light-enters)
has a more specific hypothesis. Brightness and the effects of matter
between source and observer are outside both predictions.

One ratio alone cannot determine the angle. Two [explicit exteriors](../lean/math/EventSphericalSurvey.lean)
give $q=1/2$. With $F(x)=1-2/\sqrt{x}$ at $x=36$ one gets $S=3/7$.
With $F(x)=1-1/x$ at $x=4$ one gets $S=2/3$. These examples agree on
the ratio alone. Their slopes are different.

For two records, $q_i\cot^2\alpha_i=x_i b-F(x_i)$ increases strictly
with $q_i$. Thus $q_i<q_j$ implies the [two-record test](../lean/math/EventTwoOrbits.lean)

$$
S_j<\frac{q_j S_i}{q_i+(q_j-q_i)S_i}.
$$

For $q_i=1/2$, $q_j=3/4$ and $S_i=3/7$ the upper bound is $9/17$.
This comparison uses only dimensionless ratios.

## The six-record test

The labels are assigned by sorting the measured slopes. A dash means
the angle is unused.

| Record | Slope $a$ | Intercept $q$ | Optical input $S$ |
|---|---:|---:|---:|
| A | $1000/205379$ | $29/59$ | — |
| B | $1/216$ | $1/2$ | $3/7$ |
| C | $1000/226981$ | $31/61$ | — |
| D | $1000/1685159$ | $89/119$ | — |
| E | $1/1728$ | $3/4$ | **Withheld** |
| F | $1000/1771561$ | $91/121$ | — |

Bracket the two unknown squared radii using the adjacent line crossings.
For B these are $z_{AB}$ and $z_{BC}$. For E they are $z_{DE}$ and
$z_{EF}$. The angle at B gives lower and upper bounds on the optical peak,

$$
b_- = a_B+\frac{q_B}{S_B z_{BC}} < b <
b_+ = a_B+\frac{q_B}{S_B z_{AB}} .
$$

Substituting the most conservative endpoints in
[the six-record inequality](../lean/math/EventSixOrbits.lean) gives

$$
\frac{194960367}{1396912451}
=\frac{q_E}{z_{EF}(b_+-a_E)}
< S_E <
\frac{q_E}{z_{DE}(b_--a_E)}
=\frac{1434702249}{9814663397}.
$$

The [worked proof](../lean/math/EventSurveyExample.lean) also constructs
a family realizing all six inputs together. In that example the
Schwarzschild profile gives $S_E=1/7$, about **22.21°**. This value
was withheld from the bound. A shadow of 23° at E would violate the
bound for every member of this family given the exact inputs. That
would challenge the combination of assumptions about the geometry,
orbits, apparatus and optical criterion.

## The dense limit

If the hidden squared radii meet every open interval above $p$, then

$$
x_i=\sup_{a_j>a_i} z_{ji},\qquad
p=\inf_i x_i,\qquad b=\sup_i a_i,\qquad
F(s)=\inf_i L_i(s)\quad(s\ge p).
$$

The [uniqueness proof](../lean/math/EventEnvelopeLimit.lean) applies to
any two dense fits of the same records. The [combined theorem](../lean/math/EventSphericalSurvey.lean)
also supplies each elapsed time and predicted light threshold.
[Usable surveys exist](../lean/math/EventOrbitCoverage.lean) for every
admissible profile. These are ideal coverage results. The theorem does
not recover the region between $h$ and $p$, horizon entropy or a field
equation for $F$. It does not provide a decision procedure for the
existence of a fit to arbitrary records.

## Uncertain input data

Neighboring slopes give tighter location bounds with exact data, while
division by small slope differences can amplify measurement errors.
For the six nominal records above, let every slope, intercept and
$S_B$ vary independently by up to one part in 25,000. The
[interval calculation](../lean/physics/EventSurveyPrecision.lean) still
rules out an angle of 23° at E. The [raw table conditions](ClockForecast.md)
give one way to verify these tolerances for a trial solution.

Adding dominant energy gives a different [two-clock test](TwoClockArea.md)
with no angular input. Allowing [independent time and radial coefficients](RadialGeometry.md)
changes which parts of the exterior the data can determine.

Related work includes [Vandeev and Semenova on geodesic deviation](https://arxiv.org/abs/2204.13200),
[De Falco, De Laurentis and Capozziello on metric reconstruction from orbital frequencies](https://arxiv.org/abs/2106.12564)
and [Perlick and Tsupko on black hole shadows](https://arxiv.org/abs/2105.07101).
The scope here is reconstruction from calibrated probability tables.
Priority for this combination has not been established.

## Rechecking

Run these commands from the [Lean project](../lean/) with its pinned dependencies.

~~~sh
lake build math.EventSurveyExample
lake env lean -DautoImplicit=false -DwarningAsError=true checks/CheckSphericalSurvey.lean
~~~

The [audit report](audits/relational-2026-12-19.json) records the input
hashes, scope, counts and permitted axioms.
