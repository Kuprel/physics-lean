# Three clocks, a fourth prediction and a black hole state count

**Can we recover the same leading entropy if we only know what a
few clocks report?** In the [charged spherical model](BlackHole.md),
three exact quantum return probabilities at known radii suffice.
They determine the time interval, the horizon and the size of the
electric charge. They leave its sign ambiguous. That ambiguity adds
exactly $\log 2$ to the count entropy for a nonzero charge.

This is a mathematical experiment. It has a prediction that could
fail within the stated setup. There is no observational data here.

## A worked example

Place three identical probes at rest at coordinate radii 32, 40 and 48.
Start and read them on two common stationary time slices. The duration
between those slices is unknown. Fix the geometry scale $L=16$ and
use the following return probabilities.

| Coordinate radius | Probability | Role |
|---|---:|---|
| 32 | $2/107$ | Input |
| 40 | $5/773$ | Input |
| 48 | $1/316$ | Input |
| 64 | **$4/3469$** | Prediction |

The [calculation](../lean/physics/ConicalClockExample.lean) recovers elapsed
stationary time $1$, $m=5/2$ and $e^2=144$. The inferred boundary is at
coordinate $24$, with area $6144\pi$. A sphere at coordinate $r$ has
areal radius $\sqrt{Cr}$ where $C=L^2/4$. The distinction matters when
interpreting these distances.

The [finite-precision test](../lean/physics/ConicalClockError.lean)
permits each of the first three probabilities to differ independently
from the value shown by at most **0.1% of that value**. Among compatible
nonextremal charged solutions with the probes outside the horizon,
the coordinate of the horizon must lie between $23.5$ and $24.5$.
The fourth probability must lie strictly between $0.001148$ and
$0.001158$. These bounds assume exact placement and probe calibration.
They bound the predictions for compatible data. They are neither
confidence intervals nor a claim that every noisy triple is compatible.

## What a clock measures

Use the energy space $L^2((0,\infty),dx)$ with initial state
$\psi(x)=e^{-x/2}$. The clock advances by multiplying each component
by $e^{-i\tau x}$. This is a continuous spectrum with a calibrated
energy scale. For a clock's own elapsed time $\tau$ the probability
of returning to the prepared state is

$$
P(\tau)=\left|\int_0^\infty e^{-x-i\tau x}\,dx\right|^2
       =\frac{1}{1+\tau^2}.
$$

[Lean](../lean/math/ConicalClock.lean) verifies the unitary group
law, the normalized state and the integral. We assume that these
ideal test clocks use metric proper time. At rest in the exterior,
$\tau^2=t^2 r f(r)$ for a common stationary interval $t>0$ and
$f(r)=r^2/L^2-m+e^2/r^2$. The choice of a common interval supplies a
synchronization rule. The probes do not change the metric.

Multiplying $P^{-1}-1$ by $r$ now gives

$$
r(P^{-1}-1)=\frac{t^2}{L^2}(r^2)^2-t^2m\,r^2+t^2e^2 .
$$

This is a quadratic in $r^2$. Three distinct positive radii determine
all its coefficients by [interpolation](../lean/math/ConicalInterpolation.lean).
The fourth prediction needs just those coefficients and the fourth
radius. At known $L$ the coefficients also give
[the duration and the two metric parameters](../lean/math/ConicalSurvey.lean).
The larger root gives the [escape threshold](../lean/math/ConicalClockArea.lean)
previously obtained using causal curves. The sign of $e$ drops out.

## Which states could have made this record?

Use the [circle model](ThermalCircle.md) with fixed copy count $n$,
the charge identification and the empty-state calibration. The set
`possible` in [ConicalClockStates](../lean/math/ConicalClockStates.lean)
allows **any** positive duration and requires the three clocks to
have timelike worldlines and reproduce the input probabilities. It
has no energy, time or area label in its inputs.

If a nonextremal solution with ordered energies $(E,F)$ produces the
record, the compatible microscopic states have energies $(E,F)$ **or**
$(F,E)$. All give the same horizon area. Swapping left and right
occupations in every copy gives a [bijection](../lean/math/ConicalOrientation.lean)
between the two sets. They coincide for zero charge and are disjoint
otherwise. Thus if the ordered count is $D$, the count is $D$ at zero
charge and $2D$ otherwise.

At fixed $n$ let the two exact excitation levels divided by $s^2$
tend to positive limits as the integer $s$ grows. For each $s$ the
known sites must eventually be exterior and the recorded probabilities
must be produced at some positive common duration. The sites and times
can vary with $s$. The [entropy theorem](../lean/math/ConicalClockEntropy.lean)
proves

$$
\lim_{s\to\infty}
  \frac{\log \#\{\text{states compatible with the three readings}\}}
       {A_{\rm inferred}/G_4}=\frac14 .
$$

The exact count uses ideal probabilities. The finite-precision
calculation above bounds the geometry and the fourth reading.
It does not assert that a fixed error tolerance leaves the count
unchanged.

## Why calibration matters

If every coordinate radius scales by $s$, both energies by $s^2$
and the recording duration by $s^{-3/2}$, all three probabilities
[stay the same](../lean/math/ConicalSimilarity.lean) while the area
multiplies by $s$. This is a concrete obstruction to determining
area from the probabilities alone. For the example, the same three
numbers at sites $32s,40s,48s$ correspond to area $6144\pi s$.
At $n=48$ the compatible count is twice the exact count of the
[reference state family](../lean/math/ConicalExactExample.lean)
for every positive integer $s$. See [the checks](../lean/checks/CheckClockEntropy.lean).

The setup uses static clocks at known radii and a specified charged
metric family. Free-fall tidal probes, ordinary Schwarzschild
microstates, and a derivation of backreaction require separate
calculations. The result concerns the reduced model in
[the U23 roadmap](U23Roadmap.md).
