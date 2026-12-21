# When changing the position measure cannot work

The [projected vacancy](Vacancy.md) uses a new rule for the inner
product of charge states. Could we have obtained the same result by
moving the rim of the position disk, softening it or putting more
weight in some directions?

For a specific pair of transitions, [Lean proves the exact cutoff](../lean/math/D3TwoPowers.lean).
Use a common positive measure on the complex plane, waves proportional
to $z^{N-k}$, and a single probe multiplying by $c z^2$. The two
matrix powers for incoming charges $k=6$ and $k=5$ can be matched
simultaneously **if and only if $6\le N\le25$**, among ranks where
both transitions exist. The two outgoing charges are four and three,
so no missing charge-one state is involved.

| Rank | Power at charge 6 | Power at charge 5 | Fits this pair |
|---|---|---|---|
| 25 | $23387/68582$ | $5005/14624$ | Yes |
| 26 | $5182947/14943725$ | $2277/6575$ | No |

The [boundary cases](../lean/checks/CheckVacancyOrder.lean) use exact
rationals. A fit for one pair alone says nothing about other
charges, orders or ranks.

## Why every position measure obeys the same order

Let $x=|z|^2$ and $M_j=\int x^j\,d\mu$. At exponent $m=N-k$,
the [normalized transition power](../lean/math/FluxMomentPower.lean) for
a multiplier $c z^q$ is

$$P_m=|c|^2\frac{M_{m+q}}{M_m}.$$

Any nonzero scale or phase on each of the two states cancels.
Assume the four required moments are finite and positive. Set
$t=M_{m+1}/M_m$. Integrate the inequality
$x^m(x-t)(x^q-t^q)\ge0$. The term with $t^q$ cancels, giving
[monotonicity](../lean/math/FluxMomentOrder.lean) $P_m\le P_{m+1}$.
It applies to singular and nonradial measures as well.

In the matrix calculation the sign of the charge-six power minus
the charge-five power equals the sign of

$$8N^5-182N^4-569N^3-919N^2-858N-360.$$

The [factorization and sign proof](../lean/math/D3ChargeThreshold.lean)
uses the four [small-charge norms](../lean/math/D3SmallCharges.lean).
The polynomial is negative through rank 25 and positive from rank
26 onward. From then on the [order reverses](../lean/math/D3OrderReversal.lean).
The projected vacancy reproduces the reversal because its centered
inner product is obtained by removing an oscillator.

## Why the bound is sharp for these two readings

Given two target powers $0<X\le Y$, set
$s=Y/X+\sqrt{(Y/X)^2-1}$. Place uniform angular mass one on
the unit circle and mass $s^{-(m+2)}$ on the circle of radius
$\sqrt{s}$. The [two-circle measure](../lean/math/FluxTwoCircles.lean)
has positive finite moments of every order, and distinct angular
states are orthogonal. Its two moment ratios are
$2s^2/(1+s^2)$ and $s$. With $|c|^2=Y/s$ the
[construction](../lean/math/FluxTwoPowers.lean) gives exactly $X$ and $Y$.

This construction uses the answers to fit the two readings. The
[vacancy prediction](../lean/checks/CheckVacancyPrediction.lean) fixes its
rules first. The obstruction applies only to monomial waves with
one common measure and multiplier. It leaves other state spaces
and operators open.
