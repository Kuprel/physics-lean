# Predicting angles and areas with imperfect clocks

[Roadmap](RelationalRoadmap.md) · [Exact area test](TwoClockArea.md) · [Six records](OrbitSurvey.md#the-six-record-test) · [Light arrivals](FlashClocks.md)

Take circular geodesics in the static spherical model with $g_{tt}g_{rr}=-1$. The two examples below use the same calibration, the same [probe settings](ClocksLight.md#what-a-record-means) and different physical assumptions. Every interval is conditional on at least one admissible fit. These are deterministic bounds, with no statistical confidence level attached.

| Inputs allowed to vary | Additional assumption | Held-out prediction |
|---|---|---|
| Six pairs $(a,q)$ and one squared sine $S_B$, each coefficient within 40 parts per million of its nominal value | Strictly increasing, strictly concave lapse in squared radius | At E, **21.50°–22.94°** |
| Only B and E, both $(a,q)$ within the same tolerance, no sky observation | Also dominant energy | At B, **40.58°–40.94°**. At E, **22.07°–22.32°**. Area between **98.95% and 100.016025%** of $16\pi$ |
| The same two clocks plus two comparisons at a third orbit, each natural log within $10^{-6}$ of the specified value | Same energy assumption and a known normal axis at the third site | Third radius **8.97–9.01**, shadow radius **28.49°–28.82°**, and a third probability within $2.2\times10^{-6}$ in log units |

Forty parts per million means a relative half-width of $0.00004$ on **each decoded coefficient**. In the first row $S_B=\sin^2\alpha_B$ has nominal value $3/7$. The other rows use no optical input. The allowed uncertainties in the underlying probabilities are a separate calculation below.

## Two reference orbits

The reference values at B are $(a,q)=(1/216,1/2)$, and at E they are $(1/1728,3/4)$. Both give the estimate of squared inner radius $H=4(1-q)^3/(27a)=4$. Exact equality at different slopes is the [vacuum criterion](TwoClockArea.md). Approximate equality needs a new argument.

For $a_i>a_j$ put $k=(H_j-H_i)/(a_i-a_j)$. For any trial squared radius $L>0$ the [finite lower bound](../lean/math/EventAreaFloor.lean) is

$$
L+(a_i+0.276/L)k < H_i\quad\Longrightarrow\quad L<h\le H_i.
$$

To see why, suppose $h\le L$. [The mean value theorem](../lean/math/EventAreaRate.lean) gives a location $u$ between the orbits with

$$
k=\frac{4(1-Q(u))^2D(u)}{27A(u)^2},\qquad
4u^2D(u)\le3k,\qquad H(u)-M(u)\le A(u)k ,
$$

where $M(x)=x(1-F(x))^2$, $Q=F-xA$ and $D=1-F-2xA$. If $u>L$, monotonicity of $xD(x)$ bounds $M(u)-M(L)$ by $uD(u)\log(u/L)$. Use $\log y\le0.368 y$ and $M(L)\le L$. When $u\le L$ we already have $M(u)\le L$. In either case $H_i\le L+(a_i+0.276/L)k$.

At the stated precision [the estimates](../lean/physics/EventAreaExample.lean) give $3.958<h<4.000641$. Density bounds and $0.03703\le A(p)\le0.03744$ yield [the angular ranges](../lean/physics/EventTwoForecast.lean). The [six-clock estimate](../lean/physics/EventSurveyPrecision.lean) uses interval bounds on tangent crossings with no pressure condition. Lean verifies [both degree conversions](../lean/physics/EventAngularBands.lean), including [21.93°–22.48°](../lean/math/EventAngularBands.lean) for the exact six-clock inputs.

## A third laboratory using two comparisons

Align one axis normal to the orbital plane. At an unknown common endpoint, let $X$ be the unshifted input compared with a positive momentum shift of the reference and $Y$ the unit position-shifted input against that same reference. Reserve $Z$, the unshifted input against the negative position shift, for testing.

Write $c(P)=-\log P/\pi$. For normal tidal coefficient $v>0$ and unknown proper duration $\tau$, the [normal-mode calculation](../lean/math/EventNormalPair.lean) gives

$$
B=\frac{\sin(\sqrt v\,\tau)}{\sqrt v},\quad
c(X)=1+(1-v)B^2,\quad c(Y)=c(X)+1+2B,\quad
c(Z)=1+(v^2-v)B^2 .
$$

Thus $B=[c(Y)-c(X)-1]/2$ and, when $B\ne0$, $v=1+[1-c(X)]/B^2$. This calculation does not require a usable full transfer matrix.

At $X=Y=\exp(-\pi\,2429/1944)\simeq0.01973474$ the [exact prediction](../lean/physics/EventNormalCrossing.lean) is $B=-1/2$, $v=1/486$ and

$$
Z=\exp\!\left[-\pi\left(1+\frac{(1/486)^2-1/486}{4}\right)\right]\simeq0.04328367 .
$$

This local identity follows from the oscillator alone. The two reference laboratories add a geometric prediction. With exact inputs the [third orbit](../lean/physics/EventNormalInference.lean) has $r=9$, $a=1/729$, $q=2/3$, $\sin^2\alpha=3/13$ and angular radius 28.70°–28.72°. A positive duration realizing both comparisons exists. The [uncertain version](../lean/physics/EventNormalForecast.lean) gives the third row of the table. The [arrival experiment](FlashClocks.md) uses fresh probes at other endpoints to test propagation.

## From raw tables to a certificate

The assumptions about input errors matter. Let $\epsilon$ bound the error in each natural log after removing one common offset per output row. The differences that recover the transfer blocks cancel such offsets. The maximum absolute row-sum error of each $3\times3$ block is at most $\delta=3\epsilon/\pi$. If the absolute probability error is at most $\eta$ and both sets of entries are at least $b_0>0$, use $\epsilon=\eta/b_0$.

Call the reconstructed blocks $A,B,C,D$ in this section only. Fit a skew matrix $W$ and symmetric $K$ with an orthonormal eigenbasis and ordered eigenvalues $\lambda\le a\le v$ with $a>0$. The proposed intercept is $q=a/v$. Use the maximum absolute row-sum norm and form the [residuals](../lean/math/EventClockResidual.lean)

$$
r_W=\|BW-WB-(D-A)\|,\qquad
r_K=\|BK-AW+WA+C\|.
$$

Require $s\|Z\|\le\|BZ-ZB\|$ for all skew $Z$ and $g\|X\|\le\|BX\|$ for all $X$. These [finite margin checks](../lean/math/EventClockMargins.lean) suffice. With $M$ the nine-by-three matrix for the skew commutator in the decoder, find nonzero candidate left inverses $N,L$ satisfying

$$
\|I-NM\|+2\|N\|s\le1,\qquad \|I-LB\|+\|L\|g\le1 .
$$

For $s>2\delta$ and $g>\delta$, define

$$
e_W=\frac{r_W+2\delta(1+\|W\|)}{s-2\delta},\qquad
e_K=\frac{r_K+2(\|A\|+\delta)e_W+\delta(2\|W\|+1+\|K\|)}{g-\delta}.
$$

[The spectral bound](../lean/math/EventSphericalEstimate.lean) gives $|\Delta a|\le e_K$ and $|\Delta q|\le2e_K/v$ even with different principal axes. The entire resulting interval for each coefficient must lie inside the chosen nominal window. A [certificate](../lean/math/EventMeasuredClock.lean) applies to every compatible underlying record in the stated log or absolute error model.

One [sufficient budget](../lean/physics/EventClockBudget.lean) for 40 parts per million around the trial coefficients is

| Parameter | Required bound |
|---|---:|
| Log error $\epsilon$ | $\le10^{-13}$ |
| Residuals $r_W,r_K$ | Each $\le10^{-14}$ |
| Margins $s,g$ | $\ge0.000035$, $\ge1.4$ |
| $a$ | $\ge0.00056$ |
| $\|A\|,\|W\|,\|K\|$ | $\le1.05$, $\le0.15$, $\le0.03$ |

These are sufficient conditions. Lean checks their consequences. A physical apparatus would have to justify its calibration and uncertainty budget independently. Extremely early readings can have poor margins. The calculation gives no assurance that a finite number of trials can attain the quoted accuracy economically.


## Reproducing a numerical example

The [numerical checks](../relational/check.mjs) generate synthetic tables
at radii $5.9,6,6.1,11.9,12,12.1$ with different durations and launch
orientations. Run `node relational/check.mjs` from the repository root.
For these six examples the smallest numerical margins are about
$0.00003691$ and $1.44167$. The trial uses the known synthetic matrices
to check residuals. A separate decoder receives only the 42 entries.
These floating-point checks illustrate the sufficient conditions.
They give no rigorous rounding certificate for the browser calculations.
