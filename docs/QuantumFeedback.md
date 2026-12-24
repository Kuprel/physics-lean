# Quantum clocks that drive their own expansion

[Roadmap](RelationalRoadmap.md) · [Interactive example](../relational/QuantumFeedback.html) · [Readout proofs](../lean/math/EventFeedbackReadout.lean) · [Tolerance](../lean/math/EventFeedbackTolerance.lean) · [Matter share](../lean/math/EventFeedbackComposition.lean) · [Launch](../lean/math/EventFeedbackLaunch.lean) · [Vacuum term](../lean/math/EventFeedbackVacuum.lean) · [Curvature](../lean/math/EventFeedbackCurvature.lean) · [Both constants](../lean/math/EventFeedbackIdentify.lean) · [Three events](../lean/math/EventFeedbackSeparate.lean) · [Eighth reading](../lean/physics/EventFeedbackPredict.lean) · [Interval](../lean/math/EventFeedbackInterval.lean) · [Window](../lean/math/EventFeedbackWindow.lean) · [Curved barriers](../lean/math/EventFeedbackBent.lean) · [Closed space](../lean/math/EventFeedbackClosed.lean) · [Open space](../lean/math/EventFeedbackOpen.lean) · [Sign](../lean/physics/EventFeedbackSign.lean) · [Which constant](../lean/physics/EventFeedbackSingle.lean) · [Both signs](../lean/physics/EventFeedbackSigns.lean) · [Records](../lean/physics/EventFeedbackRecord.lean) · [Margin](../lean/physics/EventFeedbackMargin.lean) · [Later event](../lean/physics/EventFeedbackLater.lean) · [Counted turns](../lean/math/EventFeedbackTurns.lean) · [Intervals](../lean/physics/EventFeedbackLocate.lean) · [Robust forecast](../lean/physics/EventFeedbackRobust.lean) · [Check](../lean/checks/CheckEventFeedback.lean) · [Audit](audits/feedback-single-2026-12-20.json)

Two two-level quantum systems share one expanding cell. One has a fixed
gap and acts as matter. The other has a gap that redshifts as the cell
grows and acts as light. Their mean energy gives a density and a
pressure, which drive the expansion through the Einstein combination.
The expansion in turn sets how far each clock has turned. In this
restricted model **three return probabilities predict a fourth, with no
time label and no gravitational coupling supplied**. The light and
matter returns at one event fix the coupling. The light return at a
second event then fixes the matter return there. When the coupling is
known, one light return is enough.

The prediction survives finite precision. It also needs no calibration:
under any natural local response in flat space, **the fourth return reads the sign of
the vacuum term**. It lies above, at or below the calibrated forecast as
the vacuum term is positive, zero or negative. Across natural responses
a larger vacuum term gives exactly a larger fourth return, and the
vacuum term fixes the coupling, so **four readings determine both
constants of the response**. An open space shifts the return like a
positive vacuum term, and a closed space like a negative one. **A third
event separates the two**: readings at three events fix the coupling, the
vacuum term and the curvature, and with them the launch rates and every
later reading. Seven readings predict an eighth.

For small constants the proofs give explicit numbers. In flat space the
fourth return puts the vacuum term in an interval and the sixth return in
a window, so a sixth return outside it shows curvature. In curved space
the fourth and sixth returns put the vacuum term and the curvature in
explicit intervals, the first two events pin the coupling, and the side
of the window gives the sign of the curvature. The vacuum term pushes the
expansion in proportion to the cube of the scale and the curvature in
proportion to the scale, so later returns weigh the vacuum term more:
from the fourth return to the sixth its effect grows about twelve times
and the curvature's about six times. A second window therefore detects a
vacuum term in curved space and gives its sign. Over the same small constants the forecast
of the fourth return moves by at most $7/1250$ in a history that reaches
light time $\pi$. In flat space, with inputs known only to
within $1/1000$, the fourth return still gives the sign of the vacuum term
once it falls outside $594/625$ to $608/625$, and so does a return at a later
event, at light time $5\pi/3$, outside $580/625$ to $617/625$. In a numerical
integration the later event detects a vacuum term about a hundred times smaller.

The geometry is classical and responds to the mean quantum energy. The
model assumes three space dimensions, a spatially flat, homogeneous and
isotropic expansion, an initial unit cell, a rest gap that stays fixed
and a light gap inversely proportional to the scale. The first results
also take the local metric law calibrated to the Einstein response, with
zero vacuum energy. The sections from the launch onward drop that
calibration, and the sections on curvature also drop flatness. Both
clocks gravitate. Each reading used to infer a phase must come from a
known half cycle of its clock. A return probability is a frequency over
repeated preparations, not a single click. Lean verifies the
implications from these hypotheses. It does not test whether nature
satisfies them.

## A numerical prediction

Prepare the matter clock with excited population $24/25$ and the light
clock with $7/25$. Take rest gap $3/4$ and light gap $1$. The coupling
is not given.

| Event | Light return | Matter return |
|---|---:|---:|
| First | $499/625$ | $577/625$ |
| Second | $247/625$ | **$601/625$ predicted** |

In [every admissible history](../lean/physics/EventFeedbackReadout.lean), for
every positive coupling and every time label, these three inputs on the
first half cycles force the fourth return to be **$601/625$**. They also
force the coupling $\kappa=75/\pi^2$, the scale $19/3$ and the Ricci
scalar $1458/(6859\pi^2)$ at the second event. [Some admissible
history](../lean/physics/EventFeedbackReadout.lean) with that coupling
produces exactly these three inputs, so the premises can be met. If the
scale were held at one, proper time would equal the light time and the
same second light return would give $577/625$ instead. That comparison
uses a fixed background, which does not solve the sourced equations.

The numbers work as follows. The first light return gives light phase
$\pi/3$. The first matter return gives matter phase $\pi/2$, so proper
time $2\pi/3$ in units of the inverse light gap. Those two times fix the
initial expansion rate $5/\pi$, and with it the coupling. The second
light return gives light phase $2\pi/3$. The solved history converts
that into proper time $20\pi/9$, so matter phase $5\pi/3$ and return
$1-\tfrac{48}{625}\cdot\tfrac12=601/625$.

## The same test with a known coupling

Take both gaps equal to one, populations $18/25$ and $7/25$, and
$\kappa=75/\pi^2$. A light return of $499/625$ on the first half cycle
gives light phase $\pi/3$. [In every admissible
history](../lean/physics/EventFeedbackReadout.lean) proper time is then
$2\pi/3$, the scale $19/6$, the Ricci scalar $11664/(6859\pi^2)$ and the
matter return **$247/625$**. A fixed background would give $499/625$.

The half-cycle condition cannot be dropped. [One admissible
history](../lean/physics/EventFeedbackReadout.lean) shows the light return
$499/625$ at light phases $\pi/3$ and $5\pi/3$. The matter returns there
are $247/625$ and more than $373/625$. A periodic reading alone does not
say which turn of the clock it came from.

## Readings known only to a tolerance

A return probability is estimated from finitely many trials, so every
input carries an error. The forecasts [depend continuously on the
inputs](../lean/math/EventFeedbackTolerance.lean) whenever the first
light time is positive. For any tolerance on the fourth return, some
tolerance on the three inputs achieves it in every admissible history
and for every positive coupling.

In the example, let each of the three inputs be known only to within
$1/1000$, with the same half-cycle conditions. Then in [every admissible
history](../lean/physics/EventFeedbackTolerance.lean) with a positive
calibrated coupling, the fourth return lies within $7/625$ of
$601/625$. The coupling lies between $71/\pi^2$ and $79/\pi^2$, and the
scale at the second event between $6.1$ and $6.6$. The fixed-background
forecast from the same second light return is at most $578/625$. The
coupled forecast is at least $594/625$, so the two stay apart.

The same tolerance reaches the vacuum term. [Under any natural response
in flat space](../lean/physics/EventFeedbackMargin.lean), with the first three
inputs within $1/1000$, the same half-cycle conditions and the matter phase
at the second event on its second half cycle, a fourth return
above $608/625$ shows $\Lambda>0$ and one below $594/625$ shows
$\Lambda<0$, with no bound on $\Lambda$. The calibrated cubic fitted at
the first event forecasts the fourth return to within $7/625$, and proper
time runs ahead of that cubic exactly when $\Lambda>0$. A numerical
integration, not part of the proofs, puts the two thresholds near
$\Lambda\pi^2=\pm0.19$, so at this precision a smaller vacuum term stays
hidden inside the forecast's tolerance.

## Four readings measure the matter share

In every history that solves the coupled equations, [proper time is a
cubic in light time](../lean/math/EventFeedbackComposition.lean):

$$
\tau=x+\frac{u x^2}{2}+\frac{w x^3}{12},\qquad u=h,\qquad w=\frac{\kappa A}{3}.
$$

The cubic is linear in the growth $u$ and the braking $w$. The light and
matter readings at two events, with light times $x_1<x_2$ and proper
times $\tau_1,\tau_2$, therefore determine both:

$$
u=\frac{2\left((\tau_1-x_1)x_2^3-(\tau_2-x_2)x_1^3\right)}{x_1^2x_2^2(x_2-x_1)},\qquad
w=\frac{12\left(x_1^2(\tau_2-x_2)-x_2^2(\tau_1-x_1)\right)}{x_1^2x_2^2(x_2-x_1)}.
$$

Their ratio $w/u^2=A/(A+B)$ is the matter share of the initial density.
A reading on a later half cycle can be inverted once its cycle count is
known, and the [records of the returns](#half-cycles-from-the-records)
supply that count.

In the example, the four returns $499/625$, $577/625$, $247/625$ and
$601/625$ give growth $5/\pi$, braking $18/\pi^2$, matter share
$18/25$ and coupling $75/\pi^2$. The last matter phase lies on its
second half cycle. The preparation gives the same share,
$mp/(mp+\nu q)=18/25$. This restates the forecast as a measurement:
the share read from the clocks must match the share computed from their
preparation.

## The response constants from the launch

The [four-dimensional
classification](../lean/math/EinsteinCalibration.lean) leaves two
constants in any natural local response: a vacuum term $\Lambda$ and a
coupling $\kappa$. In every coupled history [both are fixed at the
launch](../lean/math/EventFeedbackLaunch.lean):

$$
\kappa=-\frac{6K_0}{3A+4B},\qquad \Lambda=3H_0^2-\kappa(A+B).
$$

Here $H_0$ is the initial expansion rate and $K_0$ its rate of change in
proper time. The response attracts exactly when the expansion rate is
falling at the launch. A response with no Einstein part admits no coupled
history. The combination $H_0^2(3A+4B)+2K_0(A+B)$ equals
$\Lambda(3A+4B)/3$, so the calibrated law holds exactly when it
vanishes. Relative to light time, proper time, the scale and $a^2H$
advance at rates $1$, $H_0$ and $2H_0^2+K_0$ at the launch. The
condition therefore concerns how the two clocks begin to drift apart.
In the example it reads $82H_0^2+50K_0=0$. [With it, the forecast
$601/625$ follows](../lean/physics/EventFeedbackLaunch.lean) for every
natural response, with no calibration assumed.

## The fourth return reads the vacuum term

With a vacuum term the sourced equations have no closed form, but their
histories can still be compared with the calibrated forecast. Fit the
calibrated cubic to proper time at a first event, with any nonnegative
initial rate. [At every later event](../lean/math/EventFeedbackVacuum.lean)
proper time is ahead of the cubic when $\Lambda>0$ and behind it when
$\Lambda<0$. This holds for every coupling and every time label.

The proof compares proper time, the scale, $a^2H$ and the rate of $a^2H$
with the cubic and its first three derivatives at the same light time.
Each difference changes at a positive multiple of the next one. The last
difference is $\kappa A/6+2\Lambda a^3/3$ minus a constant, so it rises
with the scale when $\Lambda>0$ and falls when $\Lambda<0$. A sign
change then passes down the chain, at most once at each step. The fit
at the first event fixes the sign at every later one.

In the example, keep the three inputs and their half-cycle conditions,
and let the matter phase at the second event lie in its second half
cycle. [For every natural response](../lean/physics/EventFeedbackVacuum.lean)
the fourth return exceeds $601/625$ exactly when $\Lambda>0$, equals it
exactly when $\Lambda=0$ and falls below it exactly when $\Lambda<0$.
A measured fourth return thus tests the calibration and, when it fails,
gives the sign of the vacuum term. A numerical integration, not part of
the proofs, puts the fourth return near $619/625$ for $\Lambda=0.05$
and near $583/625$ for $\Lambda=-0.05$, in units of the squared light
gap.

## The fourth return bounds the vacuum term

The sign result above extends to an interval. Keep the three inputs of
the example and their half-cycle conditions, with the matter phase at the
second event at most $2\pi$. Let $D=\tau_t/\pi-20/9$ be the gap between
proper time at the second event, in units of $\pi$, and its calibrated
forecast.
Suppose $|\Lambda|\pi^2\le1/10$ in units of the squared light gap. Then,
[for every natural response](../lean/physics/EventFeedbackInterval.lean),

$$
\frac{19}{50}\Lambda\pi^2<D<\frac{41}{100}\Lambda\pi^2\quad(\Lambda>0),\qquad
\frac{2}{5}\Lambda\pi^2<D<\frac{9}{25}\Lambda\pi^2\quad(\Lambda<0).
$$

So [unless $\Lambda=0$](../lean/physics/EventFeedbackInterval.lean), $D$ is
nonzero and

$$
\frac{100}{41}<\frac{\Lambda\pi^2}{D}<\frac{25}{9}.
$$

A measured fourth return gives $\tau_t$ through the inverse on the second
half cycle, hence $D$. Since $D$ has the sign of $\Lambda$, it also picks
the case: $\Lambda\pi^2$ lies between $100D/41$ and $50D/19$ when $D>0$,
and between $25D/9$ and $5D/2$ when $D<0$. The ends of these intervals
differ by factors $41/38$ and $10/9$, about $8\%$ and $11\%$. A numerical
integration, not part of the proofs, puts $\Lambda\pi^2/D$ near $2.58$
for small $\Lambda$, inside both intervals.

The proof uses light time $X=\eta/\pi$ as the clock. Against it, proper
time $T=\tau/\pi$ has slope $a$, the scale has slope $R=\pi a^2H$, and
$R$ has slope $KA/6+2La^3/3$, with $K=\kappa\pi^2$, $L=\Lambda\pi^2$ and
matter share $A=18/25$. The fit at the first event pins the launch rate
$R(0)$: between $5-0.211L$ and $5$ when $\Lambda>0$, and between $5$ and
$5.027$ when $\Lambda<0$. Polynomials in $X$
then bound the scale from above and below up to the second event. A lower
bound follows from comparing second derivatives. An upper bound needs a
first-exit argument, because the vacuum term feeds back through $a^3$.
With the scale trapped, the chain of differences from the sign proof
carries each bound from the first event to the second. Every barrier step
reduces to finitely many rational inequalities. Two of them hold on a
whole interval and are certified on a mesh of 39 points, using that both
sides increase.

The range $|\Lambda|\pi^2\le1/10$, about $|\Lambda|\le0.010$, is an
assumption of the proof. It excludes the values $\Lambda=\pm0.05$ of the
numerical example above. No existence theorem for the sourced equations
is used: the bounds hold for every history that reaches the readings.

## Curvature acts like a vacuum term

A homogeneous space may be curved. With spatial curvature $k$ the
sectional curvature of spatial planes is $H^2+k/a^2$, and the timelike
one stays $-(K+H^2)$. The [Einstein tensor](../lean/math/EventFeedbackCurvature.lean)
of that second jet is $3(H^2+k/a^2)$ and $-2K-3H^2-k/a^2$ on the
diagonal. Under any natural response the rate of $a^2H$ against light
time becomes

$$
\frac{\kappa A}{6}+\frac{2\Lambda a^3}{3}-ka.
$$

The vacuum comparison then goes through unchanged. Fit the flat
calibrated cubic to proper time at one event. At every later event
proper time is ahead of the cubic when $\Lambda\ge0$ and $k\le0$, not
both zero, and behind it when $\Lambda\le0$ and $k\ge0$, not both
zero. An open space moves the forecast like a positive vacuum term, and
a closed space like a negative one.

In the example with the calibrated response, the
[fourth return](../lean/physics/EventFeedbackCurvature.lean) exceeds
$601/625$ exactly when space is open, equals it exactly when space is
flat and falls below it exactly when space is closed. With both terms
present, a fourth return above $601/625$ rules out every case with
$\Lambda\le0$ and $k\ge0$, and one below it every case with
$\Lambda\ge0$ and $k\le0$. One return cannot separate the two terms, but
a [third event](#a-third-event-separates-curvature) can. A numerical
integration, not part of the proofs, with $\Lambda=0$ and the coupling
fitted at the first event, puts the fourth return near $603.3/625$ for
$k=-0.05$ and near $598.7/625$ for $k=0.05$, in the same units. That
shift is about an eighth of the one from $\Lambda=\pm0.05$.

The comparison survives input errors. With the first three inputs within
$1/1000$, [a fourth return above $608/625$](../lean/physics/EventFeedbackMargin.lean)
rules out every case with $\Lambda\le0$ and $k\ge0$, and one below
$594/625$ every case with $\Lambda\ge0$ and $k\le0$, with no bound on
either constant. Under the calibrated response such a return shows an
open or a closed space. The same numerical integration puts the two
thresholds near $k\pi^2=-1.57$ and $k\pi^2=1.47$, so at this precision
only a strongly curved space is detected.

## A later event reads the vacuum term finely

The comparison with the cubic holds from any event to any later one, and
the vacuum term acts with the cube of the scale, so later events weigh it
more. [Fit the cubic at the second event](../lean/physics/EventFeedbackLater.lean)
instead of the first, from its light return $247/625$ and its matter
return $601/625$. Then read the matter return at a later event where the
light return is $499/625$ on the second half cycle of the light clock, at
light time $5\pi/3$. The calibrated history again gives $601/625$ there,
at matter phase $35\pi/3$. Suppose the matter phase there lies between
$11\pi$ and $12\pi$. Under any natural response in flat space, that
return exceeds $601/625$, equals it or falls below it exactly as
$\Lambda$ is positive, zero or negative.

With the three inputs known only to within $1/1000$, a return there above
$617/625$ shows $\Lambda>0$ and one below $580/625$ shows $\Lambda<0$. In
a curved space such a return rules out every case with $\Lambda\le0$ and
$k\ge0$, or every case with $\Lambda\ge0$ and $k\le0$, and under the
calibrated response it gives the sign of $k$. These proofs need no
barrier, only the comparison with the cubic and arithmetic on the cubic
itself.

A numerical integration, not part of the proofs, shows the gain. At this
precision the later return detects a vacuum term from about
$|\Lambda|\pi^2=0.0015$, against $0.19$ for the fourth return, and under
the calibrated response a curvature from about $|k|\pi^2=0.09$, against
$1.5$. The price is range. The matter phase stays between $11\pi$ and
$12\pi$ only for $\Lambda\pi^2$ between about $-0.0072$ and $0.0031$ in
flat space, and for $k\pi^2$ between about $-0.20$ and $0.41$ under the
calibrated response. Outside these ranges the matter return passes a
turning point before the later event, and the half-cycle condition fails.

## The fourth return fixes both constants

In flat space the fourth return gives more than the sign of $\Lambda$.
[Take two natural responses](../lean/math/EventFeedbackIdentify.lean)
whose histories, sourced by the same clocks, agree in proper time at one
positive light time. At every later light time the response with the
larger vacuum term has the larger proper time. Equal vacuum terms force
equal couplings, and then the two histories give the same proper time at
every later light time.

The proof compares the histories at equal size rather than at equal
time. Under a natural response the squared rate of the size against
light time,

$$
\left(a^2H\right)^2=\frac{\kappa(Aa+B)+\Lambda a^4}{3},
$$

is a fixed function of the size $a$. So each history determines the
light time at which it reaches each size. The rate of the gap between
those light times has the sign of the gap between the squared rates.
When $\Lambda_1<\Lambda_2$ that gap changes sign at most once, from
negative to positive. Agreement of proper time at the common event
forces the sizes to agree at some earlier light time. After it the
second history stays ahead in size, and therefore in proper time.

In the example the [three readings](../lean/physics/EventFeedbackIdentify.lean)
and the matter phase on its second half cycle make the matter return
rise with proper time. Across all natural responses whose histories give
these three readings, a larger vacuum term gives exactly a larger fourth
return, an equal one exactly an equal return, and an equal vacuum term
the same coupling. Four readings therefore fix both constants of the
response. The theorem shows the map from $\Lambda$ to the return is
strictly increasing. It does not give a formula for its inverse, because
the sourced equations have no closed form.

## A third event separates curvature

In curved space the squared rate of the size against light time is still
a fixed function of the size,

$$
\left(a^2H\right)^2=\frac{\kappa(Aa+B)+\Lambda a^4}{3}-ka^2.
$$

[Take two natural responses](../lean/math/EventFeedbackSeparate.lean) in
homogeneous spaces of any curvatures, whose histories, sourced by the same
clocks, agree in proper time at two positive light times. At every later
light time the response with the larger vacuum term has the larger proper
time, whatever the couplings and curvatures. Equal vacuum terms force
equal couplings and equal curvatures. If the histories also agree at a
third light time, all three constants agree, and the histories give the
same proper time at every positive light time.

The proof extends the comparison at equal size. Each event of agreement
forces the sizes to agree at some earlier light time. Both histories
start at size one, and between consecutive sizes where they meet, their
squared rates agree at some intermediate size. The difference of the
squared rates has the form $\alpha(Aa+B)+\beta a^2+\gamma a^4$, with
$\gamma$ a third of the difference of the vacuum terms. Such a
combination with three positive zeros is identically zero, because the
determinant of the three equations is positive. With two positive zeros
and $\gamma>0$ it is positive beyond the second, so after the second
event the history with the larger vacuum term pulls ahead.

In the example a [third event](../lean/physics/EventFeedbackSeparate.lean)
with light return $121/625$ has light time $\pi$, on the first half
cycle of the light clock. The flat calibrated history reaches proper
time $5\pi$ there, where the matter return is $(577+24\sqrt2)/625$,
about $610.9/625$. Take the matter phase there on its half cycle from
$3\pi$ to $4\pi$, the phases at the first two events on the half cycles
used above, and any natural response, in a space of any curvature, whose
history gives the readings $499/625$ and $577/625$ at the first event,
$247/625$ in light at the second and $121/625$ in light at the third.
The fourth return is $601/625$ and the sixth is $(577+24\sqrt2)/625$
exactly when both the vacuum term and the curvature vanish. When the
fourth return is $601/625$, the sixth lies above $(577+24\sqrt2)/625$
exactly when $\Lambda>0$ and below it exactly when $\Lambda<0$, and the
curvature then has the sign of $\Lambda$. So a fourth return on its flat
value cannot hide a vacuum term: the sixth return reveals it and its
sign.

A numerical integration, not part of the proofs, holds the fourth return
at $601/625$ by tuning $k$ for each $\Lambda$, with the coupling fitted at
the first event. In the units used above, $\Lambda=0.005$ needs
$k\approx0.041$ and puts the sixth return near $619.1/625$, while
$\Lambda=-0.005$ needs $k\approx-0.041$ and puts it near $601.2/625$. At
$\Lambda=0.02$ the matter phase has passed the end of its half cycle, so
the theorem's hypothesis fails there.

## In flat space the fourth return bounds the sixth

The interval method also reaches the third event of the previous
section. Write $D_2=\tau_t/\pi-20/9$ and $D_3=\tau_w/\pi-5$ for the gaps
between proper time at the second and third events, in units of $\pi$,
and the calibrated forecasts. Keep the readings of the previous section,
with the light return $121/625$ at the third event. Suppose space is flat
and $0<|\Lambda|\pi^2\le1/20$. Then,
[for every natural response](../lean/physics/EventFeedbackWindow.lean),

$$
\frac{23}{5}\Lambda\pi^2<D_3<\frac{109}{20}\Lambda\pi^2\quad(\Lambda>0),\qquad
\frac{24}{5}\Lambda\pi^2<D_3<\frac{43}{10}\Lambda\pi^2\quad(\Lambda<0).
$$

Together with the interval for $D_2$, this gives $D_2\ne0$ and

$$
\frac{21}{2}<\frac{D_3}{D_2}<\frac{29}{2}.
$$

So in flat space the fourth return predicts the sixth: the gap at the
third event lies between $10.5$ and $14.5$ times the gap at the second.

The window is a test of flatness. In a space of curvature $k$, with
$|\Lambda|\pi^2\le1/20$, take the matter phase at the second event on its
second half cycle. If $D_2\ne0$
and the measured ratio $D_3/D_2$ lies outside the window, then
[$k\ne0$](../lean/physics/EventFeedbackWindow.lean). When $D_2=0$, the
previous section already shows that a sixth return away from
$(577+24\sqrt2)/625$ means curvature. A numerical integration, not part
of the proofs, puts $D_3/D_2$ near $6.2$ for curvature alone and between
about $11.4$ and $13$ for a vacuum term alone in this range. Curvature
alone therefore lands well outside the window.

The proof reuses the barriers of the interval that hold on any stretch:
the floor when $\Lambda>0$ and the roof when $\Lambda<0$. Two new barriers
reach light time $\pi$. The roof when $\Lambda>0$ is certified on a mesh
of 35 points. The floor when $\Lambda<0$ has second derivative exactly
$9-p^3/30$, where $p$ is the roof, so its barrier inequality needs no
mesh. The range $|\Lambda|\pi^2\le1/20$, about $|\Lambda|\le0.005$, is an
assumption of the proof.

## In curved space the side of the window gives the sign of the curvature

Barriers that include the curvature term carry the window into curved
space. Keep the readings of the previous section in a space of curvature
$k$, with $|\Lambda|\pi^2\le1/30$, $|k|\pi^2\le1/3$ and the matter phase
at the second event on its second half cycle. Then
[for every natural response](../lean/physics/EventFeedbackSign.lean)
$D_2$ and $D_3$ lie strictly between linear forms in $\Lambda\pi^2$ and
$k\pi^2$. When $\Lambda\ge0$ and $k>0$,

$$
0.376\,\Lambda\pi^2-0.048\,k\pi^2<D_2<0.399\,\Lambda\pi^2-0.047\,k\pi^2,
$$

$$
4.423\,\Lambda\pi^2-0.299\,k\pi^2<D_3<5.085\,\Lambda\pi^2-0.288\,k\pi^2.
$$

The other three sign cases have brackets of the same kind, with
coefficients rounded outward to three decimals. So the fourth and sixth
returns confine both constants to an explicit region, one polygon for
each sign case. A numerical integration, not part of the proofs, shows
how tight it is. Curvature alone with $k\pi^2=0.1$ gives
$D_2\approx-0.0047$ and $D_3\approx-0.0293$, and the proved inequalities
then put $k\pi^2$ between $0.094$ and $0.106$ and $|\Lambda|\pi^2$ below
$0.0006$. With $\Lambda\pi^2=0.03$ and $k\pi^2=0.1$ they put $\Lambda\pi^2$
between $0.026$ and the assumed bound $1/30$, and $k\pi^2$ between $0.063$
and $0.136$. The [interactive example](../relational/QuantumFeedback.html)
draws this region for chosen constants and applies the intervals and
windows below to its gaps, and the [later test](#a-later-event-reads-the-vacuum-term-finely)
to its returns. Its returns come from the same kind of numerical
integration.

Solving the brackets for the constants gives
[explicit intervals](../lean/physics/EventFeedbackLocate.lean). When
$\Lambda\ge0$ and $k>0$,

$$
-2.11\,D_2+0.352\,D_3<\Lambda\pi^2<-3.39\,D_2+0.532\,D_3,
$$

$$
-37.3\,D_2+2.75\,D_3<k\pi^2<-50.1\,D_2+4.52\,D_3,
$$

and the other three sign cases have intervals of the same kind. Each
bound is a nonnegative combination of the brackets. The intervals drop
the sign conditions and the assumed ranges, so they are wider than the
region: for curvature alone with $k\pi^2=0.1$ they put $k\pi^2$ between
$0.093$ and $0.108$ over both signs of $\Lambda$.

The first two events also [pin the coupling](../lean/physics/EventFeedbackLocate.lean).
The proofs bound the launch rate $R_0=\pi H_0$ between linear forms in
$\Lambda\pi^2$ and $k\pi^2$, and the launch condition
$3R_0^2=\kappa\pi^2+\Lambda\pi^2-3k\pi^2$ turns those bounds into
bounds on the coupling. When $\Lambda\ge0$ and $k\ge0$,

$$
3r_-^2-\Lambda\pi^2+3k\pi^2\le\kappa\pi^2\le3r_+^2-\Lambda\pi^2+3k\pi^2,
$$

with $r_-=5-0.2542\,\Lambda\pi^2+0.0795\,k\pi^2$ and
$r_+=5-0.1499\,\Lambda\pi^2+0.0966\,k\pi^2$, and the other sign cases
are similar. Flat space without a vacuum term gives $\kappa\pi^2=75$.
For curvature alone with $k\pi^2=0.1$, the region and these bounds put
$\kappa\pi^2$ between $75.50$ and $75.62$; the numerical value is
$75.56$.

The same brackets show that the forecast of the fourth return does not
need $\Lambda=0$ or $k=0$. In a history that reaches light time $\pi$, with $|\Lambda|\pi^2\le1/30$ and
$|k|\pi^2\le1/3$, they keep $|D_2|$ below $3/100$, so the fourth return lies
[within $7/1250$ of $601/625$](../lean/physics/EventFeedbackRobust.lean). A
fixed background forecasts $577/625$ from the same light return, so the
effect of the feedback is about seven times this bound.

In all four sign cases, curvature moves $D_3$ about six times as much as
$D_2$, and the vacuum term about eleven to thirteen times as much. So the
side of the window gives the sign of the curvature. If $D_2\ne0$, a ratio $D_3/D_2\le21/2$ gives
[$kD_2<0$](../lean/physics/EventFeedbackSign.lean), and a ratio
$D_3/D_2\ge29/2$ gives $kD_2>0$. Each case reduces to a nonnegative
combination of the brackets, so the last step is linear arithmetic. A
ratio inside the window does not show that space is flat.

Without a vacuum term the brackets give a second window. Then
[for every natural response](../lean/physics/EventFeedbackSingle.lean) a
curvature $k\ne0$ puts the ratio between $6$ and $32/5$. So a ratio
outside that window shows a vacuum term, whatever its size. The two
windows do not overlap. If only one constant is present, a ratio below
$21/2$ shows that it is the curvature and a ratio above $32/5$ that it is
the vacuum term. A ratio between $32/5$ and $21/2$ therefore shows that
both are present.

The second window also gives the sign of the vacuum term. With the same
ranges and readings and $D_2\ne0$,
[a ratio $D_3/D_2\le59/10$](../lean/physics/EventFeedbackSigns.lean) gives
$\Lambda D_2<0$, and a ratio $D_3/D_2\ge32/5$ gives $\Lambda D_2>0$. The
lower edge is $59/10$ rather than $6$ because the brackets are rounded
outward: near $\Lambda=0$ a single sign case no longer keeps the ratio
above $6$. Outside the two windows the ratio and the sign of $D_2$
therefore give the signs of both constants. Below $59/10$ both have the
sign opposite to $D_2$. From $32/5$ to $21/2$ the vacuum term has the sign
of $D_2$ and the curvature the opposite sign. From $29/2$ up both have the
sign of $D_2$. A numerical integration, not part of the proofs, on a grid
over the assumed ranges finds ratios above $6.14$ whenever $\Lambda D_2\ge0$
and below $6.22$ whenever $\Lambda D_2\le0$, so the true boundary between
the two signs is narrow.

The proofs pin the launch rate in three steps: a crude bound
$4.3<R_0<5.7$ from the first event, barriers up to that event, and then
linear bounds on $R_0$ in $\Lambda\pi^2$ and $k\pi^2$. In each sign case a
floor and a roof of degree at most 7 hold the scale up to light time $\pi$. Their
barrier inequalities are certified at two corners of the case by mesh
certificates, 423 nodes in all and at most 64 for one mesh. Between the
corners the vacuum term enters linearly and the curvature term with a
fixed sign. Chains of differences with gap polynomials for each term
then give the brackets. The ranges $|\Lambda|\pi^2\le1/30$ and
$|k|\pi^2\le1/3$, about $|\Lambda|\le0.0034$ and $|k|\le0.034$, are
assumptions of the proofs.

## Seven readings predict the eighth

Under a natural response in a homogeneous space of curvature $k$, the
launch rates follow from the constants:

$$
H_0^2=\frac{\kappa(A+B)+\Lambda}{3}-k,\qquad K_0=k-\frac{\kappa(3A+4B)}{6}.
$$

Readings at three events fix the constants, so they also
[fix the launch rates](../lean/math/EventFeedbackPredict.lean). In flat
space two events suffice. The launch condition therefore no longer needs
readings at the launch itself.

The three events also fix every later reading. In the example the six
readings [at the three events](#a-third-event-separates-curvature) single out the flat calibrated history,
with $H_0=5/\pi$ and $K_0=-41/\pi^2$. A light return of $247/625$ at a
fourth event, on the second half cycle of the light clock, puts that event
at light time $4\pi/3$. The calibrated cubic gives proper time $28\pi/3$
there, a matter phase of $7\pi$ and a
[matter return](../lean/physics/EventFeedbackPredict.lean) of exactly
$529/625$, the lowest value the matter return can take. This holds under
any natural response in a space of any curvature. Because the return is at
its minimum there, small changes of proper time move it only at second
order. A fourth event away from a turning point would test the constants
more sharply.

## Half cycles from the records

Every probe theorem places the phases of the two clocks on known half
cycles at its events. One periodic reading cannot supply that, but the
record of each return since the launch can. A phase that passed $\pi$
would, by the intermediate value theorem, have put its return at its
minimum on the way, and a phase that passed $2\pi$ would have brought it
back to $1$. So [the records fix the half cycles](../lean/physics/EventFeedbackRecord.lean).
Take events $0<s<t<w$ in the order of the time label. Suppose the light
return never equals its minimum $121/625$ before $w$, and the matter
return never equals its minimum $529/625$ before $s$, equals it at some
moment up to $t$, and never returns to $1$ between the launch and $t$.
Then the light phase is on its first half cycle at all three events, and the
matter phase is on its first at $s$ and its second at $t$. The reading of
the vacuum term in flat space and its sign from inputs known to within
$1/1000$ follow from the readings and these records alone. The signs of both
constants in curved space also use proper time at $w$, which the matter
return gives once its phase there is known to lie between $3\pi$ and $4\pi$. The records are
qualitative. They say only whether a return reached a turning point, not
what its other values were.

The later event of the fine reading needs counted turning points. A
continuous increasing phase whose cosine is one at two moments, and
nowhere between, advances by exactly $2\pi$ between them. So if the
matter return [equals one at exactly five moments](../lean/math/EventFeedbackTurns.lean)
between the launch and the later event, and afterwards reaches its
minimum $529/625$, its phase there lies between $11\pi$ and $12\pi$. If
the light return reaches its minimum $121/625$ by then but never returns
to one, its phase lies between $\pi$ and $2\pi$. With records of the
second event like those above, these give every half-cycle condition of
the later reading, exact or at finite precision.

## How the readings remove time

A clock with excited population $p$ whose phase has advanced by $z$
returns to its initial state with probability

$$
F(p,z)=1-2p(1-p)(1-\cos z).
$$

On $0\le z\le\pi$ the [inverse](../lean/math/EventFeedbackReadout.lean) is
$z=\arccos\left(1-\frac{1-F}{2p(1-p)}\right)$. On a later half cycle the
[inverse](../lean/math/EventFeedbackComposition.lean) shifts by whole
turns and changes sign on odd half cycles. The light gap redshifts, so
the light phase divided by its initial gap $\nu$ measures conformal time
$x$. The matter phase divided by the rest gap $m$ measures proper time
$\tau$. The relation between the two clocks is the expansion history.

Let $p,q$ be the matter and light populations, $A=mp$, $B=\nu q$, and
$h$ the initial expansion rate. In every history that solves the coupled
equations, [as functions of $x$](../lean/math/EventFeedbackHistory.lean),

$$
\tau=x+\frac{h x^2}{2}+\frac{h^2 A x^3}{12(A+B)},\qquad
a=1+hx+\frac{h^2 A x^2}{4(A+B)},\qquad
R=\frac{\kappa A}{a^3},\qquad
\kappa=\frac{3h^2}{A+B}.
$$

With the coupling known, $h=\sqrt{\kappa(A+B)/3}$. Otherwise a light time
$x_1>0$ and a proper time $\tau_1$ at one event give the positive root

$$
h=\frac{2(\tau_1-x_1)}{x_1^2/2+\sqrt{x_1^4/4+A x_1^3(\tau_1-x_1)/(3(A+B))}}.
$$

The predicted matter return at a second event with light time $x_2$ is
$F(p,m\,\tau(x_2))$. Every formula uses only the preparation, the two
gaps and readings. The theorems hold for every time label, because any
positive lapse gives the same relation between the clocks.

## What the modules supply

| Lean files | Result |
|---|---|
| [Spin](../lean/math/EventFeedbackSpin.lean), [Motion](../lean/math/EventFeedbackMotion.lean) | Normalized two-level states, the Hamiltonian expectation and the Born return probability. `Schrodinger.unique` derives the phases from the equations of motion. `Pair.Motion.probabilities` gives both readings. |
| [Source](../lean/math/EventFeedbackSource.lean) | Energy divided by volume gives density. Its volume derivative gives pressure. `Fluid.conservation` verifies continuity. |
| [Frame](../lean/math/EventFeedbackFrame.lean), [Gravity](../lean/math/EventFeedbackGravity.lean) | The [four-dimensional classification](../lean/math/EinsteinCalibration.lean), zero response at flat data and one calibrated scale select the Einstein combination. `World.every_law` and `World.full` verify both source components. |
| [Scale](../lean/math/EventFeedbackScale.lean), [History](../lean/math/EventFeedbackHistory.lean), [Gauge](../lean/math/EventFeedbackGauge.lean) | An explicit expanding solution. `History.Constraint.elapsed` and `.scale` force proper time and scale as functions of the light time. `Gauge.curve` realizes every positive change of time label. |
| [Coupled](../lean/math/EventFeedbackCoupled.lean) | `Pair.Coupled` forms the source from the evolving spins before any metric law is imposed. `Pair.iff_field` reduces it to the solved equations. `Pair.realization` provides solutions. |
| [Readout](../lean/math/EventFeedbackReadout.lean) | `Coupled.readout` and `Coupled.predicts` use one light return. `Coupled.calibrates` and `Coupled.forecasts` recover the coupling and predict across events. The examples are [`sample_*` and `probe_*`](../lean/physics/EventFeedbackReadout.lean). |
| [Tolerance](../lean/math/EventFeedbackTolerance.lean) | `Pair.stable` gives an input tolerance for every output tolerance, uniformly over histories and couplings. [`probe_tolerates`](../lean/physics/EventFeedbackTolerance.lean) proves the $1/1000$ example. |
| [Composition](../lean/math/EventFeedbackComposition.lean) | `unfringeOn_fringe` inverts a return on any known half cycle. `Coupled.composition` and `Coupled.reads_fraction` read the growth, braking, matter share and coupling from two events. [`probe_composition`](../lean/physics/EventFeedbackComposition.lean) gives $18/25$. |
| [Launch](../lean/math/EventFeedbackLaunch.lean) | `Coupled.constants` reads both response constants at the launch, and `Coupled.calibrated_iff` turns calibration into the launch condition. [`probe_launch`](../lean/physics/EventFeedbackLaunch.lean) uses that condition in place of calibration. |
| [Vacuum](../lean/math/EventFeedbackVacuum.lean) | `chain` passes signs along a chain of rates. `Coupled.vacuum` orders proper time against the calibrated cubic by the sign of $\Lambda$. [`probe_vacuum`](../lean/physics/EventFeedbackVacuum.lean) gives the example. |
| [Curvature](../lean/math/EventFeedbackCurvature.lean) | `einstein_sectional` gives the Einstein tensor of a jet with two sectional curvatures. `Curved.rate_law` and `Curved.departure` extend the vacuum comparison to curved space. [`probe_curvature` and `probe_open`](../lean/physics/EventFeedbackCurvature.lean) give the example. |
| [Identify](../lean/math/EventFeedbackIdentify.lean) | `Rising.inv_deriv` differentiates inverses on an interval. `History.overtakes`, `.separate` and `.agree` compare two histories at equal size. `Coupled.identify` orders proper time by the vacuum term and fixes the coupling. [`probe_identifies`](../lean/physics/EventFeedbackIdentify.lean) gives the example. |
| [Separate](../lean/math/EventFeedbackSeparate.lean) | `gap_roots`, `gap_sign` and `gap_pair` limit the positive zeros of a difference of squared rates. `History.three_meets` and `.overtakes_two` compare histories that agree at several events. `Curved.three_events` fixes all three constants from three events, and `Curved.two_events` orders proper time by the vacuum term after two. [`probe_certifies` and `probe_orders`](../lean/physics/EventFeedbackSeparate.lean) give the example. |
| [Predict](../lean/math/EventFeedbackPredict.lean) | `Curved.launch` gives the launch rates from the constants. `Curved.launch_rates` and `Coupled.launch_rates` fix them from three events, or from two in flat space. [`probe_launch_rates` and `probe_eighth`](../lean/physics/EventFeedbackPredict.lean) give the example. |
| [Interval](../lean/math/EventFeedbackInterval.lean) | `stays` is a first-exit lemma and `passes` a chain lemma with a strict fit. `poly` evaluates coefficient lists, `Mesh.holds` turns a finite mesh into an inequality on an interval, and `Flat.lower`, `Flat.upper` and `Flat.track_to` give barriers and the chain in light units, and `Flat.rate_above` and `Flat.rate_below` pin the launch rate. `Flat.above` and `Flat.below` bound proper time at the second event, and [`probe_interval` and `probe_ratio`](../lean/physics/EventFeedbackInterval.lean) give the example. |
| [Window](../lean/math/EventFeedbackWindow.lean) | `Flat.above_late` and `Flat.below_late` bound proper time at light time $\pi$, with a roof certified on a mesh and a floor whose second derivative is exact. [`probe_window`](../lean/physics/EventFeedbackWindow.lean) bounds the sixth return by the fourth in flat space, and `probe_detects` turns a ratio outside the window into a proof of curvature. |
| [Curved barriers](../lean/math/EventFeedbackBent.lean) | `Bent` states the curved equations in light units. `stays_two` is a two-sided first exit, `Bent.between` holds a floor and a roof at once, and `Bent.track_at` is the chain with gap polynomials for the vacuum term and the curvature. `Bent.crude`, `Bent.boot` and `Bent.launch_rate` pin the launch rate, and [`probe_bent_units`](../lean/physics/EventFeedbackBent.lean) gives the example. |
| [Closed space](../lean/math/EventFeedbackClosed.lean), [Open space](../lean/math/EventFeedbackOpen.lean) | Floors and roofs of degree at most 7 with mesh certificates at two corners of each sign case. `Bent.posClosed`, `Bent.negClosed`, `Bent.posOpen` and `Bent.negOpen` bound $D_2$ and $D_3$ by linear forms in $\Lambda\pi^2$ and $k\pi^2$. |
| [Sign](../lean/math/EventFeedbackSign.lean) | [`probe_region`](../lean/physics/EventFeedbackSign.lean) bounds $D_2$ and $D_3$ by linear forms in $\Lambda\pi^2$ and $k\pi^2$ for each sign case. `ratio_closed` and `ratio_open` turn brackets into signs, and [`probe_sign`](../lean/physics/EventFeedbackSign.lean) reads the sign of the curvature from the side of the window. |
| [Which constant](../lean/physics/EventFeedbackSingle.lean) | `probe_curvature_window` puts $D_3/D_2$ between $6$ and $32/5$ when $\Lambda=0$ and $k\ne0$. `probe_detects_vacuum` turns a ratio outside that window into a proof that $\Lambda\ne0$, `probe_which` says which constant is present when only one is, and `probe_both` shows both from a ratio between the windows. |
| [Both signs](../lean/math/EventFeedbackSigns.lean) | `ratio_sign` turns brackets on each side of a window into a sign. [`probe_vacuum_sign`](../lean/physics/EventFeedbackSigns.lean) reads the sign of the vacuum term from the side of the window from $59/10$ to $32/5$, and `probe_signs` combines it with `probe_sign`. |
| [Records](../lean/math/EventFeedbackRecord.lean) | `phase_below` is the intermediate value step. [`probe_halves` and `probe_last_half`](../lean/physics/EventFeedbackRecord.lean) derive the half cycles of the light clock at the first three events and of the matter clock at the first two from the records of the returns, and `probe_recorded_vacuum` and `probe_recorded_signs` restate the vacuum reading and both signs with records in place of half cycles. |
| [Margin](../lean/math/EventFeedbackMargin.lean) | `fringe_rises` orders matter returns on the half cycle from $\pi$ to $2\pi$. [`probe_fit`](../lean/physics/EventFeedbackMargin.lean) fits the calibrated cubic at a first event read to within $1/1000$ and bounds its forecast. `probe_margin` reads the sign of the vacuum term from inputs known to within $1/1000$ and a fourth return outside $[594/625, 608/625]$. `probe_curved_margin` gives the curved-space version, and `probe_open_margin` reads the sign of the curvature under the calibrated response. `probe_recorded_margin` uses records in place of half cycles. |
| [Later event](../lean/math/EventFeedbackLater.lean) | `Pair.Coupled.cubic`: with no vacuum term, proper time follows the calibrated cubic fitted at any event. `fringe_rises_late` orders matter returns on the half cycle from $11\pi$ to $12\pi$. [`probe_later_vacuum`](../lean/physics/EventFeedbackLater.lean) reads the vacuum term from the matter return at light time $5\pi/3$, with the cubic fitted at the second event. `probe_later_fit` bounds that forecast from inputs known to within $1/1000$, and `probe_later_margin`, `probe_later_curved_margin` and `probe_later_open_margin` give the signs from a return outside $[580/625, 617/625]$. |
| [Counted turns](../lean/math/EventFeedbackTurns.lean) | `next_return`: a continuous increasing phase whose cosine is one at two moments and nowhere between advances by $2\pi$. `five_returns` places a phase between $11\pi$ and $12\pi$ from five returns to one and a later minimum. [`probe_later_halves`](../lean/physics/EventFeedbackTurns.lean) derives the half-cycle conditions of the later reading from records, and `probe_recorded_later_vacuum`, `probe_recorded_later_margin` and `probe_recorded_later_open_margin` restate the later reading with records. |
| [Counted returns](../lean/math/EventFeedbackCount.lean) | `count_lower` and `count_upper` bound an increasing phase by the number of moments at which its cosine is one. With no bound on the constants, [`probe_curved_count`](../lean/physics/EventFeedbackCount.lean) reads a sign at the second event: a return to one gives $\Lambda>0$ or $k<0$, and no minimum gives $\Lambda<0$ or $k>0$. `probe_later_curved_count` does the same at the later event with six returns to one or at most five minima. `probe_count` and `probe_later_count` treat flat space. |
| [Intervals](../lean/math/EventFeedbackLocate.lean) | [`probe_constants`](../lean/physics/EventFeedbackLocate.lean) solves the brackets for the constants: in each sign case, $\Lambda\pi^2$ and $k\pi^2$ lie between linear forms in $D_2$ and $D_3$. `coupling_between` and [`probe_coupling`](../lean/physics/EventFeedbackLocate.lean) bound the coupling through the launch condition. |
| [Robust forecast](../lean/math/EventFeedbackRobust.lean) | `probe_band` bounds the return near a matter phase of $5\pi/3$, and [`probe_robust`](../lean/physics/EventFeedbackRobust.lean) keeps the fourth return within $7/1250$ of $601/625$ for $|\Lambda|\pi^2\le1/30$ and $|k|\pi^2\le1/3$ in a history that reaches light time $\pi$. |

## What remains open

The response of geometry to mean quantum energy is still an input. The
classification assumes a local, natural response in four dimensions, and
the source is the mean energy of the clocks. Deriving that response from
consistency of the probabilities alone is open, and so is any quantum
treatment of the geometry. Readings at three events fix the launch rates
only through the constants, without a formula. In flat space the fourth
return determines $\Lambda$, but the proof gives no formula for it. For
$|\Lambda|\pi^2\le1/10$ it gives an interval whose ends differ by at most
$11\%$. Narrower intervals, or larger $|\Lambda|$, need tighter barriers. In curved space a third
event separates $\Lambda$ from $k$, again without a formula. For
$|\Lambda|\pi^2\le1/30$ and $|k|\pi^2\le1/3$ the fourth and sixth returns
put both constants in explicit intervals, the first two events pin the
coupling and the side of the window gives the sign of $k$. Narrower
intervals, or larger constants, need tighter barriers. These curved-space
intervals and windows assume exact readings; only the comparisons of the
fourth return and of the later return with the calibrated cubic are
proved with input errors. The dimension, the symmetry and the gap
laws remain assumptions. Near a turning point of a clock, where its
return is extreme, small input errors move the inferred phase a lot, so
the input tolerance must shrink there. The third event of the window
sits at such a point of the light return, where an error $\epsilon$ in
the return moves the inferred light time by order $\sqrt\epsilon$.

## Context

Letting a classical metric respond to the expectation value of quantum
stress is the semiclassical approximation discussed by Møller (1962) and
Rosenfeld (Nucl. Phys. 40, 353, 1963). Using one quantum system as the clock for
another goes back to [Page and Wootters](https://doi.org/10.1103/PhysRevD.27.2885).
Here the clocks also source the expansion that relates them, and the
proofs track which inputs a prediction needs. No priority claim is
intended.

## Verification

The [check](../lean/checks/CheckEventFeedback.lean) covers 2,469 proofs in
68 project modules, counting dependencies, and allows only `propext`,
`Classical.choice` and `Quot.sound`. Run it from `lean/`:

```sh
lake build physics.EventFeedbackComposition physics.EventFeedbackLaunch physics.EventFeedbackTolerance physics.EventFeedbackPredict physics.EventFeedbackLocate physics.EventFeedbackRobust physics.EventFeedbackSingle physics.EventFeedbackSigns physics.EventFeedbackRecord physics.EventFeedbackMargin physics.EventFeedbackLater physics.EventFeedbackTurns physics.EventFeedbackCount
lake env lean -DautoImplicit=false -DwarningAsError=true checks/CheckEventFeedback.lean
```

The [audit](audits/feedback-turns-2026-12-20.json), made before the
counting module and before the results with fixed numbers moved to
`lean/physics`, records the sources and the combined count for all
eighteen relational checks.
