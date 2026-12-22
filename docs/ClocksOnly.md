# What clocks alone can tell us about spacetime

[Roadmap](RelationalRoadmap.md) · [Interactive example](../relational/OrbitSurvey.html) · [Lean check](../lean/checks/CheckClockArea.lean) · [Two input pairs](OneAxisSurvey.md)

Give each laboratory a small quantum system and let it follow a circular free-fall orbit. The laboratories send back probability tables. Remove their timestamps, distances, orientations and ordering. Can those numbers predict what light will do at an orbit left out of the data?

**Yes, in a specified class of static spherical spacetimes.** A dense survey fixes both functions of the outer metric in a common convention for time. It also fixes the gravitational source required there. A second result shows where this inference stops. Even exact observations outside the photon sphere can be compatible with a range of inner areas.

| In the data | In the model | Recovered |
|---|---|---|
| One usable table of 42 probabilities per site, with labelled preparation and comparison settings | Three spatial dimensions, static spherical geometry, circular geodesics and calibrated Gaussian probes | Proper time of each table, ordering of sites, areal radii and photon radius |
| No mass value, light signal, sky image or orbital coordinates | Dense coverage from the photon sphere to arbitrarily large radii, finite mass, dominant energy and regularity below | Two metric functions outside the photon sphere, density and principal pressures in geometric units, shadow angles and limiting arrival gaps |

A countable set of sites suffices. This is an exact inverse theorem conditional on a common fit. It is not an algorithm for recognizing all possible probability tables. In particular, agreement with a finite list cannot certify density or the behavior at infinity.

## A prediction at a missing orbit

Consider the [worked example](../lean/math/EventHaloSurvey.lean) with a nonzero source. The survey omits a laboratory. Identify it using two local comparisons along an axis perpendicular to the orbital plane. At a common endpoint compare an unshifted input and a unit position shift against the same momentum-shifted reference. Both probabilities are

$$
\exp(-\pi\,5999/4800)\simeq 0.01971577 .
$$

The [two readings](../lean/physics/EventClockMarker.lean) fix the vertical tidal coefficient to $1/1200$. In the example they select a unique radius of 20 in probe units. Now make a different comparison, starting a fresh probe at one light arrival and stopping it at the next arrival of the same winding direction. Compare the unshifted input with the negative position shift of the reference.

| Quantity withheld from the survey | Prediction at this receiver |
|---|---:|
| Angular radius of the shadow | $\sin^2\alpha=1/3$, between 35.26° and 35.27° |
| Limiting proper gap with the orbital motion | Approximately 100.66049 |
| Limiting proper gap against the motion | Approximately 52.29250 |
| Probability on a gate with the motion, starting at winding index $n\ge3$ | **Below 6%** |
| Probability on a gate against the motion, starting at $n\ge3$ | **Above 98%** |

The last two statements apply to a flash emitted at $6\le s<8$, with any initial orbital phase. The index counts full turns in the unwrapped arrival condition, starting at zero. The probabilities refer to the clock comparison. They say nothing about the brightness of an image. They require repeatable preparations, an aligned axis and identifiable arrivals. [The flash calculation](FlashClocks.md) explains the timing protocol.

Here is exactly what is special about this example. With the notation below, the survey gives $p=64$ and

$$
\bar a(400)=401/1024000,\qquad
\bar q(400)=1200\,\bar a(400),\qquad k(400)=10\,\bar a(400).
$$

The [finite probability test](../lean/math/EventOmittedTest.lean) holds for **every compatible completion** with these values and the stated source range. The [construction](../lean/math/EventHaloProfile.lean) uses $F(r^2)=(r-5)/(r+4)$ and $d(r)=1+1/r^2$. It [satisfies strict energy inequalities](../lean/math/EventHaloStress.lean) and has bounded mass. The rational squared radii above 64 other than 400 give one dense realization. Rational numbers are used to construct the example. The reconstruction does no arithmetic on site identifiers.

## Assumptions and coordinates

The forward model uses areal radius $r$, meaning a sphere has area $4\pi r^2$. Write $x=r^2$. The line element is

$$
ds^2=-F(x)\,dt^2+\frac{dr^2}{d(r) F(x)}+r^2d\Omega^2 .
$$

The [profile](../lean/math/EventSphericalProfile.lean) has an inner zero $F(h)=0$ with $h>0$, $A=F'>0$, $J=F''<0$ and $F\le1$ for $x\ge h$. The photon sphere has $x=p>h$ and $F(p)=pA(p)$. Put $b=A(p)$. Assume $J$ continuous for $x>p$ and the [independent factor](../lean/math/EventRadialSite.lean) $d$ positive and differentiable for $r>\sqrt h$. Circular timelike orbits have $x>p$. Unstable circular orbits are allowed.

With $H=dF$, write $m(r)=r(1-H)$, twice the conventional spherical mass in geometric units. Assume $m$ bounded above for $r>\sqrt p$. The [dominant inequalities](../lean/math/EventRadialMatter.lean) require $\rho\ge |P|,|T|$ throughout $r>\sqrt h$. Here $(-\rho,P,T,T)$ are the mixed Einstein entries multiplied by $r^2$. Interpreting them as physical stresses also uses Einstein's equation with positive coupling and zero cosmological constant.

The symmetry, the orbit family and the probe law are physical assumptions. The labelling of preparations fixes a time origin, signs and units. No external clock or list of positions enters the inverse map. The separate [event geometry construction](EventGeometry.md) addresses when a set of readings admits charts at all.

## From 42 numbers to a radial label

[Decode the transfer matrix](ClocksLight.md#recovering-the-clock) by taking logarithms and subtracting the reference column. Usability means the position response is invertible and the recovered rotation is unique. On a compatible table the orbital drift fixes its signed elapsed proper time. The [free-fall contraction](../lean/math/EventRadialTides.lean) and [local inverse](../lean/math/EventLocalClocks.lean) give three ordered tidal eigenvalues $\lambda<\bar a<v$ and the ratio $\bar q=\bar a/v$. With $Q=F-xA$ they obey

$$
\bar a=dA,\qquad \bar q=dQ,\qquad v=A/Q,\qquad
\lambda=\bar a+2dxJ F/Q .
$$

The derivative of $d$ cancels in that measured combination. In particular the observed slope $dA$ generally differs from the derivative of $dF$.

Use the inverse vertical tide as an observable label,

$$
z=\bar q/\bar a=F/A-x,\qquad
z'(x)=-FJ/A^2>0 .
$$

It [runs from zero to infinity](../lean/math/EventVerticalLabel.lean). The remaining tide gives its rate of change without knowing any distance,

$$
w(z)=x z'(x)=\frac{z(\bar a-\lambda)}{2\bar a}.
$$

Extend these quantities from the dense observations by continuity. Since $d\log r=dz/(2w)$, [relative radii](../lean/math/EventClockRatios.lean) follow from

$$
L(z)=\exp\left(\int_1^z\frac{du}{2w(u)}\right)=r(z)/r_0,\qquad r_0=r(1).
$$

The reference label 1 need not occur in the sample. No measured distance has been chosen for $r_0$.

## Why the absolute scale is identifiable

Form two integrals from the observed functions,

$$
N(z)=\int_1^z(1-\bar q)\,dL,\qquad
B(z)=\int_1^z3\bar a L^2\,dL .
$$

The [radial pressure identity](../lean/math/EventClockBalance.lean) is $P=\bar q+3r^2\bar a-1$. It gives $d(N-r_0^2 B)=-P\,dL$. The [mass identity](../lean/math/EventRadialMass.lean) is $m'=\rho$ with $m\ge\sqrt h$. Thus for $z\ge1$,

$$
|N-r_0^2 B|\le\frac{m(r)-m(r_0)}{r_0},
\qquad N\ge\frac{\sqrt h}{r_0}\log L .
$$

Finite mass keeps the first bound finite while the logarithm grows. Consequently the [absolute scale](../lean/math/EventClockScale.lean) is

$$
\boxed{r_0^2=\lim_{z\to\infty}\frac{N(z)}{B(z)}} .
$$

This step uses the entire tail of the survey. The proof supplies no uniform error bar at a fixed outer cutoff. In particular, loss of precision or limited coverage needs its own analysis.

## Both metric functions and the source

With the recovered $x_i=r_0^2 L(z_i)^2$ the infimum is $p$. Interpolate $\bar a,\bar q$ as functions of $x$. The [reconstruction](../lean/math/EventClockMetric.lean) is

$$
H(x)=\bar q+x\bar a,\qquad
W(x)=p\exp\left(\int_p^x\frac{\bar a(u)}{H(u)}\,du\right),
\qquad k(x)=H(x)/W(x).
$$

These are exactly $dF$, $F/b$ and $db$. In the convention $\tilde t=\sqrt b\,t$ the time coefficient is $-W$, and the radial coefficient is $1/H$. This convention fixes the angular speed of the circular photon to one. An absolute normalization of the static coordinate time was never observed.

The [source calculation](../lean/math/EventClockMatter.lean) requires just the first derivatives of the reconstructed mass and radial pressure, taken from the outside at the photon sphere,

$$
\rho=m'(r),\qquad P=H+2r^2\bar a-1,\qquad
T=\frac{r}{2}P'(r)+\frac{(\rho+P)r^2\bar a}{2H}.
$$

This reconstructs what a source would have to supply. Independent quantum matter dynamics remain open.

Finally the [optical predictions](../lean/math/EventClockOptics.lean) at any $x>p$ are

$$
\sin^2\alpha=\frac{\bar q}{x(k-\bar a)},\quad
C=\frac{2\pi\sqrt{\bar q}}{\sqrt k-\sqrt{\bar a}},\quad
D=\frac{2\pi\sqrt{\bar q}}{\sqrt k+\sqrt{\bar a}} .
$$

Here $C,D$ are limiting proper intervals between consecutive images in the two winding directions. The formulas survive changes of the metric inside the photon sphere that respect the assumptions.

## What the clocks cannot recover

The [sharp ceiling](../lean/math/EventShellClocks.lean) on the inner area is $4\pi m(\sqrt p)^2$. Equality holds exactly when the density vanishes between the inner zero and the photon sphere, including the latter. Under the dominant inequalities the pressures then vanish too. For a specific countable survey with $p=9$ and $H(9)=1/3$, the ceiling is $16\pi$. **Every area from $0.950625\cdot16\pi$ through $16\pi$ occurs with exactly the same tables.** This is a guaranteed interval of ambiguity. The proof makes no claim that its lower endpoint is minimal.

[The shell construction](RadialGeometry.md#an-invisible-shell) also preserves entire outgoing light records from a specified range of sources. [A more restrictive metric](TwoClockArea.md) has a different identifiability theorem. Inferring an inner zero does not by itself establish a global event horizon, a microscopic state count or black hole entropy.

## Context and reproduction

[Puetzfeld, Obukhov and Lämmerzahl](https://arxiv.org/abs/1805.10673) study recovering gravitational information with clocks. [De Falco, De Laurentis and Capozziello](https://arxiv.org/abs/2106.12564) study metric reconstruction using orbital frequencies. The question here concerns unknown radii, calibrated transition tables and the conditions that fix an overall length scale. Priority for this combination has not been established.

The main Lean names are `Radial.Clocks.Survey.reconstruction`, `Radial.Clocks.Survey.tensor`, `Radial.Clocks.example_selected` and `Radial.Shell.sharp` under `Theory.EventGeometry.Spherical`. From the [Lean project](../lean/) with its pinned dependencies, run

~~~sh
lake build math.EventAreaGates physics.EventClockMarker math.EventEchoEnergy math.EventEchoSource math.EventShellClocks math.EventClockMatter
lake env lean -DautoImplicit=false -DwarningAsError=true checks/CheckClockArea.lean
~~~

The [audit](audits/clock-area-2026-12-19.json) identifies the checked source versions and the three permitted axioms.
