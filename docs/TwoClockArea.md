# When do two clocks fix a horizon area?

[Roadmap](RelationalRoadmap.md) · [Uncertain data](ClockForecast.md) · [Independent radial coefficient](RadialGeometry.md) · [Lean check](../lean/checks/CheckClockArea.lean)

**Two distinct orbits agreeing on an area estimate force the entire exterior to be vacuum in this model.** If there is no such pair, a whole open interval of areas can give exactly the same clock experiments. This is an if-and-only-if statement for a particular class of spherical metrics. Both the pressure assumption and the relation between the two metric coefficients matter.

## The data test

Assume there is at least one compatible fit in the class below. Take any collection of [usable clock tables](ClocksLight.md#what-a-record-means). For table $i$ read the squared rotation rate $a_i$ and the ratio $q_i$ of the middle to the largest tidal eigenvalue. Compute

$$
H_i=\frac{4(1-q_i)^3}{27 a_i},\qquad \widehat{\mathcal A}_i=4\pi H_i.
$$

[The decision theorem](../lean/physics/EventSurveyDecision.lean) applies to finite or infinite collections, including repeated measurements of one orbit.

| Condition on the tables | What every admissible explanation must respect |
|---|---|
| Some $a_i>a_j$ have $H_i=H_j$ | The inner area is $4\pi H_i$. The exterior has the Schwarzschild profile and all orbit locations and shadow radii follow. |
| No such pair exists | There are compatible exteriors with a nonempty open interval of inner areas, even preserving every measured orbit's full clock history for all launch orientations. |
| Some $a_i>a_j$ have $H_i>H_j$ | The starting assumption of compatibility fails. Even nonnegative density rules out this order. |

For example, $(a_i,q_i)=(1/216,1/2)$ and $(a_j,q_j)=(1/1728,3/4)$ both give $H=4$. The area is $16\pi$. The predicted radii are 6 and 12 and the predicted squared sines of the shadow angles are $3/7$ and $1/7$. A [third table](../lean/math/EventThirdClock.lean) with $q=5/6$ must give radius 18, slope $1/5832$ and squared sine $3/43$. Neither a mass nor an optical angle was entered. The [uncertainty analysis](ClockForecast.md) replaces exact equality by a conditional interval.

## Why equality is decisive

Use $x=r^2$ and the line element

$$
ds^2=-F(x)dt^2+\frac{dr^2}{F(x)}+r^2d\Omega^2 .
$$

Keep the [profile hypotheses](../lean/math/EventSphericalProfile.lean) of the [orbit survey](OrbitSurvey.md). Thus $F(h)=0$ at a positive inner squared radius, $A=F'>0$, $J=F''<0$, $F\le1$, and $F(p)=pA(p)$ at the photon sphere $p>h$. Take circular free fall with $x>p$. The observed line has slope $a=A(x)$ and intercept $q=F(x)-xA(x)$.

The [mixed Einstein tensor](../lean/math/EventSphericalSource.lean), multiplied by $x$, is diagonal with entries $(-D,-D,T,T)$, where

$$
D=1-F-2xA=1-q-3xa,\qquad T=x(3A+2xJ).
$$

Use the inequalities $D\ge0$, $-D\le T\le D$ on $x\ge h$. These express dominant energy for the corresponding source with positive gravitational coupling and zero cosmological constant. In these coordinates $g_{tt}g_{rr}=-1$ entails radial pressure equal to minus the density. [Jacobson discusses this restriction](https://arxiv.org/abs/0707.3222).

Set $M=x(1-F)^2$ and let $H$ be the same expression as for a table, evaluated at $x$. [Two exact identities](../lean/math/EventSphericalSize.lean) give the single-clock upper bound $h\le H$,

$$
M(h)=h,\qquad M'=(1-F)D\ge0,\qquad
27a(H-M)=D^2\big[D+3(1-q)\big]\ge0 .
$$

The [change of the estimate](../lean/math/EventTwoClockArea.lean) is

$$
H'=\frac{4(1-q)^2(-J)}{27A^2}D .
$$

Two different slopes mean two different radii. If their estimates agree, the mean value theorem gives $D=0$ somewhere between them. Now $(xD)'=D-T\ge0$ propagates the zero inward and $(D/x)'=-(D+T)/x^2\le0$ propagates it outward. Thus $D=T=0$ throughout the exterior. The [global calculation](../lean/math/EventGlobalVacuum.lean) gives

$$
F(x)=1-\sqrt{h/x},\quad p=9h/4,\quad b=A(p)=4/(27h),\quad
x_i=(1-q_i)/(3a_i).
$$

The predicted shadow of a circular observer has $\sin^2\alpha_i=q_i/[x_i(b-a_i)]$. The [null paths](../lean/math/EventPassage.lean) and [optical threshold](../lean/math/EventPassage.lean) supply the propagation criterion.

## Why failure really leaves an interval

There are two separate obstructions to uniqueness.

1. **Distinct orbits with different estimates.** Density is positive everywhere. At a join $s$ sufficiently close to the inner zero, keep the entire exterior above $s$ and use the cubic
   $F(s)-A(s)t+J(s)t^2/2+c\,t^3$ at $x=s-t$. The value and first two derivatives match. [Control of both pressure bounds](../lean/math/EventCubicSafety.lean) allows a range of coefficients even if one inequality is tight. [Moving the root](../lean/math/EventHiddenArea.lean) gives an open interval of inner areas. The [same outer data](../lean/math/EventAreaCriterion.lean) include all orbit locations and the full angular thresholds. A [version for flashes](../lean/math/EventFlashDecision.lean) preserves all paths considered here when the sources have a fixed lower cutoff strictly outside the old inner zero.
2. **Just one distinct orbit.** Repeating the experiment at the same radius, even for every time, leaves extra freedom. If its original exterior is vacuum, the [replica construction](../lean/math/EventSingleOrbit.lean) supplies an alternative with positive density and the same local dynamics. For a small $\epsilon>0$ set $z=(1-q-\epsilon)/3$, $s=z/a$, $k=(q+2z)/q$, $b_0=\epsilon(1+k)^4/(3k)$ and $c=1-q-z-b_0/(1+k)^3$. The [profile](../lean/math/EventOrbitFamily.lean) is $F(su^2)=1-c/u-b_0u^2/(u+k)^3$. At $u=1$ it reproduces the tides and rotation. The preceding interior deformation then applies.

A concrete [indistinguishable pair](../lean/physics/EventTwinClock.lean) illustrates the size of the ambiguity. Compare Schwarzschild at $x=36$ to

$$
u=\sqrt{x/27},\qquad F(x)=1-\frac{19/u+125u/(u+4)^2}{64}
$$

at $x=27$. Both profiles approach one at infinity and satisfy the dominant inequalities. Both yield $a=1/216$, $q=1/2$, vertical tide $1/108$ and radial tide $-1/72$. Their clock experiments agree for **all times and orientations**.

| Result | Schwarzschild | Second profile |
|---|---:|---:|
| Area in units of $16\pi$ | 1 | Between 0.63529 and 0.63530 |
| Angular radius | 40.89°–40.91° | 37.68°–37.71° |

[The area bounds](../lean/physics/EventTwinBounds.lean) and [the angular calculation](../lean/physics/EventTwinSky.lean) imply that every area estimator using only this one-orbit history incurs greater than 22.3% relative error in at least one admissible case.

## How the conclusion changes with the assumptions

* **Weaker pressure assumption.** Keeping $D\ge0$ and $D+T\ge0$ admits
  $F_R(x)=1-2/\sqrt x+[(2/R-1)/(9-R^2)^3]\max(9-x,0)^3$
  for $1.95\le R\le2$. [All clocks and all shadow thresholds](../lean/math/EventAreaAmbiguity.lean) outside radius 3 agree while the inner radius is $R$. [The missing inequality fails](../lean/math/EventInnerSource.lean) when $R<2$.
* **Independent radial coefficient.** Even the full dominant inequalities permit an [invisible shell](RadialGeometry.md#an-invisible-shell) with the same range of radii. Its two metric coefficients are derived separately. [Dense clocks alone](ClocksOnly.md) still recover the geometry outside the photon sphere with a finite-mass hypothesis.
* **Global geometry.** The area is the area of the spherical inner zero in the stated exterior. Global extension, causal event horizons, quantum microstates and the coefficient in an entropy law are additional questions.

For related bounds on horizon, photon-sphere and shadow sizes see [Yang and Lü](https://arxiv.org/abs/2001.00027). The question in this note is which of the specified clock data force a unique area.
