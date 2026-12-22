# Clocks and light

[Open the example](../relational/ClocksLight.html) · [Two-clock test](TwoClockArea.md) · [Light arrivals](FlashClocks.md) · [Six-clock extension](OrbitSurvey.md) · [Roadmap](RelationalRoadmap.md) · [Lean check](../lean/checks/CheckClocksLight.lean)

Can an observer predict the angular radius of a black hole's shadow before looking at the sky? In one mathematical model, **42 quantum transition probabilities at one unknown endpoint** suffice. They also recover elapsed proper time, mass and orbital radius in the probe's units. A separate calculation follows the barrier encountered by light.

The model assumes a circular free-fall orbit in the exterior of a nonrotating Schwarzschild mass. It uses three spatial axes and one time dimension. The probe is an ideal Gaussian system coupled to geodesic deviation. The reference preparation, signed displacements and kinetic normalization supply a time origin, orientation and unit. The input has no timestamp, cycle count, orbital radius, mass, camera direction or image of the shadow.

What survives if we leave the radial metric function unknown? The [six-clock test](OrbitSurvey.md#the-six-record-test) uses one angular reading to bound a second one in a larger class of spherical exteriors. Under the dominant energy condition, [two reference orbits](ClockForecast.md) can bound both angles without a sky image. With an independent radial coefficient and finite mass [a dense set of clock records](ClocksOnly.md) also suffices. The [second viewer](../relational/OrbitSurvey.html) compares actual light paths.

## A prediction that can fail

Let $q$ be the weaker positive tidal eigenvalue divided by the stronger one. Under the model, $0<q<1$. The predicted **angular radii** satisfy

$$
\sin^2\alpha_{\rm orbit}=\frac{3(1-q)^2}{3-3q+q^2},
\qquad
\sin^2\alpha_{\rm hover}=(1-q)^2(1+2q).
$$

| What the probe gives | Radius in mass units | Orbiting observer | Hovering observer |
|---|---:|---:|---:|
| $q=1/2$ | 6 | $\sin^2\alpha=3/7$, about 40.89° | 45° |
| $q=3/4$ | 12 | $\sin^2\alpha=1/7$, about 22.21° | about 23.28° |

The first case is the threshold of radial stability. [The prediction and the half-ratio case](../lean/math/EventClockPrediction.lean) are exact. Lean proves the squared-sine identities. The decimal angles are numerical evaluations. A measured angular radius outside the uncertainty interval assigned in advance would challenge the combination of the orbit, probe, geometry and optical assumptions. This is a conditional consistency test. It does not distinguish the model from the same Schwarzschild theory used to derive it.

In the [offline example](../relational/ClocksLight.html), select **Double the barrier**. At the default orbit the 42 numbers stay fixed. The geometric answer becomes $\sin^2\alpha=1/5$, about 26.57°. **Reset** restores the original case. The demo generates model data with a matrix exponential. Its decoder receives just the six-by-seven table. The second calculation maximizes a radial optical potential and applies aberration. The browser uses floating-point arithmetic, independently of the exact Lean checks.

## What a record means

Each entry is a probability for a distinct comparison. Estimating one generally requires repeated preparations. An event here labels the same endpoint for all comparisons. Nobody has obtained 42 exact real numbers from a single quantum trial.

* The input columns are a reference, then unit position shifts on each of three axes, then unit momentum shifts on each axis.
* The first three rows apply a positive momentum shift to the evolved reference. The last three apply a negative position shift.
* Each entry compares that shifted reference with the evolved input using a squared overlap of normalized states.

[The first three rows](../lean/math/CoupledReadout.lean) and [the other three](../lean/math/EventFullReadout.lean) come from Weyl translations and a unitary implementation of the Jacobi flow. The positions and momenta live in the carried frame of the apparatus. Its initial orientation $Q$ can be any orthogonal matrix, including a reflection.

The underlying model has a symmetric time-varying tidal matrix $K(t)$. Its transfer matrix satisfies

$$
M'= \begin{pmatrix}0&I\\-K&0\end{pmatrix}M,\qquad
M(0)=I,\qquad M(t)=\begin{pmatrix}A&B\\ C&D\end{pmatrix}.
$$

Form $U$ by putting $[-B,A]$ above $[-D,C]$. The reference column gives $P_{i0}=\exp(-\pi\Vert U_i\Vert^2)$. The other columns give $P_{ij}=\exp(-\pi\Vert U_i-e_j\Vert^2)$. With $c_{ij}=-\log(P_{ij})/\pi$ this yields

$$
U_{ij}=(1+c_{i0}-c_{ij})/2,\qquad j=1,\ldots,6.
$$

The recovered matrix has information beyond a list of absolute amplitudes because the shifts are labelled and signed. No claim of minimality for the 42 settings is made.

## Recovering the clock

Let $\Omega$ denote the constant skew generator of rotation in the initial laboratory basis. The rotating force satisfies $K'=K\Omega-\Omega K$. [Differentiating the flow](../lean/math/EventRotationFlow.lean) gives two endpoint equations

$$
B\Omega-\Omega B=D-A,\qquad BK(0)=A\Omega-\Omega A-C .
$$

[Stack the entries](../lean/math/EventClockSolver.lean) of $BZ-ZB$ in the three independent skew coordinates of $Z$. Call this nine-by-three matrix $L$. Require $\det B\det(L^\top L)\ne0$. Solve the first equation by the left inverse $(L^\top L)^{-1}L^\top$, then the second with $B^{-1}$. An actual record must also [reproduce all 42 probabilities](../lean/math/EventOrbitForecast.lean) in a compatible circular model. Passing the determinant test alone is insufficient.

Put $K=K(0)$. The [two recovered compressions](../lean/math/EventClockArithmetic.lean) are

$$
a=-\tfrac12\operatorname{tr}(\Omega^2),\qquad
b=\operatorname{tr}(\Omega^2 K)/a,\qquad q=a/b.
$$

A stationary solution in rotating axes and a solution drifting linearly relative to it supply a clock even after many revolutions. For an explicit [arithmetic formula](../lean/math/EventTimeFormula.lean), set

$$
S=-\Omega^2(K+(a+b)I),\quad h=2a+b,\quad
X=-2\Omega S,\quad Y=bS,\quad P=hS,\quad R=-h\Omega S.
$$

Using $T(X,Y)=AX+BY$ and $\langle U,V\rangle=\operatorname{tr}(U^\top V)$ gives the signed elapsed proper time

$$
t=\frac{\langle T(P,R),T(X,Y)\rangle-\langle P,X\rangle}{\langle P,P\rangle}.
$$

[The drift identity](../lean/math/EventDrift.lean) proves this without unwrapping a phase. The denominator is nonzero. [Usability](../lean/math/EventOneClock.lean) holds for all sufficiently small nonzero times. [Analyticity](../lean/math/EventClockExceptions.lean) implies finitely many failed determinant tests on any bounded time interval. The result gives no uniform spacing of the failures. It makes no uniqueness claim at a failed test.

## Where the geometry enters

The smooth Schwarzschild chart is a hypothesis of this benchmark. The [coordinate-free reconstruction problem](EventGeometry.md) is separate. Write $m>0$ for the mass and $r>3m$ for the areal radius. The [geodesic calculation](../lean/math/EventOrbit.lean) fixes the orbital speed. [Curvature](../lean/math/EventOrbitCurvature.lean), [contraction with the velocity](../lean/math/EventOrbitJacobi.lean) and [a boost](../lean/math/EventOrbitSpectrum.lean) give the tidal matrix in radial, vertical and tangential axes

$$
D_0=\operatorname{diag}(-a-b,b,a),\qquad
a=m/r^3,\qquad b=a\left(1+3m/(r-3m)\right).
$$

[The connection](../lean/math/EventOrbitConnection.lean) and [parallel transport](../lean/math/EventOrbitParallel.lean) give a rotation $R(t)$ in the radial–tangential plane of rate $\sqrt a$. In the [laboratory](../lean/math/EventOrbitLab.lean) the force is $(R(t)Q)^\top D_0 R(t)Q$. The metric of this exterior and the prescription to use its tidal force are inputs. Geometry need not be entered as numerical data in the decoder.

Consequently $q=1-3m/r$. With $u=(1-q)/3$, the [inverse](../lean/math/EventOrbitInverse.lean) is $r=\sqrt{u/a}$ and $m=ur$. It determines the horizon area $16\pi m^2$ within this model. Counting microstates and deriving black hole entropy are open goals. A usable fit also [predicts the other transitions](../lean/math/EventOrbitForecast.lean) of this ideal probe at any two times.

## Where light enters

For an arriving null direction of conserved energy $E>0$ and total angular momentum magnitude $L$, use spherical symmetry to work in its orbital plane. The radial equation reads

$$
\dot x^2+L^2 V(x)=E^2,\qquad V(x)=(1-2m/x)/x^2.
$$

[The maximum](../lean/math/EventBarrier.lean) is $1/(27m^2)$ at $3m$. For $L^2<27m^2E^2$ there is [an affinely parameterized outgoing path](../lean/math/EventLightPath.lean) covering the open exterior. At equality [a circular null path](../lean/math/EventRayThreshold.lean) has those conserved quantities. It is the limiting barrier. It does not itself travel from $3m$ to the observer. We use the closed threshold cap of outward photon propagation. Looking back toward the source reverses the sky direction.

[The local frame](../lean/math/EventSkyFrame.lean) and [the aberration calculation](../lean/math/EventShadow.lean) convert this criterion to a circle on the observer's two-dimensional sky. If $H=27(m/r)^2(1-2m/r)$ and $w^2=m/(r-3m)$, the squared sine is $H$ for a hovering observer and $H/(1+(1-H)w^2)$ in orbit. This is the ideal geometric shadow against background illumination. It excludes radiation from nearby matter, lens brightness, plasma, spin and instrumental effects.

The connection to known calculations is important. [Dolan and collaborators](https://arxiv.org/abs/1406.4890) discuss tidal invariants of circular orbits. [Perlick and Tsupko](https://arxiv.org/abs/2105.07101) review angular shadow formulas and moving observers. The research question here is the inverse problem from a finite Gaussian table to a time and an optical prediction. Priority for this combination has not been established.

## What is identifiable?

* **Direction.** A usable table fixes a line through the center of the sky. [A proper half-turn](../lean/math/EventShadowAxis.lean) about the orbital normal leaves the complete probability history unchanged while reversing the center direction. The two opposite choices exhaust the ambiguity. The angular radius is unique.
* **Dimension of the probe.** [The response matrix](../lean/math/EventPairCount.lean) of any full Jacobi record with $n$ axes has rank $2n$, including at launch. A competing fit $P_{ij}=g_i h_j\exp(-\pi\Vert x_i-y_j\Vert^2)$ in $D$ real dimensions has rank at most $D+1$ after the same logarithmic reconstruction. The arbitrary gains $g_i,h_j$ are positive. The shifts may all be chosen anew. [The exact threshold](../lean/math/EventPairLimit.lean) is $D\ge 2n-1$. In the six-row case, five free real coordinates suffice with gains, four fail, and at least three **canonical pairs** are necessary. This result concerns Gaussian representations of one table. It places no general dimensional bound on arbitrary quantum systems or on the universe.
* **Global geometry.** In mass-one units at radius six, let $f_c(x)=(1-2/x)(1+c\,\chi(5-x))$ with $c\ge0$ and $\chi$ a smooth step from zero to one on $[0,1]$. Every $f_c$ agrees with the original lapse on $x\ge5$, including [all derivatives at six](../lean/math/EventInnerBarrier.lean). Any rule depending only on the local profile gives identical data. The maximum of $f_c(x)/x^2$ becomes $(1+c)/27$. The [radial allowance test](../lean/math/EventInnerCone.lean) now gives $\sin^2\alpha_{\rm orbit}=3/(7+8c)$. [Every smaller positive radius is possible](../lean/math/EventShadowFreedom.lean). This comparison uses smooth optical profiles and real radial velocities. The alternative profiles need not satisfy a vacuum equation or matter energy conditions. The full geodesic construction above covers Schwarzschild.

## What happens with finite precision?

Two different tests have different error budgets.

**Counting axes.** Let $\widehat M$ be the response decoded from measured entries. Choose any approximate left inverse $N$ and an upper bound $\epsilon$ on each absolute error in natural log probability. In maximum absolute row-sum norm the sufficient condition

$$
\Vert I-N\widehat M\Vert+\Vert N\Vert\,2n\epsilon/\pi<1
$$

[excludes a Gaussian fit with fewer than $n$ canonical pairs](../lean/math/EventPairTolerance.lean). This criterion also accounts for the inverse residual. The numerical value in the demo is an estimate from the simulated table.

**Predicting the angular radius.** Compare two exact model fits with every probability at least $d>0$ and absolute differences at most $\epsilon$. Let $\delta=3\epsilon/(\pi d)$. Take a lower bound $s>0$ for $\Vert BZ-ZB\Vert/\Vert Z\Vert$ on nonzero skew matrices and $g>0$ for $\Vert BX\Vert/\Vert X\Vert$ on nonzero matrices at the first fit. Usable fits have positive bounds. If $2\delta<s$ and $\delta<g$, put

$$
e_\Omega=\frac{2\delta(1+\Vert\Omega\Vert)}{s-2\delta},\qquad
e_K=\frac{2(\Vert A\Vert+\delta)e_\Omega+
\delta(2\Vert\Omega\Vert+1+\Vert K\Vert)}{g-\delta}.
$$

[The difference of the squared sines](../lean/math/EventShadowTolerance.lean) is at most $9e_K/(2b)$. If an independent bound on the tidal ratio is available, [the factor is at most $3/2$](../lean/math/EventAngleStability.lean) times that ratio error. These are comparisons of fits. They do not specify a statistical estimator or certify noisy elapsed times.

[Near launch](../lean/math/EventNearLaunch.lean), the radius-six and radius-twelve orbits above give arbitrarily close probabilities at usable endpoints although the squared sines differ by $2/7$. Exact identifiability alone provides no uniform precision there.

## Rechecking

Run the following commands in `lean/` after installing the project's Lean dependencies.

```sh
lake build math.EventShadowFreedom math.EventShadowAxis math.EventPairTolerance
lake env lean checks/CheckClocksLight.lean
```

The [check file](../lean/checks/CheckClocksLight.lean) rejects project axioms, imports from the physics and problem directories, and axiom dependencies other than `propext`, `Classical.choice` and `Quot.sound` in its imported math modules.
