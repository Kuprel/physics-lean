# What a passing clock can see

[Roadmap](RelationalRoadmap.md) · [The circular experiment](FiniteMatter.md) · [Crossing probes](../lean/checks/CheckCrossingProbes.lean) · [Precision](../lean/checks/CheckLaunchPrecision.lean)

At a given point, a clock on a circular orbit can miss a part of the curvature however long it runs. Give a second clock a radial velocity and the missing component affects its reading. In the spherical model **two specified velocities and one common probe direction determine the local density**. One velocity with both radial and sideways motion and four probe directions also determines the pressures. Neither decoder takes a numerical radius, a lapse or a timestamp as input.

This result concerns the effective source in the Einstein equation with positive coupling $\kappa$ and zero cosmological constant. It assumes a static spherical geometry, a known orientation relative to the center, controlled local velocities, and the calibrated Jacobi probe law. Exact answers require a limit over many runs. The calculation determines what a matter model would need to supply.

## A numerical prediction

In the [halo example](FiniteMatter.md), the circular light and clock data at finitely many orbits are compatible with every scaled density $y\ge77/1280$ at radius 20, even with fixed geometric outputs. Here $y=\kappa r^2\rho_{\rm physical}$, and the scaled radial pressure is $-77/1280$. The [stronger obstruction](../lean/physics/EventCircularBlind.lean) preserves **all 42 probabilities at every elapsed time and every initial orientation** of the circular probe at the selected orbits. The finitely many light paths specified by the survey still agree. Further light paths can differ.

Now launch in a radial direction at local speed $1/\sqrt{2}$ in units where light speed is one. Measure along a perpendicular axis. Write $K_{\rm pass}$ for the tide recovered from the probabilities. The [separating prediction](../lean/math/EventCrossingSignal.lean) is

$$
800 K_{\rm pass} - \frac{81}{320} = y.
$$

| Model | Scaled density $y$ | Tide at rest | Tide while passing | Increase |
|---|---:|---:|---:|---:|
| Lowest allowed density | $77/1280$ | $401/1024000$ | $401/1024000$ | $0$ |
| Reference halo | $81/1280$ | $401/1024000$ | $81/204800$ | $1/256000$ |

The difference is in tidal units fixed by probe calibration. It is a different quantity from the probabilities themselves. A failure of this prediction could challenge the assumed geometry, the launch conditions or the probe model.

## How to read the tide

Use an initially isotropic Gaussian packet. Choose one axis and a unit momentum shift at the output. Measure the squared overlap with the shifted output in two preparations. The [first](../lean/math/CoupledReadout.lean) uses the unshifted initial packet, the second a unit position displacement on that same axis. Pair the probabilities $X,Y$ at the same endpoint. Define

$$
c(x)=-\frac{\log x}{\pi},\qquad
d=\frac{c(Y)-c(X)-1}{2},\qquad
k=1+\frac{1-c(X)}{d^2}.
$$

Along a launch with continuous symmetric tidal matrix $K$, the [short-run expansion](../lean/math/EventLaunchLimit.lean) gives $d/t\to1$ and $(c(X)-1)/t^2\to1-K_{ii}(0)$. The proof uses the time parameter of the forward differential equation. The [decoder](../lean/math/EventLaunchPair.lean) uses only the two probabilities and takes the limit of $k$ as the **measured** nonzero $d$ tends to zero.

An [unordered set of pairs](../lean/math/EventLaunchBranch.lean) works if the points belong to one increasing branch of $d$ through launch, with arbitrarily small nonzero readings. This restriction excludes a later return to zero. [Countably many forward runs](../lean/math/EventLaunchSequences.lean) suffice. For any prescribed history, all sufficiently small positive target displacements are available. Those targets can depend on the history. The statement alone gives no procedure for selecting a branch from arbitrary data.

The nearby histories of the matrix may vary, and the axes may mix. The proof requires the correct tidal contraction **at launch** for each setting. It supplies consistent abstract histories and does not construct the subsequent spacetime geodesics of a physical instrument.

## What each velocity adds

Components below are in the local orthonormal frame ordered as time, radius, normal to the plane of motion, and tangential direction. This is an assumption about relative settings at one event. It does not supply positions on a spacetime grid. Let $K(v)$ use the same normal axis for each unit future four-velocity $v$. The [two comparisons](../lean/math/EventCrossingDensity.lean) give

$$
\begin{aligned}
\kappa\rho_{\rm physical}
   &= K(2,\sqrt2,0,1)-4K(1,0,0,0),\\
\kappa(\rho_{\rm physical}+P_{\rm physical})
   &=2\left[K(\sqrt2,1,0,0)-K(1,0,0,0)\right].
\end{aligned}
$$

“At rest” means momentarily at rest relative to the static frame at launch. The second equation turns the radial null energy condition into a comparison between measured tides. The exercise does not assume that inequality. If the orbit survey already supplies radius $r$, inverse radial coefficient $H$ and scaled pressure $P$, one extra radial channel suffices. Then $y=2r^2 K_{\rm pass}+H-1-2P$. This formula is continuous at every compatible geometric output.

## Four directions in a single laboratory

Choose $u=(3,2,0,2)$ and three mutually perpendicular unit axes $x=(2,2,0,1)$, $z=(2,1,0,2)$, $n=(0,0,1,0)$ in the rest space of $u$. The fourth setting is $(3x+4z)/5$. Write $X',Z',N',Y'$ for the four decoded tides. [Direct contraction of curvature](../lean/math/EventTiltFrame.lean) gives the [inverse](../lean/math/EventTiltSource.lean)

$$
a=\frac{25Y'-X'}{24},\qquad b=a+\frac{X'-Z'}3,\qquad
c=\frac{4b+a-X'}4,\qquad s=\frac{N'-9a+4c}4 .
$$

These determine every contraction $R(v,w,v,w)$ in the stated spherical class. One can predict a new setting before reading it. In particular

$$
\kappa(\rho_{\rm physical},P_{\rm physical},P_{\perp,\rm physical})
 = (s-2c,\ 2a-s,\ b+a+c).
$$

The [source calculation](../lean/math/EventRadialMatter.lean) in the orbit survey multiplies these same entries by $r^2$. A derivation of the source from an independent quantum matter state remains open.

## Recovering an unknown velocity

The known launch speed and angle can be dropped with [six settings](../lean/math/EventCrossingNoSpeed.lean). The reference laboratory must be momentarily at rest with respect to the static frame. It reads the tide $a$ on a perpendicular axis and $b$ on a radial axis. In the second laboratory observe along the relative motion ($L$), sideways in the radial plane ($D$), along a 3–4–5 combination of those two axes ($Y$), and normal to that plane ($N$). The orientations of the laboratories still matter.

Define $M=(25Y-9L-16D)/24$. The [unknown motion](../lean/math/EventCrossingMotion.lean) follows from

$$
\cos^2\theta=\frac{a-L}{a-b},\qquad
\sin^2\theta=\frac{L-b}{a-b},\qquad
\gamma^2=\frac{M^2}{(a-L)(L-b)},\qquad
v^2=1-\frac1{\gamma^2}.
$$

Here $\theta$ is measured from the radial direction. Under the model and dominant energy, the tests $M\ne0$ and $\gamma^2\ne1$ mean the velocity has nonzero radial and tangential parts. The formulas recover squared components and leave sign choices. With $C=\cos^2\theta$ and $S=\sin^2\theta$, the missing curvatures are

$$
c=\frac{\gamma^2(b S+a C)-D}{\gamma^2-1},\qquad
s=\frac{N-\gamma^2 a+(\gamma^2-1)C c}{(\gamma^2-1) S}.
$$

They give the same three source components as above. In a [worked case](../lean/math/EventCrossingNoSpeed.lean), the readings recover $v^2=9/25$, $C=9/25$, $S=16/25$ and $\kappa\rho_{\rm physical}=81/512000$. The latter multiplied by $20^2$ is $81/1280$. The [audit](audits/crossing-motion-2026-12-19.json) checks the reconstruction and examples.

## What precision buys

Keeping only one of the two probabilities can destroy identifiability even if one knows the order of **every** reading. For any two histories the [shifted probability](../lean/math/EventSingleRead.lean) can trace exactly the same decreasing range over suitably chosen short initial intervals. The same holds separately for the base probability if both launch tides are below one. This permits a different choice of durations for each single-channel test. Measuring the pair at the same endpoint removes this freedom.

Let $\Delta c_X,\Delta c_Y$ denote the errors in the two logarithmic costs relative to an ideal sequence with dial $d$. If $\Delta c_X/d^2\to A$ and $\Delta c_Y/d\to B$ with $1+B/2\ne0$, the [limiting estimate](../lean/math/EventLaunchError.lean) becomes

$$
1+\frac{K_{ii}(0)-1-A}{(1+B/2)^2}.
$$

Taking $A=B=0$ suffices. The quadratic scale matters even for exact records in the mathematical model. For **any** two histories with launch tides $k_1,k_2$, there exist [forward runs matched by dial](../lean/math/EventLaunchScale.lean) for which both cost differences, second history minus first, equal each other. They tend to zero, and after division by $d^2$ they tend to $k_1-k_2$. Simply shortening the runs while keeping a fixed precision cannot guarantee recovery.

## Context

Recovering curvature from relative accelerations has a long history, including [Szekeres's gravitational compass](https://doi.org/10.1063/1.1704788) and [Puetzfeld and Obukhov's solutions](https://arxiv.org/abs/1511.08465). There are also [compasses using relative clock rates](https://arxiv.org/abs/1805.10673). Here the mathematical data are pairs of Gaussian transition probabilities in a calibrated Jacobi model. The proof relates their untimed limits to the spherical density ambiguity. No priority claim is intended.

[Audit through density recovery](audits/crossing-probes-2026-12-19.json) · [Audit through the precision results](audits/launch-precision-2026-12-19.json)
