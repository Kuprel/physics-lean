# What finite clock readings reveal about matter

[Research roadmap](RelationalRoadmap.md) · [48-entry protocol](FiniteMetric.md) · [12-entry example](TwelveProbabilities.md) · [Lean check](../lean/checks/CheckDensityContrast.lean) · [Audit](audits/density-contrast-2026-12-19.json)

Imagine observers on three orbits. The inner and outer observers estimate how much matter lies between them. The middle observer asks for the density right where the clock is moving. **The first question can have a precise answer while the second admits arbitrarily large answers**, even when the observers compare all their records.

This is a theorem about a family of spherical models in three space dimensions and one time dimension. The effective source is the one required by the Einstein equation with a fixed positive coupling and zero cosmological constant. The numbers below are scaled. For example, $\rho(r)$ is physical energy density multiplied by the coupling and by $r^2$. The pressures have the same factors. The shell mean uses the areal radius variable $dr$. It differs from a proper-volume average.

## The result in numbers

The [example](../lean/math/EventHaloProfile.lean) uses $F(r^2)=(r-5)/(r+4)$ and $D(r)=1+1/r^2$. Light originates at radius 6, inside the photon sphere at 8. In the construction the three main orbits have radii 16, 20 and 24. These values describe the true solution. The reconstruction receives no coordinates, clock times or numerical angular sizes.

| Quantity | True value | What the probabilities can constrain |
|---|---:|---|
| Radius, normalized lapse, squared sine of shadow angle and inverse radial coefficient at the middle orbit | $(20,160,1/3,401/640)$ | [48 selected entries](FiniteMetric.md) suffice for any chosen accuracy with suitable reference orbits and image index. |
| Scaled radial pressure there | $-77/1280$ | The same 48 entries suffice for any chosen accuracy. |
| Integral of $\rho$ from 16 to 24 | $3497/6720$ | Two 48-entry groups at the endpoints suffice for any chosen accuracy. |
| Mean of $\rho$ over the interval | $3497/53760$, about $0.06505$ | The same two groups determine the average to that accuracy. |
| Scaled density at the middle orbit | $81/1280$ | Even after granting the four **exact** middle outputs, every value in $[77/1280,\infty)$ is allowed. |

The [joint theorem](../lean/physics/EventDensityContrast.lean) uses all three groups of 48. For any target tolerances on the pressure and the two shell quantities there are reports with a positive allowed input error. All compatible dominant-energy fits within that error give the requested bounds. For the very same unperturbed reports, a family of alternatives keeps the four middle outputs and the two shell quantities **exactly** fixed while realizing the whole range of middle densities. The radial function of every alternative can even be required to stay within any chosen positive uniform distance of the original one.

The exact lower endpoint applies when the middle outputs are fixed at their true values. For pressure error less than $\tau$ the guaranteed density bound is instead $\rho>77/1280-\tau$. The data do not certify that any particular fit is the true one. The proof allows the reference orbits, the image number and the probability precision to depend on the target. It counts selected probabilities, not individual detections or the work of locating reference orbits.

[Changing the direction of motion](CrossingProbes.md) supplies the missing information. The new test uses repeated short runs at one event. It adds a type of observation that the circular survey lacks.

## Why pressure and shell measurements work

Use the [metric convention](OneAxisSurvey.md#which-assumptions-remain) with $x=r^2$, $W=F(x)/F'(p)$ at squared photon radius $p$, $H=D(r)F(x)$, and $a=\sin^2\alpha$ for the shadow. The [radial pressure formula](../lean/math/EventFinitePressure.lean) is continuous at every allowed orbit.

$$
P=H\left(1+2\,\frac{W-r^2 a}{W(1-a)}\right)-1 .
$$

In particular it needs no derivative of $D$. The [Einstein tensor calculation](../lean/math/EventRadialMatter.lean) gives

$$
\rho=-P-r F(r^2)D'(r)=\frac{d}{dr}\big[r(1-H)\big].
$$

Knowing $D$ at a point says little about its derivative there. But integrating the derivative gives the difference of two masses in the project's convention, $m(r)=r(1-H)$. At 16 and 24 the masses are $2293/320$ and $5165/672$. Subtraction gives the shell integral, and dividing by 8 gives the mean. [Lean verifies integrability](../lean/math/EventDensityAverage.lean) using dominant energy, with no additional continuity assumption on $\rho$. The [96-entry proof](../lean/math/EventNinetySix.lean) controls the two unknown radii and the two mass values simultaneously. An independent shell measurement outside the resulting interval would contradict the combined model and observation assumptions.

## Why even exact finite data leave a sharp ambiguity

There are two separate issues. First, change the radial factor to

$$
\widetilde D(r)=\frac{D(r)}{(1+f(r))^2},\qquad 1+f(r)>0.
$$

Keep the time coefficient fixed. The deflection and travel-time integrands both acquire the multiplier $1+f$. For each chosen ray, imposing two zero integrals against its original kernels preserves both quantities exactly. Include the radial travel time as well. The [unique interception equation](../lean/math/EventImageRows.lean) then picks the same impact parameter for that moving receiver. These constraints can be imposed for **any finite list** of allowed offsets, flashes and receivers, in both directions. [Equal durations and equal normal tides](../lean/math/EventImageGates.lean) give identical probability pairs for the specified normal clock. The [full realization proof](../lean/math/EventImageFrames.lean) supplies admissible histories for the alternative solution. Later, unselected entries may differ.

Second, require $f(20)=0$ and preserve the other sampled values and derivatives. The radial pressure at 20 stays fixed. The [central calculation](../lean/math/EventHaloFreedom.lean) gives

$$
\widetilde\rho(20)=\frac{81}{1280}+\frac{401}{16}f'(20).
$$

The [finite correction lemma](../lean/math/EventFiniteCorrection.lean) corrects a sequence of approximate fits to exact ones. Its reason is elementary. The finite list of linear readings has a finite-dimensional range. A linear right inverse on that range can be chosen continuously in the norm controlling both the correction and its derivative. One can thus cancel the small errors in the readings with small changes in both quantities.

* **No upper bound.** A [narrow rise](../lean/math/EventRisingSlope.lean) can have an arbitrarily large positive central slope, arbitrarily small height and only a small negative slope elsewhere. The rise and the corrections vanish outside $[19,21]$. The [energy test](../lean/math/EventHaloMargin.lean) allows arbitrarily steep decreases of the radial factor here. [The resulting metrics](../lean/math/EventHiddenDensity.lean) have finite mass and obey dominant energy.
* **The lower endpoint is possible.** Dominant energy requires $\rho\ge |P|$, so at these exact middle outputs the lower bound is $77/1280$. Equality needs $f'(20)=-1/8020$. In this example the radial null condition becomes $1+f+(r^3+r)f'\ge0$. The [limiting construction](../lean/physics/EventSaturationProfile.lean) leaves a margin at least $(r-20)^2$ inside the support. [Corrections divisible by $(r-20)^3$](../lean/physics/EventCubicEnergy.lean) preserve the inequality even at equality. Scaling this perturbation fills the missing interval. The [sharp range theorem](../lean/physics/EventDensityBoundary.lean) checks both directions.
* **The metric itself remains slightly ambiguous.** For each fixed finite experiment an open interval of radial coefficients is possible with dominant energy. The interval can shrink as observations improve. If we remove radial monotonicity and the energy assumptions, the [same data](../lean/math/EventFiniteObstruction.lean) admit every inverse radial coefficient from just above zero through $401/640$ at the middle location, still with finite mass.

This distinguishes finite observations from the [complete ideal survey](OneAxisSurvey.md), which can recover the density by differentiation. A different experiment that senses $D'$ directly would fall outside the finite ambiguity argument.

## Relation to other inverse problems

[Liesenborgs and De Rijcke](https://arxiv.org/abs/1207.4692) study degeneracies between mass distributions in gravitational lensing. [Ghosh and Debnath](https://arxiv.org/abs/2609.16844) study the recovery of a spherical metric function from a deflection profile. Here the data are finitely selected images at orbiting receivers, translated into clock probabilities. The constructive question is the entire set of point densities allowed while fixing those readings, the middle geometry and a shell integral under explicit energy conditions. These comparisons do not establish priority.

The [finite ambiguity audit](audits/finite-obstruction-2026-12-19.json) and the [sharp bound audit](audits/sharp-density-2026-12-19.json) cover the two stages of the single-point result. This work is separate from the [AdS/CFT project](U23Roadmap.md). It does not count microscopic states or derive a dynamical law for quantum backreaction.
