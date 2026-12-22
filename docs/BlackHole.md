# Black holes from two directions

**What is one quarter?** In units with $\hbar=c=k_B=1$, the
thermodynamic entropy is the size of the horizon divided by $4G$.
The size is a circumference in two space dimensions and an area in
three. The entropy itself varies from one black hole to another.

The two routes pose different questions. How many configurations of
particles leave the same macroscopic readings? How much heat divided
by temperature accumulates as a black hole grows? Both questions can
be asked inside precisely defined mathematical models.

| Model | Count occupied modes | Compute from spacetime |
|---|---|---|
| Rotating BTZ, two space dimensions and time | [Logarithmic count](ThermalCircle.md) at fixed left and right energies | [Heat integral](../lean/math/BTZHeatIntegral.lean) gives circumference divided by $4G_3$. |
| Charged spherical solution, three space dimensions and time | [Count at fixed fields](../lean/math/ConicalDegeneracy.lean) gives the coefficient $1/4$ at high energy. | [Heat integral](../lean/math/ConicalHeat.lean) gives area divided by $4G_4$. |
| Ordinary Schwarzschild, three space dimensions and time | An independent microscopic calculation remains open here. | [Escape, temperature and heat](../lean/math/SphericalHeat.lean) give the area law with physical constants kept symbolic. |

The first two rows use the **same circle spectrum**. The four-dimensional
charged solution has a higher-dimensional lift involving BTZ and a
two-sphere. It is asymptotically conical. It differs from an isolated
Schwarzschild black hole, and the construction does not establish an
AdS₄/CFT₃ duality. For background on these geometries see
[An, Cvetič and Papadimitriou](https://arxiv.org/abs/1602.01508).

## The charged example, step by step

| Step | Particle calculation | Spacetime calculation |
|---|---|---|
| 1. Choose the rules | Make $n$ copies of a pair of [lists of occupied modes](../lean/math/ThermalIsing.lean) on a circle. | Specify [Einstein, scalar and two gauge equations](../lean/math/ConicalEquations.lean) in a radial, spherical ansatz. |
| 2. Find the solutions | Calculate the spectrum and the thermal trace. An occupied state has left and right energies $E,F$. | [Solve and classify](../lean/math/ConicalSolution.lean) the smooth radial metric and signed electric field. There are two free constants $m,e$ at fixed scale and magnetic orientation. |
| 3. Fix how to compare | Choose the time and spatial translation charges $(E+F)/L$ and $E-F$. | Calculate [energy at infinity](../lean/math/ConicalEnergy.lean) and [electric flux](../lean/math/ConicalGauss.lean). Match the empty quantum state to a [specified vacuum](../lean/math/ConicalCalibration.lean) to set $G_4$. |
| 4. Identify what is lost | [Exactly the states with the same energy pair](../lean/math/ConicalDegeneracy.lean) give the same radial function and oriented electric field. | [Prove which signals escape](../lean/math/ConicalEscape.lean) and integrate the angular metric to [measure the horizon](../lean/math/ConicalMetric.lean). |
| 5. Calculate entropy | [Count at precisely prescribed levels](../lean/math/ThermalExact.lean). Take the leading logarithmic growth. | Find the [unique regular temperature](../lean/math/ConicalTemperature.lean) and integrate $(dM-V\,dQ)/T$, with zero entropy at zero scale. |
| 6. Compare further quantities | [Differentiate the limiting count](../lean/math/ConicalPrediction.lean) with respect to mass and charge. | Check the thermal period and voltage directly against the cone and electric potential. |

### The formulas behind the comparison

Put $C=L^2/4$. In the ingoing polar chart the chosen interval is
$ds^2=r(-f\,dv^2+2\,dv\,dr+C\,d\Omega^2)$, with scalar $\Phi=r>0$,
radial electric field and magnetic component $P\sin\theta$.
The equations in the code include the Levi-Civita connection, Ricci
tensor, gauge currents and scalar equation. Within these assumptions
they force

$$
f(r)=r^2/L^2-m+e^2/r^2,\qquad F_{vr}=-2e/r^3,\qquad P^2=3C.
$$

The calculation uses local potentials in a polar chart. The energy
uses the Brown–York surface expression with $m=e=0$ as subtraction
background. The energy and charge are $M=Cm/(4G_4)$ and $Q=Ce/(2G_4)$.
The vacuum for the match has $m=-1,e=0$, selected by its lifted time
and circle quadratic form. Matching the vacuum energy fixes
$G_4=6LC/n$ before computing entropy. Matching the two charges then
fixes $m=24(E+F)/n$ and $e=12L(E-F)/n$.

Write $p$ for the outer root and $q$ for the signed inner parameter.
They satisfy $p^2+q^2=L^2m$ and $pq=Le$. At $E,F>0$ one has $p>|q|$.
The [escape criterion](../lean/math/ConicalEscape.lean) says that a
future causal signal can reach unbounded radius at finite advanced
time exactly from $r>p$, including the possibility of angular motion.
The radius measured by the area of the sphere is $\sqrt{Cp}$.

$$
A=4\pi Cp,\qquad T=\frac{p^2-q^2}{2\pi L^2 p},\qquad
V=\frac{q}{Lp},\qquad \frac{dM-V\,dQ}{T}=\frac{\pi C}{G_4}\,dp.
$$

Integrating from zero along a family with $p,q$ scaled together gives
$A/(4G_4)$. The differential identity holds along general differentiable
nonextremal variations. Temperature here means the value selected by
regularity of the Euclidean cone. Establishing an actual thermal quantum
state of a field in this spacetime is a further question.

### An example with numbers

Take $n=48,L=16$ and the [occupied states](../lean/math/ConicalExactExample.lean)
with energies $4s^2,s^2$ for positive integers $s$. Swapping two copies
gives different states with identical fields. Let $D_s$ count the
entire set with these fields. At $s=1$ the [gravity readings](../lean/math/ConicalOrbit.lean)
are

| $G_4$ | $M$ | $Q$ | $p$ | $q$ | $A$ | $S$ | $T$ | $V$ |
|---|---|---|---|---|---|---|---|---|
| $128$ | $5/16$ | $3$ | $24$ | $8$ | $6144\pi$ | $12\pi$ | $1/(24\pi)$ | $1/48$ |

At general $s$, $A_s=6144\pi s$. The [exact-count theorem](../lean/math/ConicalExactExample.lean)
gives $\log D_s/s\to12\pi$ and $\log D_s/(A_s/128)\to1/4$.
It makes no claim that $\log D_1=12\pi$. The statistical derivatives
are taken **after** the high-energy limit. At the displayed mass and
charge they give $\partial_M S=24\pi$ and
$-\partial_Q S/\partial_M S=1/48$.
See [the field and gravity checks](../lean/checks/CheckConical.lean)
and [the exact count and derivative checks](../lean/checks/CheckExactEntropy.lean).

## Can three probabilities replace the fields?

[Three quantum clocks](ClockEntropy.md) at known radii determine the
horizon area and predict the return probability of a fourth clock.
They lose the sign of the electric charge. The compatible state count
doubles when the charge is nonzero, adding exactly $\log 2$ to its
logarithm. The leading $1/4$ survives.

## How much geometry comes from the quantum dynamics?

In the [circle calculation](ThermalCircle.md) the two travelling
stresses drive two frame equations. For a stationary active mode pair,
add a round sphere and allow a velocity $\omega$ around the internal
circle. The [quadratic reading](../lean/math/ConicalQuantum.lean)
separates as $ds^2/r+r^2(\omega+A_v\,dv)^2$. Reversing the internal
velocity detects the sign of the potential. Minimizing over it and
multiplying by the measured circle factor gives the four-dimensional
interval. These readings [determine a unique solution](../lean/math/ConicalEmergence.lean)
within the ansatz and the chosen magnetic sign.

The stress coupling, frame rule, extra sphere, circle reduction,
charge identifications and gravity equations are physical model
choices. The calculation proves consequences of those choices. It
leaves open how to obtain them from a full microscopic theory, whether
the two systems agree on other observables, and whether they model
our universe. See [U23](U23Roadmap.md).

## Ordinary Schwarzschild and units

For positive $G,\hbar,c,k_B,M$ the [ingoing chart](../lean/math/SphericalEscape.lean)
has an escape threshold $2GM/c^2$. A regular Euclidean circle and
the specified relation between temperature and period give
$T=\hbar c^3/(8\pi GM k_B)$. Integrating $d(Mc^2)/T$ with $S(0)=0$
yields

$$
S=\frac{4\pi k_B GM^2}{\hbar c}
 =\frac{k_B A}{4(G\hbar/c^3)} .
$$

In [natural units](../lean/math/SphericalUnits.lean) the mass $12$
example has radius $24$, area $2304\pi$ and entropy $576\pi$.
[Changing units](../lean/checks/CheckSpherical.lean) preserves the
escape decision and $S/k_B$. This is algebra on positive scale factors.
Identifying a measured object with the mathematical model requires
physical evidence.

The Lean checks allow only `propext`, `Classical.choice` and
`Quot.sound`. The mathematical inputs above enter as definitions,
parameters or hypotheses, separate from those foundational axioms.
