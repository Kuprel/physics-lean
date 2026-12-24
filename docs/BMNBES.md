# One scattering phase passes two energy tests

A calculation with three local interactions on a ring gives **336**
for the cubic energy coefficient of the four-letter example. A phase
designed to reproduce the string calculation gives **264** when used
unchanged at weak coupling. [No constant multiplier](BMNThree.md)
between 0 and 1 can pass both tests.

Lean now checks a single coupling-dependent scattering rule. The
[Beisert, Eden and Staudacher phase](https://arxiv.org/pdf/hep-th/0610251)
uses the same formula throughout. At weak coupling its first effect
on energy is one order later. In the large-charge limit it supplies
the whole correction required by the string.

| Quantity | Prediction checked in Lean |
|---|---|
| Four-letter example through three loops | $12t-48t^2+336t^3$ above the free energy |
| Four letters, first change due to the phase alone | $-288\zeta(3)t^4+o(t^4)$ |
| Any fixed $J\ge 2n>0$ at weak coupling | Both particle operators agree with the scattering equation through cubic order. The fourth-order change from dressing is strictly negative. |
| Large $J$ at fixed $g>0$ and fixed $n>0$ | $E=2\sqrt{1+gn^2}-2gn^2/J+o(1/J)$, including the independently calculated [string response](BMN.md) |
| $J$ grows and $g$ tends to zero | The leading fraction of the cubic discrepancy removed by dressing increases continuously from 0 to 1 as the microscopic coupling increases. |

The [main theorem](../lean/physics/BMNBESDual.lean) and
[checks](../lean/checks/CheckBMNBES.lean) concern one oppositely moving
pair in a planar model. The asymptotic Bethe equations, their phase,
the particle operators and the reduced string Hamiltonian are inputs.
The proof does not construct either physical theory in [U23](U23Roadmap.md).

## What the three couplings mean

There are $J$ background letters and two excitations. The mode number
$n$ is a positive integer with $2n\le J$. Write

$$
g=\lambda/J^2,\qquad h=\sqrt{\lambda}/(4\pi),\qquad
t=h^2=F_J g,\qquad F_J=J^2/(16\pi^2).
$$

A weak expansion at fixed $J$ takes $h$ to zero. Keeping $g>0$ fixed
as $J$ grows sends $h$ to infinity. Using the large-$h$ formula at
small $h$ caused the earlier conflict.

## Where the phase comes from

The starting point is the double charge expansion in
[Vieira and Volin, equations 4.2 and 4.3](https://arxiv.org/pdf/1012.3992),
which uses the [Dorey, Hofman and Maldacena integral](https://arxiv.org/pdf/hep-th/0703104).
Lean constructs the continuous real function

$$
P(y)=2\gamma y+2\sum_{m=1}^{\infty}
\left(\arctan(y/m)-y/m\right),
$$

where $\gamma$ is Euler's constant. The [Gamma function proof](../lean/math/BMNBESGamma.lean)
gives $P(0)=0$ and
$\exp(-iP(y))=\Gamma(1+iy)/\Gamma(1-iy)$.
Following this continuous branch retains the phase across turns of
the argument. The coefficients $c_{jk}$ are the angular averages of

$$
e^{i(j\alpha+k\beta)}
P\big(2h(\cos\alpha-\cos\beta)\big)
$$

on the square from 0 to $2\pi$. The imaginary part and the terms
with even $j+k$ [vanish](../lean/math/BMNBESFourier.lean), and
$c_{kj}=-c_{jk}$. For $k=j+2l+1$ put $B_{jl}=-c_{jk}$. A
[change of variables on the torus](../lean/math/BMNBESOdd.lean) gives

$$
B_{jl}(h)=\frac1{\pi^2}\int_0^\pi\int_0^\pi
 \sin((j+k)u)\sin((k-j)v)\,P(4h\sin u\sin v)\,du\,dv .
$$

For momentum $2x$, let
$w=\sqrt{1+16h^2\sin^2x}$ and $a=(w-1)/(4h\sin x)$.
The [inverse spectral variables](../lean/math/BMNBESCharges.lean)
are $a e^{\mp ix}$. Both have magnitude below one. The charges are

$$
q_{j+1}(x)=(ae^{-ix})^j-(ae^{ix})^j .
$$

At $-x$ the radius $a$ changes sign as well. Lean proves that the
[full complex sum](../lean/physics/BMNBESDouble.lean)
$\Phi=\sum_{j,k\ge1} c_{jk} q_{j+1}(x)q_{k+1}(-x)$
is real. Exchanging the particles negates it. The
[absolute convergence estimate](../lean/math/BMNBESMajorant.lean)
permits the infinite sum even as the kinematic parameters vary near
any fixed finite positive frequency.

## From phase to energy

On the branch with $0<x<\pi/2$ solve

$$
(J+2)x=n\pi+\arctan(\tan x/w)+\Phi,\qquad E=2w.
$$

At the upper endpoint every pair with an odd index difference
contains one even index, so its sine factor vanishes. The continuous
residual has opposite signs at the two endpoints. This gives a
[solution at every nonnegative coupling](../lean/physics/BMNBESFinite.lean).
For positive coupling the proof checks [both complex equations](../lean/physics/BMNBESSelection.lean),
including the factors $\exp(\pm 2i\Phi)$, and recovers the energy
from the second charge. We select the smallest root for a
single-valued prediction. Global uniqueness remains open here.

Write $E_0$ for the energy from the [rational equation alone](BMNBethe.md),
$\theta=n\pi/(J+1)$, $A=(J/\pi)^2\sin^2\theta$.
At small $h$ the first surviving coefficient satisfies

$$
\left|B_{10}(h)-2\zeta(3)h^3\right|\le
\frac{2048}5\zeta(5)h^5.
$$

The [weak estimate](../lean/physics/BMNBESWeak.lean) identifies the
[zeta constants](../lean/math/BMNBESWeak.lean) with the Riemann zeta function. After summation
only this first pair contributes at leading order. A
[mean value argument](../lean/math/BMNBESSecant.lean) compares
the two roots without dividing by their separation. The
[energy formula](../lean/physics/BMNBESFourth.lean) for every choice
of root at fixed $J$ gives

$$
\lim_{g\downarrow0}\frac{E-E_0}{g^4}
=-4\zeta(3)F_J\frac{A^3\cos^2\theta}{2(J+1)} .
$$

The four-letter number in the table is the phase part of
[BES equation 5.6](https://arxiv.org/pdf/hep-th/0610251).
[Wrapping interactions at length four](https://arxiv.org/pdf/0806.2095)
change the energy at the same order. See the [four-loop particle
test](BMNFour.md) for longer rings and the [virtual-particle
calculation](BMNWrapping.md) for the complete four-letter coefficient.

At large $h$ a [uniform estimate](../lean/math/BMNBESAdjacent.lean)
controls **every** $j\ge1,l\ge0$,

$$
\left|B_{jl}(h)-h\,\frac{\mathbf 1_{l=0}}{j(j+1)}\right|
\le 4\pi .
$$

After dividing by $h$ only adjacent charges remain. These are exactly
the weights in the [Arutyunov, Frolov and Staudacher phase](https://arxiv.org/pdf/hep-th/0406256).
The [summed bound](../lean/physics/BMNBESStringLimit.lean) controls the
error in the normalized series by a finite multiple of $1/h$ for
$|(w-1)/(w+1)|\le b<1$. The [energy limit](../lean/physics/BMNBESRate.lean)
holds for any sequence of solutions with bounded $Jx$.
[The selected roots have this property](../lean/physics/BMNBESLargeRoots.lean).
For [actual levels of the projected string](../lean/physics/BMNBESStringTest.lean)
the agreement through $1/J$ holds exactly when the growing pair
count $L$ satisfies $L^2/J\to0$.

## A prediction between the two limits

Let $g_J>0$ tend to zero in any manner as $J$ grows. Define

$$
D(h)=2B_{10}(h)/h,\qquad
R_J=\frac{2J(E_0-E)}{g_J^3 n^6},\qquad h_J=J\sqrt{g_J}/(4\pi).
$$

The [joint limit](../lean/physics/BMNBESCrossover.lean) gives
$R_J/D(h_J)\to1$. This includes sequences on which $D(h_J)$
itself tends to zero and sequences on which $h_J$ has no limit.
The [weight](../lean/math/BMNBESCurve.lean) has $D(0)=0$ by
continuity, [$D(h)/h^2\to4\zeta(3)$](../lean/physics/BMNBESCurve.lean) at zero and $D(h)\to1$ at infinity.

Why is it [strictly increasing](../lean/physics/BMNBESIncreasing.lean)?
The derivative of the normalized Gamma kernel can be written as
a sum of functions involving $\arctan v-v/(1+v^2)$. A
[telescoping inequality](../lean/math/BMNBESTelescope.lean)
controls the sign of the change of this sum. The angular weight
$\sin(3u)$ itself changes sign. Subtracting a multiple of $\sin u$
inside the integral leaves its value unchanged and makes the
[integrand nonnegative](../lean/physics/BMNBESSign.lean) with strict
positivity on an open set.

Consequently, for each $0<r<1$ there is exactly one $h>0$ such that
$R_J\to r$ precisely when $h_J\to h$. The
[identification theorem](../lean/physics/BMNBESIdentification.lean)
also gives $R_J\to0$ exactly for $h_J\to0$ and $R_J\to1$ exactly
for $h_J\to\infty$. This identifies a parameter from a limiting
energy comparison within the model. It provides no claim of
finite-precision recovery from a single observation.
