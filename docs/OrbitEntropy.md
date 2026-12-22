# What black hole transitions can tell us about entropy

[Research roadmap](RelationalRoadmap.md) · [Area from clocks](TwoClockArea.md) · [Count check](../lean/checks/CheckOrbitEntropy.lean) · [Finite steps](../lean/checks/CheckEntropySpectrum.lean)

**The leading coefficient is ¼ under a comparison between two signals.**
One signal comes from a finite quantum system. The other comes from a
Schwarzschild wave calculation. Orbiting quantum clocks supply the mass
and area used in that comparison. It works for a neutral, nonrotating
model in three space dimensions with $c=\hbar=k_B=1$.

The main open problem is to construct the actual black hole states and
their interaction with radiation. The proof specifies a condition those
states could satisfy. Several different microscopic models satisfy it.
Even the first correction to the entropy can differ between them.

## A measurement that counts relative to a reference

Consider a pair of masses $M_-<M_+$ and a quantum of energy
$\omega=M_+-M_-$. At the same total energy allow exactly two sectors.

| Preparation | Number of orthogonal states | Probability of switching sectors |
|---|---:|---|
| Lighter hole and one incident quantum in a specified mode | $d_-$ | $P_a$ for absorption |
| Heavier hole with the mode empty | $d_+$ | $P_e$ for emission |

Prepare each sector uniformly and evolve by any unitary on their direct sum.
Every row and column of the matrix of squared magnitudes sums to one.
Sum over the lighter sector first by rows, then by columns. The part
that stays in the sector is the same in both sums. Subtracting it gives
the [balance identity](../lean/math/EventExchangeCount.lean)

$$
d_-P_a=d_+P_e,\qquad
\log(P_a/P_e)=\log d_+-\log d_-\quad(P_e>0).
$$

This uses no equality between individual forward and reverse transitions.
Extra channels, degeneracies of the incident mode or nonuniform preparations
need their own analysis.

For example, $P_a=1$ and $P_e=1/2$ mean the upper sector has twice as many
states. Repeating the comparison across ten steps gives a factor 1,024.
Multiplying all counts by a common positive integer leaves the ratios
unchanged. [Explicit unitaries](../lean/math/EventEntropySwap.lean)
realize that ambiguity.

## The independent wave calculation and the extra assumption

At each level supply [two calibrated circular clock tables](../lean/math/EventEntropyClocks.lean).
Each table has 42 probabilities. Require different slopes and equal area
estimates in the [restricted spherical exterior](TwoClockArea.md) with
reciprocal radial and temporal coefficients and dominant energy.
This fixes the Schwarzschild exterior, including $A=16\pi G^2 M^2$.
The coupling $G>0$ fixes the mass convention. The clock tables alone
do not count states.

At the upper mass, the [wave calculation](../lean/math/HawkingFlux.lean)
gives the creation strength

$$
t=\frac{1}{e^z-1},\qquad z=8\pi G M_+\omega.
$$

For [an admissible scalar channel](../lean/math/EventEntropyFlux.lean)
with positive transmission fraction, this is also the late-time occupation
divided by that fraction. The channel and regularity assumptions matter.
This is a mean occupation, which can exceed one.

Take any positive increasing sequence of masses tending to infinity with
$\omega/M_+\to0$. Write $n$ for the lower level. The central **physical
hypothesis** is that the following comparison of signals tends to one.

$$
\left(\frac{P_{a,n}-P_{e,n}}{P_{e,n}}\right)t_n\longrightarrow1.
$$

The wave calculation alone supplies no such identification with a finite
unitary. The percentage difference from one can go to zero arbitrarily
slowly. Neither a level spacing in area nor a formula for entropy occurs
in this hypothesis.

## Why a quarter appears

Put $U=A/G$. The [local logarithm estimate](../lean/math/EventExchangeLog.lean)
turns the comparison into $\Delta\log d/z\to1$, even if $z$ tends to
zero or becomes large. The [geometric identity](../lean/math/EventExchangeArea.lean)
gives $\Delta U/z=4-2\omega/M_+\to4$. Summing the increments gives
[two limits](../lean/math/EventEntropyObservable.lean)

$$
\frac{\log d_n}{A_n/G}\longrightarrow\frac14,\qquad
\frac{\sum_{j=0}^{n-1}\log(P_{a,j}/P_{e,j})}{A_n/G}
\longrightarrow\frac14.
$$

The second expression uses just the orbit and exchange data, given $G$.
The unknown reference entropy drops out. This limit is compatible with
different corrections at finite area. [A rounding construction](../lean/math/EventEntropyRound.lean)
realizes the comparison with positive integer counts for, among other
examples, every spacing $M_n^2=\mu(n+1)$ with $\mu>0$. This is an
existence check. It uses the desired signal in the construction.

## A finite test with three masses

Ratios for consecutive jumps multiply. For two emitted energies $x,y>0$
and starting mass $M>x+y$, using $8\pi GM\omega$ as the log ratio for
**every** jump produces a mismatch of $8\pi Gxy$ between the direct and
two-step logs. The [cycle test](../lean/math/EventEntropyCycle.lean)
rules it out exactly. Evaluating at the midpoint $M-\omega/2$ removes
that mismatch.

There is a stronger uniqueness result. Suppose $Q(x,y)$ is a positive
ratio for positive real masses, $Q(x,y)Q(y,z)=Q(x,z)$, and at each $x>0$

$$
\frac{Q(x+h,x)-1}{\exp(8\pi Gxh)-1}\longrightarrow1
\quad\text{as }h\to0\text{ from both sides}.
$$

Differentiating the path relation and integrating
[fixes all the jumps](../lean/math/EventEntropySoft.lean)

$$
Q(x,y)=\exp(4\pi G(x^2-y^2)).
$$

For $x>y$ this is the ratio of absorption to emission. A continuous law
of this form [cannot be an exact ratio of positive integer counts](../lean/math/EventEntropyRealOdds.lean)
at every real mass. Fixing one endpoint would require an integer strictly
between two consecutive integers for a sufficiently short positive jump.
A discrete set of masses avoids the obstruction.

## The same memory gives two different predictions

Use all strings of length $n$ with $b\ge2$ possible letters. There are
$b^n$ states by direct counting. The [unitary gate](../lean/math/EventEntropyRegister.lean)
exchanges each lower state with a distinct upper one and leaves the unused
upper states fixed. For one step it gives $P_a=1$, $P_e=1/b$. Write
$k=\log b$ and $S_n=nk$. Fix the gate before choosing any masses.

| Additional physical rule | Area prediction | Entropy correction |
|---|---|---|
| Exact comparison at the upper mass for adjacent jumps only | $8\pi G M_{n+1}(M_{n+1}-M_n)=k$. Every step has $\Delta U<4k$. | $S_n=U_n/4+(k/4)\log U_n-C+\epsilon_n$ |
| Exact continuous ratio restricted to all pairs of levels | Every step has $\Delta U=4k$. | $S_n=U_n/4-U_0/4$ exactly |

In the first case, [each next mass is forced](../lean/math/EventEntropySpacing.lean)
given any positive initial mass. The [remainder bound](../lean/math/EventEntropyTail.lean)
is $0\le\epsilon_n\le k^2/U_n$ for one constant $C$ and every level.
For a binary memory the logarithmic coefficient is $\log(2)/4$.
It depends on the model. There is no claim that real black holes have
this correction.

In the second case the [gate between levels](../lean/math/EventEntropyJumps.lean)
$n$ and $m\ge n$ gives $P_e=b^{-(m-n)}$. Using the upper temperature
for the adjacent comparison now gives a product strictly below one at
every finite level, tending to one. Both models admit [actual clock
tables](../lean/math/EventEntropySpectrum.lean) with the same leading
quarter coefficient and strictly separated area steps. The comparison
assumes that neighboring levels can be identified.

## Relation to previous physics

The detailed balance route to counting has a precedent in
[’t Hooft, section 2](https://www.staff.science.uu.nl/~hooft101/gthpub/Black_Hole_Q_Structure_1985.pdf#page=5).
The equally spaced spectrum with integer multiplicity is familiar from
[Bekenstein and Mukhanov](https://arxiv.org/pdf/gr-qc/9505012#page=2).
The midpoint exponent also appears, with the emission sign, in
[Parikh and Wilczek, equation 10](https://arxiv.org/pdf/hep-th/9907001#page=5).
The arguments here check implications between specified mathematical
models. They do not establish priority for the physics, a microscopic
theory of Schwarzschild gravity or agreement with observations.

The separate [U23 program](U23Roadmap.md) studies holographic dictionaries.
This calculation uses no boundary dual.
