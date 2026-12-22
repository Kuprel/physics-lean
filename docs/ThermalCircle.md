# From occupied modes to a rotating black hole

Take two lists of occupied frequencies on a circle, one moving each way.
The list determines an energy in each direction. Many lists have the
same two energies. In this model, that is precisely the information
lost when passing from definite occupations to the stationary metric
in a fixed chart. The logarithm of the number of lists measures the loss.

This is a test of a proposed relation between two mathematical systems.
It gives the leading entropy and two thermodynamic derivatives. The
full observable algebras, interactions and quantum gravity dynamics
would require separate arguments. See [the three black hole calculations](BlackHole.md)
and [the scope of U23](U23Roadmap.md).

## What the count says

Fix a positive number $n$ of distinguishable copies. Let $A_s,B_s$ be
natural numbers with $A_s/s^2\to E>0$ and $B_s/s^2\to F>0$. The energy
of the empty state is $-n/48$ in each direction. Write $D_s$ for the
number of states with energies **exactly** $A_s-n/48$ and $B_s-n/48$.

$$
\lim_{s\to\infty}\frac{\log D_s}{s}
=2\pi\left(\sqrt{\frac{nE}{12}}+\sqrt{\frac{nF}{12}}\right).
$$

The sets are finite and eventually nonempty. This is the excitation
lattice above the empty state. Other fractional offsets are outside
the statement. The logarithm is natural, and $n$ stays fixed.
[Exact.high_energy](../lean/math/ThermalExact.lean) proves the limit.
The [regression checks](../lean/checks/CheckExactEntropy.lean) include
the exact-level count and thermodynamic derivatives.

### How the count is obtained

1. [Define the states](../lean/math/ThermalIsing.lean). A copy has two
   finite sets of occupied modes. In one sector the frequencies are
   $i+1/2$ for $i\ge0$, the combined occupation is even and each energy
   has shift $-1/48$. In the other sector the frequencies are $i+1$,
   there is no parity test and the shift is $1/24$. These are the
   diagonal Ising spectrum rules. We use just the spectrum here.
2. [Sum the products](../lean/math/ThermalProducts.lean) and prove
   [thermal exchange](../lean/math/ThermalExchange.lean) using the
   transformation of the Dedekind eta function. The two chiral trace
   identities at any one positive non-self-dual inverse temperature
   [force both shifts](../lean/math/ThermalShift.lean). The sum over
   the two sectors is invariant under simultaneous inversion of the
   two inverse temperatures, $b\mapsto 4\pi^2/b$.
   [Taking copies](../lean/math/ThermalCopies.lean) gives the spectrum
   parameter $n/2$ and a convergent trace.
3. First [count in windows](../lean/math/ThermalCount.lean) with
   vanishing relative spread. This also bounds the exact count above.
   The lower bound needs a construction because a large window can in
   principle miss the desired pair of levels.
4. Take a window at the smaller energies $s^2 c^2 E,s^2 c^2 F$ for fixed
   $0<c<1$. [Pack each copy](../lean/math/ThermalPacking.lean) into the
   half-integer sector. Keep the occupations at indices at least two.
   Record the sector and the four low bits. Adjust the two low modes
   on each side to ensure a nonempty, even set. The integer excitation
   cost on either side is at most the old shifted energy plus three.
5. On each side [raise the highest occupied mode](../lean/math/ThermalRaising.lean)
   of the first copy to spend the remaining budget exactly. The highest
   mode is still identifiable. The two old costs and the saved bits
   [make the map injective](../lean/math/ThermalEmbedding.lean).
   There are at most [32ⁿ (A + 1)(B + 1) records](../lean/math/ThermalLevels.lean).
   Their logarithm divided by $s$ tends to zero. The lower bound holds
   for every $c<1$ arbitrarily close to one, giving the claimed limit.

## What makes the picture dynamical

For the time-dependent calculation a single active copy carries one
half-integer mode on each side, in finite superpositions, with other
copies in definite states. We choose the way the stress couples to two
moving frames. The metric then follows by measuring their motion.

| Step | Mathematical result |
|---|---|
| Evolve the modes | [Unitary phases and the Schrödinger equation](../lean/math/ThermalWaves.lean) with the occupied-state Hamiltonian. |
| Read the waves | A [derivative of a two-point product](../lean/math/ThermalStress.lean) gives two stresses travelling in opposite directions. Their [angular averages](../lean/math/ThermalMean.lean) are the energy expectations. |
| Transport two frames | The stresses enter the upper-right entries of two traceless $2\times2$ generators, with coefficient $4G_3/L$ and lower-left entry one. The [transport equations](../lean/math/ThermalTransport.lean) have global solutions. |
| Measure motion | Independent changes of frame and normalization [fix the quadratic reading](../lean/math/ThermalFrame.lean) to minus the determinant. [Four charge tests](../lean/math/ThermalAlignment.lean) fix the intermediate frame with the specified signs. |
| Read a spacetime | [The resulting interval](../lean/math/ThermalEmergence.lean) solves the vacuum Einstein equations with negative cosmological constant. [Uniqueness](../lean/math/ThermalMetric.lean) is within the specified periodic Bondi coordinate ansatz. |
| Try to falsify the map | For the specified family of packet tests, [compatibility](../lean/math/ThermalEinstein.lean) forces a linear frequency law up to a common offset. A quadratic dispersion fails the test. |

Equal charges need not determine a moving geometry. The two packets
$(3/5,4/5)$ and $(3/5,-4/5)$ have identical mode probabilities and
mean energies. At $x=t=0$ the [difference in the time-time
coefficient](../lean/math/ThermalPhase.lean) is $384LG_3/25$ at every
radial position. At $t=\pi$ the first packet gives the second packet's
initial reading. This coefficient depends on the chart.

For definite states the [stationary metric](../lean/math/ThermalCoarse.lean)
agrees for two inputs exactly when both energies agree. This coarser
map on the entire spectrum and the explicit packet evolution on the
active sector have different domains. They agree on the shared basis
states. See [the geometry checks](../lean/checks/CheckThermalGeometry.lean).

## Comparing with gravity

Choose $M=(E+F)/L$ and $J=E-F$ on a circle of scale $L>0$. Matching
the empty state to the global AdS vacuum [fixes $G_3=3L/n$](../lean/math/ThermalGravity.lean).
No entropy is used to fit this constant. The outside radius $p$ is
the escape threshold of the rotating BTZ spacetime. Integrating heat
with zero entropy at zero scale [gives $2\pi p/(4G_3)$](../lean/math/BTZHeatIntegral.lean).
This equals the logarithmic growth rate above. See
[the comparison theorem](../lean/math/ThermalEntropy.lean) and
[checks](../lean/checks/CheckThermalEntropy.lean).

The spectral and gravitational motivations are described in
[Ginsparg's lectures](https://arxiv.org/abs/hep-th/9108028),
[the BTZ geometry paper](https://arxiv.org/abs/gr-qc/9302012),
[Strominger's counting argument](https://arxiv.org/abs/hep-th/9712251)
and [Bañados on three-dimensional gravity](https://arxiv.org/abs/hep-th/9901148).
The Lean proofs use the stated definitions and mathematical lemmas.
An entropy match alone leaves open whether these quantum states are
states of a quantum gravity theory.
