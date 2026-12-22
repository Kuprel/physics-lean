# When vacuum amplitudes determine the dynamics

With bounded positive probes we can now [construct the quantum system](EuclideanWord.md)
from separated imaginary-time amplitudes and prove the required
positive energy, stationarity and cyclicity. The argument below
starts with a system already given.

[positive_source_iff](../lean/math/GeneratorEdge.lean) gives a reduction of the
comparison problem in U23 for **bounded observables**. The inputs to
check in each system separately are

* a strongly continuous unitary time group \(U(t)\) with
  \({\rm Re}\langle Hx,x\rangle\geq 0\) on the strong derivative domain,
  where \(U(t)=e^{-itH}\)
* a fixed vacuum
* a norm-continuous family of bounded operators \(A(x)\) with a common
  labelling of adjoints on the two sides
* a dense span of words in these operators and time translations applied to
  the vacuum.

Space is finite-dimensional and real. Its measure is locally finite and
positive on open sets. The [source functional](../lean/math/SpatialScattering.lean)
is the vacuum amplitude of the convergent interaction-picture Dyson
evolution for \(\int J(t,x) A(x)\,dx\). A unit vacuum gives value one
at zero source.

Fix any nonempty open time interval. For each smooth real test of compact
support in that interval times space, suppose the two amplitudes agree
at real strengths accumulating at zero. The strengths can depend on the
test. Then there is a [unique unitary](../lean/math/SourceDictionary.lean)
matching the vacua, the time groups and the operators. The group
intertwining also [identifies the full generator graphs](../lean/math/HamiltonianDictionary.lean).
Amplitudes agree for every complex compact smooth source, at all times.
The full matching predicate implies the weak comparison immediately.

## Recovering the order

1. A time cut [factors a pair of pulses](../lean/math/OrderedScattering.lean)
   into successive outgoing maps. The proof uses uniqueness on compact
   time intervals, also for strongly continuous interactions.
2. Keep the earlier pulse arbitrary. Vary the amplitude of the later
   pulse. The first coefficient for any incoming vector and final
   continuous linear functional [tests the rotated operator](../lean/math/SourceInsertion.lean)
   \(U(-t)A(x)U(t)\). Since [real compact tests separate continuous functions](../lean/math/TransitionTests.lean),
   we recover the insertion pointwise and can [repeat with the earlier source](../lean/math/OrderedTests.lean).
3. The [induction](../lean/math/SourceWords.lean) allows an arbitrary translation
   before the shorter word. Choose it to be \(-t\). This cancels the
   \(U(t)\) on the right of the insertion, leaving a coefficient of
   \(U(-t)\). An open interval of insertion times suffices to recover
   that coefficient for all real times, including reversed order.
4. For the continuation step, the [Cayley transform](../lean/math/PositiveGenerator.lean)
   turns the energy inequality into positivity of the spectral
   parameter. Apply the [scalar spectral measures](../lean/math/TranslationMeasure.lean)
   and [polarization](../lean/math/TimePolarization.lean). The [primitive](../lean/math/SpectralPrimitive.lean)
   of a positive-frequency coefficient differentiates up to the real edge,
   even without a finite first energy moment. This proves the needed
   [continuation](../lean/math/TimeEdge.lean) for the difference of two coefficients.
5. The [Gram matrices](../lean/math/CyclicDictionary.lean) of the two total word
   families now agree. Extending their identification yields the unitary.
   The [outgoing maps](../lean/math/SpatialScattering.lean) then agree after transport.

## Any open spacetime patch for the droplet kernel

For positive contractions on the plane smoothed by the droplet kernel,
[local cyclicity](../lean/math/KernelSector.lean) follows from global cyclicity.
Analytic continuation and the boundary limit [recover the original plane
operators](../lean/math/KernelDictionary.lean). Thus tests anywhere in just one
nonempty open spacetime patch suffice in this class.

The [oscillator application](../lean/math/DropletReconstruction.lean) compares the
matrix model to any candidate meeting these conditions. Both original
oscillator systems satisfy them. Each [strong derivative domain](../lean/math/SingletHamiltonian.lean)
is exactly the space of states remaining square summable after weighting
by the corresponding energies. On the fermion side all [coordinates below
the filled sea](../lean/math/SingletPositiveEnergy.lean) vanish, even in the completion.
The energy checks are independent. Cyclicity of the fermion occupation uses
the previously established radial unitary. The
[checks](../lean/checks/CheckSourceDictionary.lean) therefore test the reduction on
a known pair. They do not count as an independent construction of type IIB
string theory or of four-dimensional super Yang–Mills. A direct application
to U23 would also require justifying the chosen physical operator and
source classes and proving the weak comparison.
