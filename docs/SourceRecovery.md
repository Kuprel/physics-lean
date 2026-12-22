# What a local source can identify

The two [quantum droplet models](QuantumDroplet.md) are indexed by a
positive integer. A single complex vacuum amplitude can determine this
integer exactly, even with the source restricted to any prescribed
nonempty open region of time, plane position and log height.

For any \(\epsilon>0\), [identification](../lean/math/DropletIdentification.lean)
gives one real smooth compact source \(J\) supported inside the region,
with \(|J|<\epsilon\) everywhere, such that simultaneously for every
pair of positive ranks
\[
     Z^{\rm matrix}_{n}(J) = Z^{\rm particle}_{m}(J)
         \quad\Longleftrightarrow\quad n=m .
\]
The [specialization to the comparison predicate](../lean/checks/CheckPatch.lean)
uses the independently proved equal-rank unitary and source theorem.

The test is existential. It requires access to an exact complex number.
For every fixed source and every positive measurement tolerance,
[resolution_limit](../lean/math/DropletIdentification.lean) shows that **all**
pairs of sufficiently large ranks have readings within that tolerance.
This follows from their common [classical limit](../lean/math/DropletResponse.lean).
The argument makes no identification claim outside this countable family.

## How the rank enters

1. Along a fixed test the [Dyson expansion](../lean/math/ResponseExpansion.lean)
   has infinite radius of convergence in the complex strength.
   The [linear coefficient](../lean/math/SpatialExpansion.lean) is \(-i\) times
   the test against the stationary expectation. Smooth compact tests in an
   [open region](../lean/math/LocalSourceRecovery.lean) determine this continuous
   expectation there.
2. The [kernel along a complex line](../lean/math/DropletPencil.lean) has an
   integrable majorant near every point of the real segment above the
   plane. [Analyticity along lines](../lean/math/DropletAnalytic.lean) extends
   equality on a patch to the connected upper half-space. The
   [boundary limit](../lean/math/DropletContinuation.lean) then gives the entire
   plane profile. The scaled profiles all have area \(\pi\), but their
   integrated errors from the disk
   \(2\pi e^{-n} n^n/n!\) [strictly decrease](../lean/math/DiskFingerprint.lean).
3. Each [unequal pair](../lean/math/PatchRank.lean) can therefore be separated
   by a real smooth compact test in the region. To choose one test
   for all pairs, enumerate them and scale test \(k\) to bound all
   derivatives through order \(k\) by one. A [smooth mixture](../lean/math/SmoothMixture.lean)
   with coefficients \(s^k/k!\) has a common compact support bound.
   Each pair sees an [entire integral](../lean/math/MixtureIntegral.lean) with a
   nonzero coefficient. A [Baire argument](../lean/math/AnalyticSelection.lean)
   gives a [common real parameter](../lean/math/CommonTest.lean).
   Applied again to the [actual nonlinear responses](../lean/math/CommonSignal.lean),
   it gives a dense set of real strengths for that same test shape.

## Which operators fix the unitary

One can also work with a family of operator readings dense in a single
nonempty spatial patch. Their vacuum words are [total](../lean/math/PatchCyclicity.lean).
Indeed, an off-diagonal matrix element vanishing on those readings vanishes
by continuity and unique continuation on the whole upper half-space.
The plane limit then detects the corresponding occupation matrix element.
On trace word states, polynomially weighted integrals of the occupation
operators [recover both raising and lowering](../lean/math/TraceReconstruction.lean)
in Hilbert norm. This uses [vector integrability](../lean/math/HusimiVectorBound.lean)
and [cyclicity](../lean/math/OccupationCyclicity.lean) of the trace states.

At equal rank the unitary is consequently unique even with only these
patch readings and the vacuum specified. At distinct ranks no such
unitary exists, by [patch_iff](../lean/math/DropletIdentification.lean).
These observables average over the whole plane. Cyclicity here does
not assert relativistic locality. The construction supplies no
identification of the oscillator models with the full theories in U23.
