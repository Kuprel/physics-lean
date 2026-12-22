# A finite-rank oscillator dictionary for U23

**U23 is open.** Two independently defined oscillator models satisfy the
[comparison predicate](../lean/math/UnsolvedTargets.lean) for every integer
\(N\ge2\). The [regression check](../lean/checks/CheckOscillatorDuality.lean)
instantiates the predicate with the actual Hilbert spaces, dynamics,
observables and sources. No equivalence or equality of correlation
functions is assumed.

The choice of models is motivated by the one-matrix half-BPS calculations
of [Corley, Jevicki and Ramgoolam](https://arxiv.org/abs/hep-th/0111222),
the [traceless case studied by Brown](https://arxiv.org/abs/hep-th/0703202)
and the [fermion description of Lin, Lunin and Maldacena](https://arxiv.org/abs/hep-th/0409174).
Those physical identifications are outside the oscillator theorem.
In particular the two models have no Yang–Mills or string coupling.

## Two Hilbert spaces

Use the [factorial Fock inner product](../lean/math/CompletedFock.lean) on
polynomials in a finite set of complex variables. Distinct monomials
are orthogonal and \(\|X^m\|^2=\prod_i m_i!\). Complete each of the
following polynomial spaces inside its own occupation-number Hilbert
space.

| | Matrix oscillator | Fermion oscillator |
|---|---|---|
| Variables | Entries of a complex \(N\times N\) matrix \(Z\) | \(N\) coordinates \(x_i\) |
| Symmetry | Invariant under every complex change of basis | Alternating under permutations |
| Constraint | Unchanged by \(Z\mapsto Z+cI\) | Unchanged by \(x_i\mapsto x_i+c\) |
| Vacuum | The constant \(1\) | The normalized Slater determinant of levels \(0,\ldots,N-1\) |
| Energy | Total degree | Total degree minus \(N(N-1)/2\) |
| Creation field, \(2\le k\le N\) | \(\mathrm{tr}[(Z-\mathrm{tr}(Z)I/N)^k]\) acting by multiplication | \(\sum_i(x_i-\sum_jx_j/N)^k\) acting by multiplication |

Here the matrix power is taken **inside** the trace. Removing the
scalar direction is essential for the traceless model. Each side has
a lowering field adjoint to multiplication on the polynomial domain.

## How the unitary is obtained

Write \(D(x)=\prod_{i<j}(x_j-x_i)\). The map on polynomial states is

\[
   (Uf)(x)=\frac{D(x)}{\|D\|}\, f(\mathrm{diag}(x)).
\]

1. [Differentiating conjugation invariance](../lean/math/MatrixConjugation.lean)
   gives a [polynomial divided-difference identity](../lean/math/MatrixOscillator.lean).
   The [radial Laplacian formula](../lean/math/OscillatorRadial.lean) intertwines
   \(\sum_{ij}\partial_{ij}\partial_{ji}\) and \(\sum_i\partial_i^2\)
   after multiplication by \(D\). It remains valid at coincident coordinates.
2. For degree \(k\), the [iterated commutator](../lean/math/FockCommutator.lean)
   of the Laplacian with a suitable conjugated multiplier yields its
   lowering operator with factor \(2^k k!\).
   This gives the [inner-product identity](../lean/math/RadialIsometry.lean)
   before completion, including the normalization \(\|D\|^2\).
3. [Alternating factorization](../lean/math/FermionFactor.lean), [symmetric lifting](../lean/math/TraceLifting.lean)
   and [removal of the scalar coordinate](../lean/math/TracelessSector.lean)
   prove surjectivity. The [unitary on the completions](../lean/math/OscillatorUnitary.lean)
   sends the vacuum to the normalized filled state.
4. [Degree rotations](../lean/math/SingletRotation.lean) give equality of
   [time evolution and generator graphs](../lean/math/SingletDynamics.lean).
   The [centered traces](../lean/math/TracelessPowers.lean) generate the singlet
   algebra. The [two word actions](../lean/math/TraceWords.lean) agree through
   \(U\), including every ordered string of creation and lowering fields.
   Their [closed graphs and domains](../lean/math/TraceDomains.lean) correspond.
   The vacuum and these fields determine the implementing unitary uniquely.

## Two source prescriptions

* [`oscillator_duality`](../lean/math/TraceDuality.lean) uses all four bounded
  blocks of the orthogonal projection onto each field graph. Together
  they determine the entire closed graph. Each block has an independent
  smooth compactly supported complex time source. The [vector Dyson
  series](../lean/math/CompactDrive.lean) converges at all strengths and its
  vacuum amplitude stabilizes beyond the source support.
* [`pulse_duality`](../lean/math/TraceScattering.lean) uses the same observable
  dictionary and drives the **unbounded quadratic pair** directly.
  For a smooth compactly supported complex \(J(t)\) the Hamiltonian is
  \(H_0+J(t)A+\overline{J(t)}B\), where \(A\) creates the quadratic
  trace and \(B\) lowers it. The [strong equation](../lean/math/SqueezeHamiltonian.lean)
  requires membership in all three domains at every time. The
  [incoming vacuum condition](../lean/math/SqueezeScattering.lean) fixes the
  solution uniquely. Its vacuum amplitude is constant after the pulse.
  The unitary identifies the entire driven paths.

Both amplitudes equal one at zero source. The second result gives
vacuum evolution for this source family. It makes no claim about
self-adjointness of arbitrary sums of unbounded operators or evolution
from arbitrary initial states.

## Exact checks

Put \(d=N^2-1\), \(Q=\mathrm{tr}[(Z-\mathrm{tr}(Z)I/N)^2]\).
The [trace constraint](../lean/math/TraceQuadratic.lean) kills the derivative
in the scalar direction. The [ladder recurrence](../lean/math/TraceLadder.lean)
then gives

\[
   B Q^{k+1}=2(k+1)(d+2k)Q^k,\qquad
   \|Q^m\|^2=\prod_{k=0}^{m-1}2(k+1)(d+2k).
\]

For the ordered word \(BBAA\) the fourth moment is \(8d(d+2)\).
Subtracting the three pairings leaves [\(16d\)](../lean/math/TraceMoments.lean),
which equals 48 at rank two. This is non-Gaussianity of a composite
observable of the free oscillators.

The direct pulse calculation uses the [power series](../lean/math/DiskVectors.lean)
with coefficients \(Q^k/(2^k k!)\). Its argument stays inside the open
unit disk by the [conserved identity](../lean/math/DiskEvolution.lean)
\(|v|^2-|u|^2=1\). The series lies in the [two field domains](../lean/math/SqueezeLadder.lean)
and the [Hamiltonian domain](../lean/math/SqueezeRotation.lean).
For a smooth step \(s\) from zero to one, the [resonant pulse](../lean/math/SqueezePulse.lean)
\(J(t)=i e^{-2it}r s'(t)/2\) has survival probability

\[
   |Z[J]|^2=\cosh(r)^{-d}.
\]

At fixed \(r\ne0\) it decreases strictly with \(N\).
[One such reading](../lean/math/TraceSurvival.lean) determines the rank among
these models. At every fixed nonzero strength the probability tends to
zero as \(N\) tends to infinity.

The [droplet calculation](DropletDictionary.md) derives the rescaled
vacuum density, its integrated edge error and the classical metric limit
from the same filled determinant.

## What a proof of U23 still needs

The [physical problem](../todo.txt#L197) requires independently
constructed type IIB theory on \(\mathrm{AdS}_5\times S^5\) with
quantized flux and four-dimensional \(\mathcal N=4\) super Yang–Mills
at matched couplings. Even an embedding of these oscillators as
protected subsectors would leave the other states and observables to
compare. Cyclicity proved inside a sector gives no density statement
in the full physical Hilbert space. The time sources used here cover
the specified oscillator observables. The physical spacetime source
class and the associated generating functionals still have to be built.
