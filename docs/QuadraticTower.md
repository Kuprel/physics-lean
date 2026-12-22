# The quadratic trace at finite rank

At rank \(N\ge2\), let \(D=N^2-1\). On the [tower](TraceSpectrum.md)
with modes \(2,\ldots,N\), label a number state by its occupation list
\(a\), total charge \(p=\sum_j j a_j\), and pair count \(k=a_2\).
Multiplication by the centered quadratic trace acts as

\[
 Q|a\rangle = r(a)|a+e_2\rangle,\qquad
 r(a)=\sqrt{2(k+1)(D+2p-2k)} .
\]

The adjoint steps backwards at the predecessor's rate and kills states
with no pairs. The charge carried by other modes matters. At rank three
a single mode of charge three changes the squared amplitude for creating
the first pair from 16 to 28. At rank two the second step from the
vacuum has squared amplitude 20. See the [checks](../lean/checks/CheckQuadraticTower.lean).

## Why this basis exists

The polynomial [commutator](../lean/math/TracePairMaps.lean) acts on charge
\(p\) by \(2D+4p\). Starting at charges zero and one, take an orthonormal
basis at charge \(p\), multiply by the quadratic trace and normalize.
The [raised vectors](../lean/math/QuadraticBlock.lean) are orthonormal. At charge
\(p+2>2\), a [single particle](SingleTrace.md) is [orthogonal](../lean/math/PairPrimaries.lean) to these
products. The [extension](../lean/math/QuadraticExtension.lean) keeps the
prescribed vectors and fills the remaining labels with vectors killed
by lowering. The commutator then gives the next squared rates. This
leaves freedom in degenerate subspaces.

The [resulting unitary](../lean/math/TruncatedTower.lean) fixes the vacuum and
all normalized single-particle states. It matches the Hamiltonians and
[both closed field graphs](../lean/math/TraceShiftGraph.lean). In particular
the domains on a vector with coefficients \(x_a\) are given by

\[
 \sum_a r(a)^2|x_a|^2<\infty \quad\text{for raising},\qquad
 \sum_a r(a)^2|x_{a+e_2}|^2<\infty \quad\text{for lowering}.
\]

The two directions use [joint approximation of input and output](../lean/math/ShiftGraph.lean)
and testing against polynomial representatives. The [sequence-space proof](../lean/math/ShiftOperators.lean)
also establishes the adjoint pairing directly.

## Sources and the cost of a linear approximation

[Compact complex currents](../lean/math/PairDictionary.lean) can mix the
bounded graph projection blocks with all transitions among the vacuum
and the single-particle states. Separately, [direct driving](../lean/math/PairScattering.lean)
by \(J(t) Q+\overline{J(t)}Q^\dagger\) matches the strong vacuum
solutions for every continuous pulse at every finite time. Both
[occupation](../lean/math/PairLadder.lean) and [matrix](../lean/math/TraceSqueeze.lean)
solutions have independent constructions. For smooth compactly supported
pulses the incoming vacuum amplitudes agree with the alternating
oscillator as well.

For any isometric embedding preserving the vacuum, a constant multiple
of ordinary creation fails by the second step. The matrix field forces

\[
 \|Q^2\Omega\|^2-2\|Q\Omega\|^4=16D ,
\]

while ordinary creation gives zero for every complex normalization.
The [obstruction](../lean/math/LinearPairObstruction.lean) uses only those two
graph values.

Normalize free creation \(L\) to the first step, with rate
\(\sqrt{2D(k+1)}\). The [relative amplitude error](../lean/math/PairRateLimit.lean)
tends to zero along a sequence of number states exactly when \(p/D\)
does. For any superposition supported in charges up to \(P\), both
outputs exist and the [uniform estimate](../lean/math/PairWindow.lean) gives
\(\|QUx-ULx\|\le(P/D)\|Lx\|\) with \(U\) the tower-to-matrix unitary.

These are singlet oscillator results with a chosen finite list of
modes. They leave the bulk derivation of the rate and cutoff, the full
interacting theories, and the spacetime source comparison in
[U23](../todo.txt) open.
