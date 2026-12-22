# Recovering a matrix oscillator from a scalar field

Two ways to describe a quantum oscillator give the same answer to a
family of experiments. In one, a state is a function of a matrix. In
the other, particles occupy levels and determine a scalar field above a
plane. Measure the field at increasing heights, with both the initial
and final particle states specified. The readings recover which matrix
operations are possible, what they do to each state, and how the system
responds to smooth pulses applied to the bounded probes below.

The [closed proposition](../lean/math/FiniteHolographyStatement.lean) quantifies
over every integer rank \(N\ge2\). The [proof](../lean/math/FiniteHolography.lean)
is `Theory.FiniteHolography.finite_holography`. It uses the
[comparison predicate from U23](../lean/math/UnsolvedTargets.lean)
with concrete oscillator inputs. The Hilbert spaces are infinite
dimensional even at fixed rank.

## What is measured

Start with the [two oscillator spaces](OscillatorDictionary.md).
On the matrix side the fields multiply by the centered traces of
degrees \(2,\ldots,N\), or act by their lowering partners. On the
particle side the data consist of *all complex transition matrix
elements* of the [occupation field](QuantumDroplet.md) and its
horizontal derivatives at positive height. A vacuum density alone
would give much less information.

The [derivative prescription](BulkMultipoles.md) at height \(y>0\)
defines a bounded operator \(A_k(y)\) by

\[
 \langle u,A_k(y)v\rangle=\frac1\pi\int_{\mathbb C}
 z^k\left(\frac{y^2}{|z|^2+y^2}\right)^{k+2} f_{u,v}(z)\,d^2z .
\]

Here \(f_{u,v}\) is the particle transition density in oscillator
units. The integral is a proved formula. The [definition of the
readings](../lean/math/DropletExperiment.lean) uses the scalar at positive
height alone. It fixes the operators uniquely, with a conventional
zero extension for \(y\le0\).

## What is recovered

* Exactly one unitary \(U\) matches the two vacua, free evolutions,
  Hamiltonian graphs and the following observations. On polynomials
  it restricts the matrix to the diagonal and multiplies by the
  normalized Vandermonde determinant.
* Write \(A(y)\) for the measured operator or its adjoint, and \(T\)
  for its matrix partner. The [full domain statement](../lean/math/TraceFromInterior.lean)
  is
  \[
    x\in\mathrm{Dom}(T),\quad Tx=z
     \quad\Longleftrightarrow\quad
    \exists\,u_y\to Ux,\quad A(y)u_y\to Uz
      \quad(y\to\infty).
  \]
  Both limits are in norm. The inputs may vary with height.
* A graph is the subspace of all input-output pairs. The orthogonal
  projection onto that subspace has four bounded operator blocks.
  All four blocks of the measured projections converge on every
  vector. A [smooth complex current](../lean/math/CompactDrive.lean) of compact
  time support can drive each block independently. For **every** such
  current, every initial vector and every finite time interval, the
  [driven vectors](../lean/math/DropletDyson.lean) converge to their matrix
  partners under \(U\). The vacuum responses agree in the limit
  and equal one at zero current. A separate [quadratic pulse
  theorem](../lean/math/TraceScattering.lean) treats direct coupling to the
  unbounded quadratic fields.

## Why the limits work

On polynomial states the errors for both orientations are
[bounded by a state-dependent constant times \(y^{-2}\)](../lean/math/DropletStrong.lean).
The field norms need not remain bounded. To control the domains, solve
the [normal equation](../lean/math/TraceNormalEquation.lean) on finite degree
spaces. This proves that polynomial graph vectors together with their
[normals span a dense subspace](../lean/math/TraceFullPair.lean). The
[graph projections](../lean/math/TraceGraphRecovery.lean) are contractions,
so convergence extends to all pairs. [Graph membership](../lean/math/GraphRecovery.lean)
then gives the two directions above. The same contraction bound supplies
a summable majorant for the [time-ordered series](../lean/math/StrongDysonLimit.lean).

## An observable check

Take the height limit after each insertion of the quadratic creation or
lowering field. With two creations followed by two lowerings,
the [connected four-point value](../lean/math/InteriorCorrelations.lean) is
\(16(N^2-1)\). It is 48 at rank two and 128 at rank three and distinguishes
every pair of ranks in this normalization. This uses iterated limits.
It makes no claim about exchanging limits of unbounded products.

The [independent checks](../lean/checks/CheckFiniteHolography.lean) instantiate the
construction, test the two numbers, rule out identically zero data and
print the dependencies. After building the imports, run
`lake env lean -DautoImplicit=false -DwarningAsError=true checks/CheckFiniteHolography.lean`
from the Lean project. The axiom list is `propext`, `Classical.choice`, `Quot.sound`.

## Interpretation

The [matrix oscillator](https://arxiv.org/abs/hep-th/0403110),
[traceless half-BPS calculations](https://arxiv.org/abs/hep-th/0703202)
and [droplet geometry](https://arxiv.org/abs/hep-th/0409174) motivate
this model. The theorem concerns a linear scalar constructed from
particles. The bulk has no independent interacting gravitational action
in this theorem. The currents couple to graph projections on the time
axis. Identifying physical sources, deriving bulk interactions and
constructing both full theories in [U23](../todo.txt#L197) remain open.
An experimental test would also require a physical realization and a
measurement protocol independent of the proof.
