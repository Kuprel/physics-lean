# The traceless constraint on spherical brane waves

There are two distinct subspaces of the [symmetric brane Hilbert
space](SymmetricGiants.md) with the right energy multiplicities.
Deleting every charge-one brane works for a comparison of spectra.
The determinant dictionary gives a different answer. **Every
nonempty individual diagram fails the traceless constraint**, even
a single brane of charge two. The [checks](../lean/checks/CheckBraneFields.lean)
exhibit the distinction at every \(N\ge2\).

This construction uses the finite-fermion coordinates of
[Dhar, Mandal and Suryanarayana](https://arxiv.org/abs/hep-th/0509164).
The determinant interpretation is motivated by the Young-diagram
description of [Corley, Jevicki and Ramgoolam](https://arxiv.org/abs/hep-th/0111222)
and the traceless corrections of [de Mello Koch and Gwyn](https://arxiv.org/abs/hep-th/0410236)
and [Brown](https://arxiv.org/abs/hep-th/0703202).

## The rule in the brane space

Start with the integrated product norm on positive-charge waves.
For brane counts \(p_1,\ldots,p_N\), use the [increasing levels](../lean/math/D3Gaps.lean)

\[
 s_i=i+\sum_{j=0}^i p_{N-j},\qquad 0\le i<N.
\]

The gaps recover all counts. Total charge is \(\sum_i(s_i-i)\).
Use the orthogonal, generally unnormalized basis \(b_s\) obtained
by multiplying the normalized symmetric wave by
\(\sqrt{\prod_i s_i!/i!}\). The [norm check](../lean/math/D3Weights.lean)
uses the Fock norms of determinants independently.

The [signed moves](../lean/math/D3Hops.lean) \(R_k,D_k\) act on these basis
vectors. Sum over the choice of one level \(s_i\).

* For \(R_k\) raise it by \(k\). For \(D_k\) lower it by \(k\)
  with coefficient \(s_i!/(s_i-k)!\), zero below the floor.
* Discard a collision. Otherwise [sort](../lean/math/D3Diagram.lean) the
  result and use the sign of the sorting permutation.

The two rules are [adjoints](../lean/math/D3Adjoint.lean) on finite sums.
Take the [closure of the finite kernel](../lean/math/D3Constraint.lean)
of \(D_1\). Each nonempty diagram has a [permitted downward step](../lean/math/D3Corners.lean).
Distinct such moves from the same input are orthogonal. Recovering
the center constraint therefore requires cancellations between
different inputs. The [continuous tests](../lean/math/D3ClosedTest.lean)
show this obstruction survives completion.

## Exact projection and matrix interpretation

The [commutator](../lean/math/D3Commutator.lean) is
\([D_1,R_1]=N\). Given a finite superposition \(v\), take any
\(m\) with \(D_1^{m+1}v=0\). Such an \(m\) always exists. Its
[orthogonal projection](../lean/math/D3Projector.lean) is

\[
  P v=\sum_{r=0}^m\frac{(-1)^r}{r!\,N^r} R_1^r D_1^r v .
\]

Expand \(b_s\) as \(\det(x_i^{s_j})\), with norm relative to the
filled sea. The signed moves become multiplication by power sums
and their differential adjoints. Every alternating polynomial is
obtained exactly once as a finite table. The equation \(D_1 v=0\)
is precisely invariance under simultaneous translations of the \(x_i\).
For an invariant matrix polynomial \(f\), the table associated to
\(f(\mathrm{diag}\,x)\prod_{i<j}(x_j-x_i)\) projects to
[the matrix polynomial](../lean/math/D3Subtraction.lean)
\(f(Z-\mathrm{tr}(Z)I/N)\).

## What matches

For each \(k=2,\ldots,N\) take the [centered jump](../lean/math/D3TraceMoves.lean)

\[
 C_k=\sum_{j=0}^k \binom{k}{j}(-1/N)^{k-j} R_1^{k-j}R_j
\]

and its reverse. Both [preserve the constraint](../lean/math/D3TraceAction.lean).
One unitary matches the original zero-brane vacuum,
[geometric time](../lean/math/D3Time.lean), all ordered words, and the
[closed fields and Hamiltonian](../lean/math/D3Fields.lean), including
their domains. The fields are cyclic, so the implementing unitary
is unique. All smooth compact complex time currents driving the
four bounded blocks of each graph projection give equal normalized
Dyson amplitudes on the two sides.

The signed moves and the constraint are inputs to this reduced
quantization. Their agreement with matrix operators is proved.
Their derivation as observables and constraints of interacting
type IIB theory remains open. The construction omits generic
worldvolume modes, backreaction, and the other sectors of the
boundary gauge theory. [U23](../todo.txt) requires the full
independently constructed physical theories at matched couplings.
