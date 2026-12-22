# A spherical giant and a single particle

In the [constrained brane space](BraneFields.md), projecting one
brane of charge \(k\) onto the traceless sector gives a specific
superposition. It has a [direct matrix description](../lean/math/D3Minors.lean).
For \(2\le k\le N\), write \(B_k\) for the sum of the principal
\(k\)-row minors of \(Z-\mathrm{tr}(Z)I/N\). Write \(S_k\) for
the [part of the power sum orthogonal to products of lower traces](SingleTrace.md).
Then

* \(B_k\) and \(S_k\) span the [same line](../lean/math/D3Coincidence.lean)
  exactly for \(k=2,3\).
* At \(N=k=4\), their [squared overlap](../lean/checks/CheckColumn.lean) is
  \(672/697\). For fixed \(k=4\) it tends to \(2/3\).
* For \(k=N\) it tends to one. Thus even the sequence of full
  determinants, which gives distinct lines for every \(N\ge4\),
  approaches perfect alignment.

## Exact finite-rank calculation

In increasing fermion levels, the [column](../lean/math/D3Column.lean)
lifts the last \(k\) levels by one. Lowering one unit can only undo
the first lift. The coefficient is \(N-k+1\). The
[orthogonal projection](../lean/math/D3Projector.lean) therefore retains
the following [fraction of squared norm](../lean/math/D3Survival.lean)

\[
 P_{N,k}=\sum_{r=0}^k(-1)^r \binom{N-k+r}{r}N^{-r}.
\]

The vacuum survives unchanged and charge one disappears.
For \(2\le k\le N\) we have [sharp bounds](../lean/math/D3Retention.lean)
\(1/3<P_{N,k}<1\). The lower endpoint is approached at fixed
charge three and the upper one at maximal charge.

Let \(D_{N,k}=N!/(N-k)!\) and
\(M_{N,k}=\sum_{j=N-k}^{N-1}j!/(j+k)!\). The column is also
the [move](../lean/math/D3Hook.lean) from \(N-k\) to \(N\) with sign
\((-1)^{k-1}\). This isolates one summand in the trace dual.
The [inner products](../lean/math/D3Overlap.lean) in the vacuum normalization are

\[
 \|B_k\|^2=P_{N,k}D_{N,k},\qquad
 \|S_k\|^2=k^2/M_{N,k},\qquad
 \langle B_k,S_k\rangle=(-1)^{k-1}k/M_{N,k}.
\]

Thus the squared overlap of unit vectors is \(A_{N,k}=F_{N,k}/P_{N,k}\)
where \(F_{N,k}=1/(D_{N,k}M_{N,k})\).
[Telescoping](../lean/math/D3TraceShare.lean) bounds \(F_{N,k}\) between
\((k-1)/N\) and \((k-1)/N+1/k\). To show that \(F_{N,k}<P_{N,k}\)
for every \(k\ge4\), [cancel the first two factors](../lean/math/D3TraceGap.lean)
in the endpoint product and compare the rest against the first
three terms of the alternating sum with its next-term error.

## Two scaling regimes

The [projection limit](../lean/math/D3Scaling.lean) and
[overlap limit](../lean/math/D3Alignment.lean) depend on how charge grows.

| Regime | Limit of \(P_{N,k}\) | Limit of \(A_{N,k}\) |
| --- | --- | --- |
| Fixed \(k\ge2\) | \(p_k=\sum_{r=0}^k(-1)^r/r!\) | \(1/(k p_k)\) |
| \(k\to\infty,\ k/N\to a\) | \(e^{a-1}\) | \(a e^{1-a}\) |

The second line includes sequences with \(a=0\) and \(a=1\).
These statements concern a reduced free matrix oscillator and
the signed brane construction. They give no identification of
the full interacting physical Hilbert spaces required by [U23](../todo.txt).
