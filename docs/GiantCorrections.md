# Where the classical giant differs from the matrix

The [vacuum calibration](DropletEdge.md) fixes an absolute prediction
at large rank. To inspect differences at finite rank we now take the
**far-field limit first**. Fix \(q\ge2\), \(k\le N\), and compare
squared magnitudes at exactly the same \(k/N\) on both sides.

* \(M\) is the [normalized matrix three-point coefficient](GiantEmission.md)
  squared in magnitude. The [matrix scan](../lean/math/D3Scan.lean) tends to
  the coefficient as the height goes to infinity at fixed rank.
* \(C\) is the corresponding [classical hole moment](../lean/math/FluxFarField.lean)
  squared in magnitude. The classical scalar reading divided by
  \(\pi\) and by the vacuum standard has this far-field limit in
  squared magnitude. Every admissible orientation gives the same \(C\).

For any sequence with \(k/N\to a\) and \(0<a\le1\),

\[
 \boxed{\lim_{N\to\infty} N(M-C)=\tfrac{q+1}{2}(1-a)^{q-1}.}
\]

For \(a<1\) the matrix amplitude is [eventually strictly larger](../lean/math/FluxDiscrepancy.lean).
At \(a=1/2,\ q=2\), the coefficient is \(3/4\).
These conclusions concern a classical surrogate for a quantum
transition. They do not disprove the physical correspondence.

## Exact separation of factors

Write \(t=1/N,\ z=1-k/N\). The means over the two displaced disks
give a geometric factor and the orbital levels supply a product,

\[
 F=(1+t)^{q/2}\left[1-\left(\frac{t}{1+t}\right)^{q-1}\right],
 \qquad P=\prod_{j=1}^q(z+jt).
\]

The normalized trace weight is \(L=L_{N,q}/N^q\), with \(L_{N,q}\)
the squared norm of the centered trace on the matrix vacuum. Write
\(B_k\) for the [fraction of squared norm](SingleGiant.md) retained
by the projected column. For \(2\le q\le k\le N\) the [exact
factorization](../lean/math/FluxFactorization.lean) gives

\[
 C=\frac{F^2 z^q}{q},\quad
 S=\frac{F^2 P}{q},\quad
 T=\frac{F^2 P}{L},\quad
 M=T\,(1+t)^q\,\frac{B_{k-q}}{B_k}.
\]

The classical formula uses a nested pair of circles. \(S\) and \(T\)
are intermediate expressions. In particular \(T\) uses a matrix
normalization. Agreement with \(T\) alone supplies no independent
gravity derivation of \(L\).

1. [Pascal's identity](../lean/math/D3ProjectionTail.lean) gives
   \(B_k=(1+t)B_{k-1}+(-t)^k\binom{N+1}k\).
   At positive limiting density the [last factor in \(M\)](../lean/math/D3ProjectionRate.lean)
   tends to one faster than every fixed power of \(1/N\).
   Thus \(N^m(M-T)\to0\) for every fixed natural \(m\).
2. The [bare sum](../lean/math/D3BareSeries.lean) and
   [center subtraction](../lean/math/D3LightSeries.lean) give an exact even
   polynomial for \(L\) when \(N\ge q\), with
   \[
     \lim_N N^2(L-q)=c_q=
     q^2(q-1)(q+1)(q-2)/24-q^2(q-1)+2\mathbf1_{q=2}.
   \]
   The last term comes from the residual constant trace.
3. The [step product](../lean/math/D3LadderSeries.lean) accounts for the
   whole first-order difference. Keeping it gives a second comparison
   \[
    \lim_N N^2(M-S)=-\frac{(1-a)^q}{q^2}c_q.
   \]
   At half charge the residual coefficient is \(1/8\) for \(q=2\).
   It changes sign between \(q=5\) and \(q=6\).

## A probe at maximal charge

For \(k=N-d\) with fixed \(d\), [magnifying the vanishing
signals](../lean/math/FluxMaximal.lean) gives

\[
 \lim_N N^q M = (d+1)(d+2)\cdots(d+q)/q,\qquad
 \lim_N N^q C = d^q/q.
\]

At \(d=0,\ q=2\) the classical result vanishes exactly by rotational
symmetry, while \(N^2 M\to1\). At \(N=k=4,\ q=2\) the exact answer
is \(M=10/123\). See [checks](../lean/checks/CheckFluxRank.lean).
