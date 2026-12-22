# Single particles at finite rank

Work in the [traceless matrix oscillator and relative fermion model](OscillatorDictionary.md).
A charge \(p\) trace creates \(T_p=\operatorname{tr}(\widehat X^p)\) from the
unit vacuum. Here \(\widehat X=X-\operatorname{tr}(X)I/N\). For \(p\ge2\)
let \(L_p\) be the span of products of at least two traces of charges
at least two summing to \(p\). Define \(O_p\) by orthogonally projecting
\(T_p\) onto \(L_p^\perp\). All three definitions are on the matrix side.
See [MatrixSingleParticle](../lean/math/MatrixSingleParticle.lean).

[TraceExclusion](../lean/math/TraceExclusion.lean) and [TraceTime](../lean/math/TraceTime.lean)
give, at every positive rank and every integer \(p\ge2\),

\[
 T_p\in L_p \ \Longleftrightarrow\ O_p=0\ \Longleftrightarrow\ p>N,
 \qquad \langle O_p,U(t)O_p\rangle=e^{-ipt}R_p(N).
\]

For \(2\le p\le N\), with \((a)_k=a(a+1)\cdots(a+k-1)\),

\[
 R_p(N)=\|O_p\|^2
 =\frac{p^2}{\displaystyle\sum_{j=N-p}^{N-1}j!/(j+p)!}
 =\frac{p^2(p-1)}
 {1/(N-p+1)_{p-1}-1/(N+1)_{p-1}} .
\]

For \(p>N\), \(R_p(N)=0\). The last expression in the allowed range
matches [Aprile et al., equation (60)](https://arxiv.org/abs/2007.09395)
with unit oscillator contraction. The comparison concerns the color
coefficient. No spacetime or coupling dependence of an interacting
four-dimensional field theory enters the proof.

## How the fermions compute the projection

Write \(D\) for the filled determinant and \(D_{j,p}\) for the
determinant with its orbital \(j\) raised by \(p\), leaving the column
in place. Put

\[
 B_p=\sum_{j=0}^{N-1}\frac{j!}{(j+p)!}D_{j,p}.
\]

* [Repeated levels](../lean/math/FermiDeterminant.lean) give zero. For
  \(2\le p\le N\), [lowering](../lean/math/HoleLowering.lean) and
  [cancellation](../lean/math/SeaCancellation.lean) give
  \(\sum_i\partial_i^k B_p=0\) for \(1\le k<p\) and \(pD\) for \(k=p\).
  The two surviving terms in each lowering computation come from
  moving the excited particle and filling its hole.
* The first equation for \(k=1\) removes the [common shift](../lean/math/FermionCenter.lean).
  The difference between a centered and an ordinary power sum is
  divisible by the first power sum. Consequently the lower products
  pair to zero with \(B_p\) and the single trace pairs to \(p\|D\|^2\).
  The degree is \(p+N(N-1)/2\). See [SlaterGrade](../lean/math/SlaterGrade.lean).
* Orthogonal [Slater determinants](../lean/math/SlaterNorm.lean) give
  \(\|B_p\|^2=M_p\|D\|^2\), where \(M_p\) is the factorial sum in
  the denominator. [SeaDualNorm](../lean/math/SeaDualNorm.lean) proves this
  before using the matrix correspondence.
* [Finite generation in each degree](../lean/math/TracePartitions.lean)
  bounds the quotient by lower products by one dimension, and
  [above rank](../lean/math/SingleTraceQuotient.lean) by zero. This proves
  that the normalized particle vector \((p/M_p)B_p/\|D\|\) differs
  from the image of \(T_p\) by lower products. Orthogonality then
  identifies the [matrix projection](../lean/math/MatrixSingleParticle.lean).
  [Telescoping](../lean/math/TraceTwoPoint.lean) evaluates the sum.

The [checks](../lean/checks/CheckTraceExclusion.lean) give squared norms
\(6,40,5040/17\) for \(p=N=2,3,4\), respectively. At rank two
the raw quartic trace creates a nonzero vector entirely in \(L_4\).
This distinguishes removal of a single particle from removal of all
states of that charge.

This is a finite-rank test of a model of half-BPS states. A construction
of interacting type IIB theory and super Yang–Mills at matched couplings,
including their physical observables and source functionals, is still
required for [U23](../todo.txt).
