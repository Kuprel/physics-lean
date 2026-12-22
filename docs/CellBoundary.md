# The finite-rank error after vacuum calibration

The [occupied-orbital calibration](CellCalibration.md) recovers every
fixed inverse-power correction to the far-field power in the reduced
model. An error still remains. This page identifies its leading term,
its sign and the obstruction to fixing it with a new vacuum scale.

Let $N$ denote rank, $k$ incoming charge, $q\ge2$ fixed harmonic
order, and $b=1-a$, where $k/N\to a\in(0,1]$ and $k\le N$. Set

$$
E_{N,k,q}=\lvert A_{\rm matrix}\rvert^2-\lvert A_{\rm hole}\rvert^2.
$$

For every such sequence, [Lean proves](../lean/math/DropletCellRate.lean)
that $E_{N,k,q}>0$ for all sufficiently large $N$ and

$$
\frac{\log E_{N,k,q}}{N}\longrightarrow
-\big(1-b+b\log b\big),\qquad 0\log0=0.
$$

At half charge this is $(\log 2-1)/2$, about $-0.15343$. At maximal
charge it is $-1$. This logarithmic rate alone does not determine
the prefactor. Rounding the charge or replacing the exact cutoff
by its leading term can change the prediction.

## The leading error

Use $m=N-k$, and let $x_N$ be the squared
[nesting radius](../lean/math/FluxModuli.lean) in the quantum position
coordinate. The exact expressions needed are

$$
x_N=N(1+1/N)\big(\sqrt{1+1/N}-\sqrt{1/N}\big)^2,\quad
p_j=e^{-x_N}\frac{x_N^j}{j!},\quad
L_{N,k,q}=\frac{(m+1)\cdots(m+q)}{N^q}.
$$

The sharper [leading-term theorem](../lean/math/DropletCellRate.lean) is

$$
\frac{E_{N,k,q}}{L_{N,k,q}\,p_{m+q}}
\longrightarrow \frac{1+b+\dots+b^{q-1}}{q}.
$$

The right side is positive including at $b=0$. At half charge and
order two, $L_{N,k,2}\to1/4$, giving the
[checked prediction](../lean/checks/CheckCellBoundary.lean)
$E_{N,k,2}/p_{m+2}\to3/16$.

## What produces it

At finite rank the two powers share a factor from the shape, the
orbital ladder and the vacuum norm. The additional factors have
different origins.

* **Hole.** The smaller circle must stay inside the larger circle.
  Let $S_j$ be the fraction of the $j$th Gaussian monomial mass
  inside that disk. The extra factor is $S_{m+q}/S_m$.
  A [radial integral](../lean/math/FluxBoundary.lean) gives
  $S_j-S_{j+1}=p_{j+1}$. The lost fraction divided by $p_{m+q}$
  tends to a [finite geometric sum](../lean/math/FluxBoundaryLimit.lean).
  [Stirling bounds](../lean/math/FluxBoundaryRate.lean) give its logarithmic
  rate even when $m$ stays bounded.
* **Matrix.** Removing the trace leaves a finite alternating sum in
  the column norm. The correction factor differs from one by
  [less than any fixed exponential scale](../lean/math/D3ProjectionExponential.lean)
  in the limit under consideration. The proof bounds its last terms
  by a geometric numerator divided by a factorial.

The [comparison of rates](../lean/math/DropletCellResidual.lean) makes the
nesting effect dominant. This identifies what the specific hole
model loses. It does not show that physical gravity loses the same
information.

## A test with two charges

Fix $q$ and two limiting charge fractions $0<a_1<a_2\le1$.
Allow the predicted power to be multiplied by **any** scalar
depending on $N$ and $q$, even one chosen anew at each rank.
For every sufficiently large $N$, [no such scalar](../lean/math/DropletCellGain.lean)
can give both exact matrix powers. The required fractional
adjustments have different exponential rates. The
[example](../lean/checks/CheckCellBoundary.lean) uses half and three-quarters
charge.

Thus a change confined to the vacuum normalization cannot close
this gap. A [second obstruction](VacancyOrder.md) also rules out
arbitrary common positive position measures for a pair of fixed
charges at high rank. The [orbital vacancy](Vacancy.md) replaces
the sharp states, keeps the harmonic polynomial, and predicts both
transitions at every allowed rank. The error quantified on this
page belongs to the earlier sharp-circle prescription.
