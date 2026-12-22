# Calibrating higher harmonics with occupied orbitals

The [moving hole](HoleMotion.md) gives the correct first correction
to the power. To test the next correction, we keep that geometry and
change the unit used to measure each harmonic. A single rule for the
vacuum gives the [orders four through six](../lean/checks/CheckDropletCell.lean)
coefficient $-3$ at half charge. The earlier rule gave $+1$.
The [remaining error](CellBoundary.md) is exponentially small at
positive limiting charge density and prevents exact agreement with
the sharp circle. The [projected vacancy](Vacancy.md) uses this same
vacuum rule on different states and gives exact far-field amplitudes.

## Assumptions

The circular hole and its state space remain as in the
[position calculation](HoleMotion.md). We now model the vacuum
fluctuations of the probes in orbital units. The model makes the
following extra physical choices.

1. Each orbital $j=0,1,\ldots$ has capacity one and energy $j+1/2$.
   Impose total occupation $N$ and the [disk energy](../lean/math/DropletAffinePlane.lean)
   $N^2/2$. Fractional occupations and infinite support are allowed
   at the outset.
2. For each $q>0$, use the occupied trace of the one-orbital
   commutator $[\partial^q,X^q]$ as the squared norm before removing
   the center. The constant moment is the total flux $N$.
3. Restore the center by an independent complex Gaussian translation.
   Its variance in orbital units is $1/N$, as fixed by the
   [dipole normalization](../lean/math/DropletCellTranslation.lean).
   Use the resulting centered vacuum norm to calibrate the
   transition on the position disk.

The [Lean statement](../lean/math/DropletCellModel.lean) exposes the trace
and translation prescription. These are assumptions about vacuum
two-point data. The three [affine brackets](AffineCalibration.md)
alone do not imply the higher-order prescription. The derivation of
these choices from quantum gravity is open.

## Why this fixes the powers

For occupations $w_j$, subtract the fully filled sequence
$f_j=\mathbf1_{j<N}$ and sum the penalties

$$
(j+1/2-N)(w_j-f_j).
$$

Every term is nonnegative. The total vanishes by the two sum rules.
Thus [the unique occupations](../lean/math/DropletCellFilling.lean) are
$f_j$. A direct [polynomial calculation](../lean/math/DropletCellBracket.lean)
evaluates the commutator on $X^j$. After cancellation, the total
uncentered powers are

$$
T_0=N^2,\qquad T_q=\sum_{j=\max(0,N-q)}^{N-1}
  \frac{(j+q)!}{j!}\quad(q>0).
$$

Write $C_q$ for the centered powers. Translating every point by
$z/\sqrt N$, expanding and taking the
[Gaussian norm](../lean/math/DropletCellGram.lean) gives

$$
T_q=\sum_{r=0}^q {q\choose r}^{\!2} r! N^{-r} C_{q-r}.
$$

For a sequence $A$ form the series $\sum_q A_q x^q/(q!)^2$.
Translation multiplies the series by $\exp(x/N)$.
[Formal inversion](../lean/math/DropletCellSeries.lean) fixes every $C_q$.

The alternating signs in the inverse require a consistency check.
Using [the two operator orderings](../lean/math/DropletCellOrdering.lean)
and a binomial identity, one can rewrite $C_q$ as a
[sum of nonnegative terms](../lean/math/DropletCellPositive.lean) for
$N\ge2$. It is strictly positive for $2\le q\le N$. On the
orthonormal basis of $\ell^2(\mathbb N)$, the vectors
$\sqrt{C_q}\,e_q$ then [realize all the specified powers](../lean/math/DropletCellModel.lean)
simultaneously. The proof constructs two-point data. Higher
correlations and interactions would require more information.

The zero mode has power $N^2$, the dipole vanishes and the
[quadrupole has power](../lean/math/DropletCellQuadratic.lean) $2(N^2-1)$.
The latter also follows independently from the affine brackets.
At $N=6$, [direct evaluation](../lean/checks/CheckDropletCell.lean) gives
$C_4=4270$, $C_5=308000/9$ and $C_6=2745155/9$.

## Comparison

The new [unit of amplitude](../lean/math/DropletCellSignal.lean) is
$\sqrt{C_q/N^q}/N$. The same position states, nesting disk and
far-field moments as before determine the reading. At order two
it coincides exactly with the affine prescription.

Only at the [comparison step](../lean/math/DropletCellComparison.lean)
do we identify $C_q$ with the squared norm of the traceless
matrix excitation. This equality holds at every rank and order.
For fixed $q\ge2$ and $k/N\to a\in(0,1]$ with $k\le N$, the
difference between matrix and calibrated hole power vanishes
faster than every fixed inverse power of $N$.

For $q\ge4$ and $0<a<1$ the same rule gives the
[three-order prediction](../lean/math/DropletCellSpacing.lean)

$$
N^2(D_q-1/N)\longrightarrow
1+(1-a)\left(2-\frac{q(q+1)}{2}\right).
$$

The proof uses the centered norm, orbital ladder and nesting
estimate. It does not assume the matrix transition or its limiting
spacing. The [separate matrix calculation](../lean/math/FluxSpacingPrediction.lean)
gives the same limit. An arbitrary common gain cancels in $D_q$.
The [finite-rank discrepancy](CellBoundary.md) tests a different
question, namely whether recalibrating each harmonic separately
can produce exact equality at more than one charge.
