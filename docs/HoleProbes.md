# Quantum readings at several heights and harmonics

[The moving hole](HoleMotion.md) is a reduced bulk model for a giant.
Its charge eigenstates, measure and vacuum scale are fixed before
comparing with a matrix trace. Two tests separate agreement at leading
order from disagreement at finite rank.

Throughout, power is the squared magnitude of a normalized transition
amplitude. The incoming charge is $k$, the outgoing charge is $k-q$,
and $k/N\to a$. Each harmonic $q\ge2$ stays fixed as $N$ grows.

## Fixed positive height

Let $b=1-a$ and $f=Y^2/(b+Y^2)$. At every fixed $Y>0$ and
$0<a\le1$, both [signed amplitudes](../lean/math/FluxProbeComparison.lean)
converge to

$$
-(-1)^q\sqrt{b^q/q}\, f^{q+2}.
$$

The sign uses the monomial phase convention. The limiting power

$$
I_q=\frac{b^q}{q} f^{2(q+2)}
$$

holds for **every** choice of nonzero eigenfunctions and regular
radial metric in the model, even when these choices vary with rank.
The [order-two check](../lean/checks/CheckHoleProbe.lean) gives $32/6561$
at $a=1/2$, $Y=1$. The real parts at orders two and three have
opposite signs in the specified convention.

At one common height $qI_q=f^4(bf^2)^q$. Three harmonics therefore
satisfy a [test without a fitted charge or gain](../lean/checks/CheckFluxSpacing.lean),

$$
9I_3^2=8I_2 I_4.
$$

It remains true after multiplying all three powers by the same
constant. At maximal charge all three limiting powers vanish, so
the test is informative for $0<a<1$.

### Independent calculations

1. The [matrix integral](../lean/math/D3MatrixScan.lean) uses a weighted trace
   between normalized, centered minors. Its weight at $z$ is
   $z^q(NY^2/(\lVert z\rVert^2+NY^2))^{q+2}$.
   The [matrix proof](../lean/math/D3FixedHeight.lean) controls the change
   from projection to the traceless subspace.
2. For each allowed position of the hole take the derivative of
   the bulk scalar at height $Y$, calibrated by the
   [vacuum boundary mode](DropletEdge.md). Take its
   [matrix element](../lean/math/FluxLocal.lean) on the position disk.
   A [uniform small-hole estimate](../lean/math/FluxUniform.lean) and
   [contractivity](../lean/math/FluxOperator.lean) justify replacing the
   symbol by its point limit inside the integral.
3. [Angular multiplication](../lean/math/FluxLocalIntegral.lean) selects
   the radial density of degree $N-k+q$. The normalization uses
   both truncated masses. The change in a unit-interval average
   is [bounded by the omitted probability](../lean/math/FluxRadial.lean).
   The [orbital spread](../lean/math/FluxRadialLimit.lean) and the cutoff
   contribution vanish in the limit. This yields the
   [bulk prediction](../lean/math/FluxProbeLimit.lean).

These steps establish a limit for each fixed height. The next test
takes the far-field observable at each finite rank first. No exchange
of these limits is used.

## A far-field test of the next correction

For each system write $I_{N,j}$ for its far-field power and
$W_j=jI_{N,j}$. For $q\ge4$ and $0<a<1$ consider

$$
D_q=\frac{W_{q+2}}{W_{q+1}}-\frac{W_{q+1}}{W_q}.
$$

Each denominator tends to a positive value in the chosen units.
An [arbitrary common nonzero gain](../lean/math/FluxSpacing.lean) cancels
at each rank. The [first three calculations](../lean/math/FluxSpacingPrediction.lean)
can now be compared with the [occupied-orbital calculation](../lean/math/DropletCellSpacing.lean).

| System | $D_q$ through second order | $\lim N^2(D_4-1/N)$ at half charge |
|---|---|---|
| Classical hole | $o(N^{-2})$ | Diverges to negative infinity |
| Quantized translation | $1/N+1/N^2+o(N^{-2})$ | $+1$ |
| Traceless matrix | $1/N+[1+(1-a)(2-q(q+1)/2)]/N^2+o(N^{-2})$ | $-3$ |
| [Occupied-orbital calibration](CellCalibration.md) | $1/N+[1+(1-a)(2-q(q+1)/2)]/N^2+o(N^{-2})$ | $-3$ |

The [orders 4, 5 and 6 example](../lean/checks/CheckFluxSpacing.lean)
therefore detects a difference that survives a rescaling of the
detector. The coefficients $+1$ and $-3$ refer to the ratio
difference. The coefficient $1/8$ in the
[half-charge test](HoleMotion.md) refers to a single power difference.
The [new calibration](../lean/checks/CheckDropletCell.lean) changes the
relative scale of the harmonics. An [exponentially small error](CellBoundary.md)
remains for the sharp hole even after the second coefficients agree.
The [projected vacancy](Vacancy.md) changes the states and matches
the far-field amplitudes at each allowed finite rank.

The proof retains the radius of the outer circle. For $j\ge4$ the
smaller displacement changes [neither coefficient](../lean/math/FluxSpacingSteps.lean).
Replacing an ordinary power by the sequence of distinct orbital
steps gives exactly $1/N+1/N^2$ in the reference calculation.
[The relative coefficient](../lean/math/FluxSpacingWeights.lean) for the
matrix correction is $-c_j/j$, where $c_j$ comes from the
[centered light norm](GiantCorrections.md). Its second finite
difference is $2-q(q+1)/2$. The [ratio argument](../lean/math/FluxSpacingExpansion.lean)
requires no rate of convergence for the charge fraction.

These are falsifiable consistency conditions for the specified
model calculations. Connecting them to laboratory observables would
require a separate physical identification.
