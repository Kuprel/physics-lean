# A giant transition at two heights

The oscillator makes a quantitative prediction with no adjustable gain.
Use the [projected column states](GiantEmission.md) of charges
\(k=\lfloor N/2\rfloor\) and \(k-2\). Take the second horizontal
multipole of the transition field at heights 1 and 2, in units where
the vacuum disk has radius 1. The [ratio of magnitudes](../lean/checks/CheckFixedHeight.lean)
tends to **81/256** as \(N\to\infty\). These are the calibrated
derivative readings defined below. A common multiplicative calibration
cancels. Equal limiting magnitudes with a nonzero denominator would
contradict this model. No experiment or identification with a laboratory
system is assumed.

## Statement

Let \(q\ge2\) be fixed. Send \(k,N\to\infty\) with \(k\le N\)
eventually and \(k/N\to a\). For each fixed height \(Y>0\), take the
[normalized scan](../lean/math/D3Scan.lean) between charges \(k,k-q\) at
oscillator height \(y=\sqrt N\,Y\). The [measurement](BulkMultipoles.md)
uses the \(q\)-th complex horizontal derivative on the vertical axis,
including the \(y^{2(q+1)}\) factor. It uses the two heavy-state norms
and the norm of the light trace. The [fixed-height theorem](../lean/math/D3FixedHeight.lean)
gives

\[
 \lim_N S_{N,k,q}(Y)=
 (-1)^{q-1}\sqrt{\frac{(1-a)^q}{q}}\,
 \left(\frac{Y^2}{1-a+Y^2}\right)^{q+2}.
\]

This takes one limit. In the [earlier far-field calculation](BulkMultipoles.md)
the height went to infinity first at each fixed rank. Keeping \(Y\)
fixed retains information about where the transition occurs.

## Recovering the size

For \(0<Y<Z\), \(a<1\), the [contrast and its inverse](../lean/math/D3TwoHeights.lean) are

\[
 R=\lim_N\frac{|S_{N,k,q}(Y)|}{|S_{N,k,q}(Z)|}
 =\left(\frac{Y^2(1-a+Z^2)}{Z^2(1-a+Y^2)}\right)^{q+2},\qquad
 a=1-\frac{(1-t)Y^2Z^2}{tZ^2-Y^2},\quad t=R^{1/(q+2)}.
\]

The inferred fraction using the finite-rank ratio converges to \(a\).
At maximal charge the two amplitudes both tend to zero. The proof
of the ratio limit requires \(a<1\). The limiting contrast for
\(q=2,\ a=1/2,\ Y=1,\ Z=2\) is \((3/4)^4\).
A comparison should fix the charges and heights first. If two readings
are used to fit the size, reserve a third height for a prediction.

## Finite-rank control

Write \(r=q+2,\ m=N-k+q\). Put \(E_r\) equal to the average of
\((y^2/(x+y^2))^r\) in the normalized orbital with squared-radius
density \(x^m e^{-x}/m!\). Define

\[
 G=E_r+\frac{(q-r)E_r+r E_{r+1}}N,\qquad
 F=\frac{Y^2}{(m+1)/N+Y^2}.
\]

The [measured error](../lean/math/D3ScanControl.lean) and [height estimate](../lean/math/D3HeightGain.lean)
hold for \(2\le q\le k\le N\). Using the finite matrix quantities
\(C_{N,k,q},d_{N,q},L_{N,q}\) from [the emission calculation](GiantEmission.md)
they give

\[
 \left|S_{N,k,q}(Y)-G\,\frac{C_{N,k,q}}{d_{N,q}}\right|
 \le \frac{32(q+2)(q+3)Y^{q-2}}{N\sqrt{L_{N,q}/N^q}},
 \qquad
 |G-F^r|\le \frac{r(r+1)/(8Y^2)+2r}N.
\]

These bounds are conservative. They control the approximation to the
finite-rank expression. No convergence rate for an arbitrary sequence
\(k/N\to a\) is assumed.

1. [Radial integration](../lean/math/OrbitalWindow.lean) gives a weight for each
   [occupied level](../lean/math/FilteredDet.lean). In the unprojected column all
   levels through \(N\) except \(N-k\) are occupied. The [only possible
   fall](../lean/math/D3OneHole.lean) by \(q\) comes from \(m\).
2. [Removing the center](../lean/math/D3CenterError.lean) leaves a leading pair of
   terms and a remainder with two collective rises. [Integration by parts](../lean/math/HusimiCommutator.lean)
   moves the rises onto the cutoff. The [first derivative](../lean/math/D3DetectorGain.lean)
   gives \(G\). The [second derivative](../lean/math/D3SecondDerivative.lean)
   saves two powers of the height and gives the [remainder estimate](../lean/math/D3DetectorError.lean).
3. The squared radius has [mean and variance](../lean/math/OrbitalVariance.lean)
   \(m+1\). A [reciprocal power estimate](../lean/math/ReciprocalPowerBound.lean)
   cancels the linear fluctuation after integration and [bounds the
   remaining error](../lean/math/OrbitalConcentration.lean) by the variance term.
4. The [light norm limit](../lean/math/D3LightScaling.lean) and [matrix
   coefficient limit](../lean/math/D3ExtremalLimit.lean) give the stated answer.
   The [checks](../lean/checks/CheckFixedHeight.lean) use the full sequence
   \(k=\lfloor N/2\rfloor\), verify the inverse and exclude a unit ratio.

The field is the linear scalar built from the relative oscillator.
The weighting of a derivative and the choice of transition states
are part of the measurement. A test of the full physical correspondence
would require additional independent physical constructions.
