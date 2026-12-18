# The rotating BTZ quotient

Let L,G > 0 and ML ≥ |J|. The [main theorem](../../../math/BTZEscape.lean)
combines the quotient map, the pullback metric, the signed radii, the
exterior and the normalized null generator.

## From two isometries to a metric

Use the [determinant-one model](../../../math/AdSHyperboloid.lean) of
unit AdS₃. For a real number a, let A(a) have rows (0,a) and (1,0),
and write Uₐ(s) = exp(s A(a)). [Transport](../../../math/BTZTransport.lean)
is defined even when a = 0. The resulting shear matters at extremality.
For dimensionless t = v/L, y = r/L and unwrapped angle x, take

    X = Uₐ(t+x) N(y) Uᵦ(t−x),        N(y) = [[1,y],[0,1]].

An angular shift s acts by X ↦ Uₐ(s) X Uᵦ(−s). Differentiating the
[developing map](../../../math/BTZDevelopment.lean) gives

    −det(dX) = (2(a+b)−y²) dt² + 2 dt dy + 2(a−b) dt dx + y² dx².

In particular the angular orbit norm recovers y². Multiplying by L²
and comparing the time and mixed coefficients with the
[ingoing metric](../../../math/BTZ.lean) fixes both constants

    a = 2G(M−J/L),       b = 2G(M+J/L).

## The global quotient

Write k = √a and l = √b. The exterior y > k+l maps homeomorphically
onto an [open region](../../../math/BTZChart.lean) of the quadric.
The [inverse](../../../math/BTZExterior.lean) uses the scalar
(1,k) X (l,1)ᵀ and its sign reversals. The determinant supplies the
[missing matrix entry](../../../math/BTZReconstruction.lean). A shear
coordinate replaces the logarithmic ratio whenever a rate vanishes.

The [angular projection](../../../math/AngularCover.lean) gives a
[covering of the cylinder](../../../math/BTZCylinder.lean). Two points in
this region have the same image exactly when one is obtained from the
other by the isometry above for s = 2πj, j integral. The action is free
and properly discontinuous. The exterior admits a [single-valued time
function](../../../math/BTZTime.lean) excluding closed regular causal curves.

## Horizon test and normalization

The [unique ordered radii](../../../math/BTZRadii.lean) satisfy

    p = L(k+l),  q = L(l−k),  p ≥ |q|,
    p² + q² = 8GML²,         p q = 4GJL.

For r > 0 the lapse squared is F = (r²−p²)(r²−q²)/(L²r²).
The ingoing determinant is −r⁴, including at positive roots. A future
causal curve satisfies dr/ds ≤ F (dv/ds)/2. Factoring out r−p and applying
an [integrating factor](../../../math/BTZBarrier.lean) prevents crossing
from r ≤ p to r > p. For r > p a [corotating signal](../../../math/BTZEscape.lean)
with reciprocal radius decreasing linearly reaches the conformal boundary
at finite time and angle. This test uses differentiable paths with continuous
ingoing time speed in the ingoing chart.

For p > 0 the [horizon generator](../../../math/BTZGenerator.lean)
∂ᵥ + q/(Lp) ∂ₓ lowers to dr and is the unique null tangent with unit
ingoing time component. The proof includes q = ±p. At M = J = 0 both
radii vanish and the result makes no angular velocity claim.
