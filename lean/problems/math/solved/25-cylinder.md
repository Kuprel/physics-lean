# Classical reconstruction on the AdS₃ boundary cylinder

Use the [ingoing Bondi gauge](../../../math/AdSGravity.lean) with L ≠ 0.
The local equations give P+Q = F(t+x) and P−Q = H(t−x).
An angular turn translates the first argument by 2π and the second by
−2π. [Descent](../../../math/AdSCylinderData.lean) is possible exactly
when both profiles are 2π-periodic. The converse follows by reading both
combinations at angle zero at arbitrary times.

The [bulk metric and stress](../../../math/AdSCylinderMetric.lean)
are single-valued on the cylinders. In every lifted angle their components
are smooth and equal the original tensors. Thus the vacuum equation,
the flat-boundary conditions and the Ward identities hold in these charts.
The [inverse correspondence](../../../math/AdSCylinderStress.lean)
identifies periodic Ward stresses with global solutions in this gauge.
The first row of the stress is recovered directly as

    P = (g_tt/L² + exp(2q))/4,      Q = g_tx/(2L²)

at every logarithmic radius q, hence also in the boundary limit.

## One angular turn at constant stress

For constant waves a,b the stress has diagonal entries (a+b)/2 and
off-diagonal entries (a−b)/2. [The resulting metric](../../../math/AdSConstantStress.lean)
is the pullback by the [two-sided developing map](24-btz.md). Its geometric
holonomy is the action of the pair of Hill transports at 2π, with the
right matrix acting inversely. This is the monodromy of the locally AdS
geometry. Parallel transport by the curved Levi-Civita connection would
depend on the chosen path.

* The stationary global hyperboloid fixes M = −1/(8G), J = 0. Both waves
  equal −1/4 and both transports are −I. The pair acts trivially.
* For ML ≥ |J| both waves are nonnegative. Each positive coefficient a
  gives trace 2 cosh(2π√a) > 2. A zero coefficient gives a nonidentity
  shear of trace two. This includes extremal and zero-mass BTZ.

The [geometric actions](../../../math/AdSCylinderHolonomy.lean) are
therefore not conjugate. Integer powers give exactly the exterior
identifications. At fixed scales, changes of frame by the two-sided
determinant-one action preserve the ordered chiral traces. These
[recover both charges](../../../math/AdSHolonomyCharges.lean),
including the sign of the spin when the two chiralities are ordered.
