# Finite propagation in a coordinate neighborhood

[Hyperbolic.Cut.compareOn](../../../math/HyperbolicChart.lean) compares
two smooth solutions of the [symmetric system](26a-symmetric-evolution.md)
on a compact conical region inside a coordinate neighborhood. If the
forcing agrees there and the data agree at its base, the solutions
agree at the vertex. Either direction of time is allowed.

For a spatial covector $\xi$ let $c(p,\xi)$ be a nonnegative homogeneous
speed bound for the principal symbol,

$$
\left|\sum_k \xi_k v^T A^k(p) v\right| \le c(p,\xi)|v|^2 .
$$

For a difference $u$ of solutions the source terms cancel. With
$e=|u|^2$ and $P^k=u^T A^k u$, the
[pointwise identity](../../../math/HyperbolicFlux.lean) is

$$
\partial_t e-\partial_k P^k
 = 2u^T B u-\sum_k u^T(\partial_k A^k)u .
$$

The right side is bounded in absolute value by a constant times $e$ on
each compact set. Multiply by a nonnegative smooth weight $w$ supported
inside the cone during the time interval. For a future vertex, require
$\partial_t w+c(p,\nabla w)\le 0$ where $w>0$. For a past vertex the
time derivative changes sign. The [boundary term](../../../math/HyperbolicCut.lean)
then has favorable sign. Integrating in space and using an
[exponential integrating factor](../../../math/HyperbolicComparison.lean)
forces $\int we$ to stay zero. Continuity recovers the value at the
vertex even when $w$ vanishes there.

[NormalCone.cut](../../../math/HyperbolicCone.lean) builds this weight
from a smooth function positive on the timelike side with causal,
correctly oriented conormal. In a convex normal neighborhood one uses
positive timelike squared separation near the short cone and cuts it
off outside the neighborhood. The gradient is the radial geodesic
tangent up to sign and scale, as described in [Poisson, section 2.1](https://link.springer.com/article/10.12942/lrr-2004-6).
The geometry is an explicit input to the comparison theorem.

[Smooth cutoffs](../../../math/HyperbolicExtension.lean) equal to one
near the compact set preserve first derivatives there. Thus comparison
is local, and [solveOn](../../../math/HyperbolicChart.lean) supplies a
solution near any compact subregion with smooth local data. Neither
the data nor the coefficients need to extend across the chart boundary.
