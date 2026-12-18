# Global time and the Poincaré patch

Write the two timelike coordinates as u + iv, and the spatial coordinates
as (w,y). The hyperboloid satisfies u² + v² = L² + w² + |y|², with L > 0.
[Global coordinates](../../../math/AdSGlobalTime.lean) split it as the
circle of time directions times Euclidean space. Replacing the circle by
its real angle gives a surjective covering map from a simply connected
space. Its fibers differ by integral multiples of 2π at fixed (w,y).

Let U = u + w, V = u − w and η(t,x) = −t² + |x|².
The [patch](../../../math/AdSNullSection.lean) U > 0 has coordinates

    z = L²/U,       (t,x) = (L/U)(v,y).
    (U,V,v,y) = (L/z) (L, (z² + η(t,x))/L, t, x).

The inverse is continuous on the entire patch. On the universal cover the
principal lift has −π < τ < π. Rescaling by z/L gives a continuous section
with U = L down to z = 0. Its limiting null vectors represent precisely
the positive rays on the null cone with U > 0, each exactly once.

On the boundary cylinder write the time direction as (cos τ, sin τ)
and the unit spatial direction as (cos θ, y). For |τ| ≤ π the condition
cos τ + cos θ > 0 gives the [open diamond](../../../math/AdSVisible.lean)
|τ| + θ < π. The edge has U = 0.

[Differentiation along curves](../../../math/AdSInducedMetric.lean)
gives the metric L²(dz² + η)/z², or L²(dr² + exp(2r)η) for r = −log z.
The normalized section at z = 0 induces η on boundary tangents.
