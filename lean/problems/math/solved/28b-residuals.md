# Residuals at arbitrary finite order

Put $\epsilon=\omega^{-1}$ and use the real weights
$$
 c_m=\epsilon^m\cos(S/\epsilon+\theta-m\pi/2).
$$
[`real_carrier`](../../../math/OpticalCarrier.lean) proves
$|c_m|\le\epsilon^m$ for $\epsilon>0$ and $dc_{m+1}=c_m\,dS$.
The arbitrary constant offset allows either quadrature.

For a first-order Maxwell operator $P$, denote its differential symbol
by $P_k$. A [matched hierarchy](../../../math/OpticalHierarchy.lean)
consists of smooth alternating forms with
$$
 P_k F_0=0,\qquad P F_m + P_k F_{m+1}=0,\quad 0\le m<N
$$
for both exterior differentiation and metric divergence. The product rule
then gives an exact equality
$$
 P\left(\sum_{m=0}^N c_m F_m\right)=c_N P F_N .
$$
The first two coefficients therefore satisfy the
[optical laws](28a-optical-field.md) wherever the leading term is regular.

The [coordinate map](../../../math/OpticalEvent.lean) identifies the
four commuting partial derivatives with the time and space derivatives
used in the evolution theorem. For the [metric](../../../math/OpticalMetricChart.lean)
in these coordinates, [Jacobi's formula](../../../math/MetricVolume.lean)
gives $\partial_i\sqrt{-g}=\sqrt{-g}\,\Gamma^a{}_{ia}$.
Consequently the residual equality holds also for
[the physical field components and densitized divergence](../../../math/OpticalDensity.lean).
These identities control the forcing in the equation for the error.
The size of the error itself still requires a stability argument.
