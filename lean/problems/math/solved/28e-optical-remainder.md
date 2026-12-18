# Maxwell geometric optics before a caustic

The main result is [`Chart.maxwell_geometric_optics`](../../../math/MaxwellGeometricOptics.lean).
Take a smooth wave chart, a smooth phase with nonzero differential, a
nowhere-zero leading two-form, and a matched hierarchy through $N+4$.

* The [metric calculation](../../../math/OpticalSignature.lean) proves
  the Lorentz signature from the frame. The principal equations imply
  that the time component of the phase gradient is nonzero. The
  [leading field laws](28a-optical-field.md) give affine null rays, unit
  transverse polarization parallel modulo the wave normal, and
  $\nabla_\mu(I k^\mu)=0$.
* In a [normal ray family](../../../math/OpticalBundle.lean), the
  transport and calibration of the screen and orthogonality at the
  initial cut suffice to derive the transverse Jacobi equation. The
  screen convention uses $-g$ so its two spacelike directions have
  positive square. This change leaves the connection and ray equations
  invariant. The [first cut](../../../math/FirstCaustic.lean) occurs
  at the first determinant zero or the chosen endpoint. On each compact
  segment strictly before it, the determinant has a positive lower bound.
* On a compact causal region in the chart, the
  [comparison estimate](28d-optical-comparison.md) with $m=N+1$
  bounds the error of the packet through $N+4$. The
  [four intervening terms](../../../math/OpticalRemainder.lean) together
  cost at most another constant times $\epsilon^{N+1}$. For the expansion
  ending at order $N$, every field component therefore satisfies
  $$
     \left|F_{ij}-\sum_{m=0}^N\epsilon^m
       \cos(S/\epsilon+\theta-m\pi/2)(F_m)_{ij}\right|
       \le C\epsilon^{N+1}, \qquad 0<\epsilon\le1.
  $$
  The constant is uniform on the segment, also in $\epsilon$ and $\theta$.
  No uniformity at a caustic is asserted.

For this estimate, smooth matching means that the coefficients satisfy
the recurrence through $N+4$ on the causal region and the initial
alternating field agrees there with the corresponding long packet.
`Chart.first_omitted` only uses the equations locally.
[`Chart.cauchy_approximation`](../../../math/MaxwellGeometricOptics.lean)
takes compatible data in the [Cauchy theorem](26g-curved-maxwell.md)
and obtains the unique exact field together with its error estimate.
Each observation point must have its domain of dependence in the
region, as witnessed by an energy cut or a short normal cone.
