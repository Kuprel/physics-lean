# Pointwise response to the Maxwell residual

For a symmetric hyperbolic system in three space dimensions,
[`stable_zero`](../../../math/HyperbolicResponse.lean) constructs a smooth
solution $z$ of the inhomogeneous problem with zero data at $t=a$. On
$|t-a|\le R$ it proves
$$
  |z_i(t,x)|\le M B,\qquad
  B\ge\sup_{j,|\beta|\le3}|\partial_x^\beta f_j|.
$$
The constant depends only on the spatial support, coefficients and time
slab. The proof passes a uniform energy inequality through the mesh
limit, including the case $B=0$. It requires no bounds on time derivatives
of the source.

For a compact region use a smooth cutoff equal to one on a neighborhood
of the region. Apply the estimate to the cutoff coefficients and source.
[`local_stability`](../../../math/HyperbolicResponse.lean) compares two
arbitrary smooth fields on the region with identical initial data and
that source difference. The energy cut at each observation event shows
their difference there equals $z$. This works in either time direction.

[`energy_equation`](../../../math/OpticalEnergy.lean) computes the
source of the six evolution equations for **any** smooth alternating
field from its exterior derivative and densitized divergence. For a
matched packet of order $L$, `packet_defect` gives exactly the carrier
$c_L$ times the source of its final coefficient. For an exact vacuum
field, `exact_state` gives zero source.
