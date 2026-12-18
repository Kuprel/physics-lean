# Curved-spacetime Maxwell evolution

[`Theory.CurvedMaxwell.Geometry.curved_spacetime_maxwell`](../../../math/CurvedSpacetimeMaxwell.lean)
constructs a unique smooth field strength for every admissible initial
state. Both Gauss laws hold on every time slice. The field is invariant
under local scalar gauge changes and obeys causal comparison in both
time directions.

## The geometric input

The [atlas](../../../math/MaxwellAtlas.lean) describes a smooth
four-dimensional spacetime in orthogonal time coordinates
$\mathbb R\times X$. Each spatial chart is parametrized by $\mathbb R^3$
and extends along the time lines. The metric is $l(dt^2-h)$ with
smooth positive $l$. The spatial metric $h$ is encoded by a smooth frame
$Z$ and its inverse via $h=(\det Z)^{-2}Z^TZ$. For an arbitrary positive
$h$ one may factor $h/\sqrt{\det h}=Z^TZ$ in each chart.

[`Geometry.Cauchy`](../../../math/MaxwellDevelopment.lean) gives
the causal relation, Cauchy levels and local normal cones. The shadow of
an event between it and the initial slice is the part of its causal past
or future cut off by that slice. The [Cauchy hypotheses](26c-cauchy-atlas.md)
give compactness of these shadows. On short shadows the squared
time-separation function is positive on the timelike side, has the
correct time orientation and satisfies the metric conormal inequality.
These are precisely the [cone conditions](26b-local-cone.md) used for
the energy estimate.

The formal theorem takes this geometric presentation as input.
The existence of a splitting through a prescribed smooth spacelike Cauchy
surface is a separate result of [Bernal and Sánchez](https://arxiv.org/abs/gr-qc/0512095).
For the local squared-distance calculation see
[Poisson, section 2.1](https://link.springer.com/article/10.12942/lrr-2004-6).
The Lean proof does not derive these geometric inputs from the abstract
definition of a Lorentzian manifold.

## Data and equations

The data are a smooth pair of spatial fluxes $(D,B)$ at time $a$.
The source is a smooth four-current density $(\rho,j)$. In each chart
the three tests for admissibility are
$$
 \partial_t\rho+\operatorname{div} j=0,\qquad
 \operatorname{div}D_a=\rho_a,\qquad
 \operatorname{div}B_a=0 .
$$
The [tensor equations](26e-tensor-fields.md) are $dF=0$ and
$\partial_\mu(\sqrt{-\det g}\,F^{\mu\nu})=J^\nu_{\rm density}$.
The [definition of field strength](../../../math/MaxwellFieldStrength.lean)
requires the tensor transformation rule, these equations, smoothness,
antisymmetry and the prescribed initial trace. No potential is required.

## Proof

1. [Construct flux coordinates](../../../math/MaxwellBundle.lean) using
   the transition Jacobians. The chain rule gives the cocycle identity,
   including on orientation-reversing overlaps.
2. Use [covariance](26f-coordinate-changes.md) and the
   [symmetric reduction](26d-maxwell-flux.md) to identify the same
   [local equation](../../../math/MaxwellLocalSystem.lean) in every chart.
3. Apply the [global Cauchy construction](26c-cauchy-atlas.md), based on
   [smooth local existence](26a-symmetric-evolution.md) and
   [cone comparison](26b-local-cone.md). This produces the evolution even
   for unconstrained data.
4. [Propagate the constraints](../../../math/MaxwellPropagation.lean).
   The divergence of a curl vanishes. The initial tests are both necessary
   and sufficient for the evolution to solve all of Maxwell's equations.
5. Decode any competing tensor solution into the same flux bundle.
   [`unique_tensor`](../../../math/MaxwellFieldStrength.lean) proves
   uniqueness and `tensor_speed` compares different sources and data.
   Only the spatial current inside the causal shadow and the fluxes on its
   base must agree. In a local potential description, `gauge_at` uses
   symmetry of the Hessian of the gauge function to prove $d(A+d\chi)=dA$.
