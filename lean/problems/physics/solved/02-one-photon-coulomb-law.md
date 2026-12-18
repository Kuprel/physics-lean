# Coulomb energy and force for shrinking sources

For sources of fixed sign and fixed charge, the point-source limits hold.
**With arbitrary signed profiles, fixed net charge alone is insufficient.**
Both results are formalized.

## Energy and force

Put \(K(x)=1/(4\pi\epsilon |x|)\), as obtained from
[static photon exchange](../../../math/QEDCoulomb.lean). Write \(B(f,g)\)
for the integral of \(f(x)g(y)K(x-y)\). The
[local integrability estimate](../../../math/CoulombKernel.lean)
applied to absolute densities makes all four terms finite for continuous
compactly supported profiles. Exchanging \(x,y\) shows symmetry, so
[polarizing the energy](../../../math/CoulombProfiles.lean) gives
\[
 E(f+g)-E(f)-E(g)=B(f,g),\qquad E(f)=B(f,f)/2.
\]
The subtraction takes place for each pair of extended clouds.

Let the supports shrink to distinct centres \(a,b\). On the product of
the supports the displacement tends uniformly to \(a-b\). The error for
any continuous kernel there is at most its local oscillation times
\(\|f\|_1\|g\|_1\). Thus [the limit](../../../math/ConcentratingPairs.lean)
only requires a uniform bound on total absolute charge. A one-sign profile
has total absolute charge equal to the absolute value of its net charge.

This applies to both \(K\) and \(-\nabla K\).
[The displacement derivative](../../../math/CoulombWork.lean) commutes with
integration for all sufficiently small supports, by a uniform gradient bound
on a neighbourhood separated from zero. The limits are exactly
**QEDCoulomb.potential** and the vector in **QEDCoulomb.coulomb_force**.

## Counterexample to the unrestricted claim

[Cancellation.counterexample](../../../math/CoulombCancellation.lean) uses
unit net charges, unit separation and unit permittivity. Place a smooth
unit bump at the origin and two alternatives at radii \(1\) and
\(1+\delta/2\) on the same ray. For sufficiently small bump widths their
cross energies \(B,A\) satisfy \(B>A\) by the positive-profile limit.
Weight the outer bump by \(B/(B-A)\) and the inner one by \(1-B/(B-A)\).
The combined charge is one and the interaction is exactly zero. All bumps
fit inside the prescribed \(\delta\)-neighbourhoods. Letting \(\delta\)
decrease to zero contradicts the strictly positive point energy.
