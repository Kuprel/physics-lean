# Expanding flat vacuum and the observer horizon

The [connection](../../../math/FlatConnection.lean) of
−dt² + a(t)² d**x**² is torsion free and metric compatible.
[Contracting the curvature](../../../math/FlatCurvature.lean) gives the
time and spatial equations for H = a′/a, with a common source normalization

    3 H² = ρ + Λ,       2 H′ + 3 H² = Λ − p.

In vacuum, Λ > 0 and H > 0 give H = √(Λ/3). The derivative of
log a(t) − tH vanishes, and a(0) = 1 fixes the integration constant.
[FlatExpansion.vacuum_solution](../../../math/FlatEvolution.lean)
also verifies that the resulting exponential solves the equations.

[Radial signals](../../../math/RadialSignals.lean) from a comoving
distance r can arrive at the origin only if (a x′)² ≤ 1 along the path.
For F′ = 1/a, the function x + F is nondecreasing. At fixed emission
and reception times s ≤ t this bounds r by F(t) − F(s). The incoming
null path x(u) = F(t) − F(u) realizes equality.

For the exponential scale factor take F(u) = −exp(−uH)/H. Its limit
at infinity is zero. The supremum of the reachable comoving radii
is exp(−sH)/H. Multiplying by a(s) gives the constant proper radius
1/H = √(3/Λ). [FlatExpansion.flat_vacuum](../../../math/VacuumHorizon.lean)
proves both conclusions.
