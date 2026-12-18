# Lorentz force from point stress balance

Use proper time \(s\) on a smooth worldline \(X\) in a smooth metric.
The monopole stress and current put \(m u^a u^b\) and \(q u^a\) on the
line, with \(u=dX/ds\). The field \(F\) is external. The calculation
excludes self-force, spin and higher multipoles.

Test \(\nabla_a T^{ab}=F^b{}_a j^a\) with a covector \(\phi\).
The divergence acts on the test with a minus sign. Evaluation of the
line measures gives
\[
\int \big[m u^b \nabla_u\phi_b+q\phi_b F^b{}_a u^a\big]\,ds=0.
\]
[LocalBalance](../../../math/PointStress.lean) uses a sufficient family
of these weak tests. On every segment \([a,b]\) take one coordinate
covector times \(w=(s-a)(b-s)\). The endpoint values vanish. Equivalently
one can extend this tent by zero and smooth it at the endpoints. Its
derivatives stay bounded and converge away from the endpoints, so dominated
convergence gives the same identity from smooth tests.

The connection on a covector contributes \(-m w\,\Gamma^i_{ab}u^a u^b\).
[Integration by parts and localization](../../../math/MetricMotion.lean)
turn the integral of \(m w' u^i\) into the ordinary acceleration term.
Thus **PointStress.lorentz** gives \(m\nabla_u u=q F(\cdot,u)^\sharp\).
Skew symmetry makes this force orthogonal to \(u\).
