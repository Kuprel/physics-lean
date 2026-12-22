# Recovering traces from interior measurements

The [bounded quantum droplet](QuantumDroplet.md) gives a scalar field
on the open half-space. It contains the [trace operators](OscillatorDictionary.md)
of the relative oscillator. To recover them, one can stay at positive
height throughout. The main new point is control of the output vector
even when the limiting trace operator is unbounded.

## The measurement

Use oscillator coordinates \((a,b,y)\). In the chart of the
compact-source problem these are
\(((a+ib)/\sqrt N,\log(y/\sqrt N))\). Given a matrix element \(u\)
of the scalar field at those coordinates, form

\[
  s_0=\pi u,\qquad s_{k+1}=\frac{(\partial_a+i\partial_b)s_k}{2(k+2)},
  \qquad R_k(y)=y^{2(k+1)}s_k(0,0,y).
\]

Each derivative exists. The [kernel calculation](../lean/math/DropletJet.lean)
cancels the derivative of the numerator in the indicated complex
direction. [Uniform bounds](../lean/math/DropletJetBounds.lean) on the derivative
kernels permit [differentiating under the integral](../lean/math/DropletJetIntegral.lean).
For any integrable complex plane density \(f\) the [reading](../lean/math/DropletMultipole.lean)
has the [exact formula](../lean/math/DropletFarMoment.lean)

\[
  R_k(y)=\int_{\mathbb C}
  \left(\frac{y^2}{|z|^2+y^2}\right)^{k+2}z^k f(z)\,d^2z.
\]

This tends to the ordinary moment whenever that moment is absolutely
integrable. A [compact-ball argument](../lean/math/DropletPairs.lean) proves
integrability of the density for every pair of particle states.
At a fixed height \(R_k(y)/\pi\) therefore [determines a unique
bounded operator](../lean/math/DropletReadout.lean) \(A_k(y)\). The
[operator integral](../lean/math/DropletInstrument.lean) has norm at most
\(y^2(y/2)^k\).

## Vector error

For a relative polynomial state with normalized orbital polynomial \(p\),
write \(C_l(p)=\sum_i\|z_i^l p\|_{\rm Fock}^2\), using the factorial
inner product. The [cutoff error](../lean/math/DropletWindow.lean) and a
[weighted Cauchy–Schwarz estimate](../lean/math/HusimiWeighted.lean) give

\[
  \|(A_k(y)-T_k)p\|\le \frac{k+2}{y^2}\sqrt{N C_{k+2}(p)}.
\]

Here \(T_k\) multiplies by the centered power sum. The [same
estimate](../lean/math/DropletStrong.lean) holds for the adjoints with
polynomial input. The [proof](../lean/math/DropletVector.lean) tests the
difference against a dense set of bras and then against the
difference itself. It applies for any fixed \(N>0\) and degree,
including \(k>N\).

## Projected spherical giants

For an incoming projected column of charge \(k\), the conjugate
orientation at order \(1\le q\le k\) [converges in norm](../lean/math/D3FarField.lean)
to a scalar multiple of the projected column of charge \(k-q\).
If this charge is one the outgoing vector is zero. The light state
is recovered by the opposite orientation on the filled sea.

The [normalized reading](../lean/math/D3Scan.lean) uses these particle states
and their three norms. Taking the far-field limit at each fixed
rank gives the exact [matrix three-point coefficient](GiantEmission.md).
Taking the large-rank limit afterwards recovers the signed scalar
value on the rotating orbit divided by \(\sqrt q\).
[Checks](../lean/checks/CheckMultipole.lean) include an unnormalized amplitude
of \(-75/4\) at \(N=k=4,\ q=2\).

These statements concern the oscillator and its linear scalar extension.
They do not assume a nonlinear spacetime for an off-diagonal density,
or supply the independent constructions required by U23.
