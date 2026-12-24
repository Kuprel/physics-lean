# Emission between projected spherical giants

Take a charge \(k\) [projected column](SingleGiant.md), another
of charge \(k-q\), and the full light trace
\(T_q=\mathrm{tr}((Z-\mathrm{tr}(Z)I/N)^q)\), where \(2\le q\le k\le N\).
Write \(B_k\) for the sum of centered principal minors and \(P_{N,k}\)
for its retained norm fraction. The [normalized coefficient](../lean/math/D3Strength.lean) is

\[
 C_{N,k,q}=\frac{\langle T_q B_{k-q},B_k\rangle}
 {\|B_{k-q}\|\|B_k\|\|T_q\|}.
\]

The coefficient is defined as zero when \(k-q=1\), where the final
state vanishes. This is its [only zero](../lean/math/D3SelectionRule.lean)
in the stated range. Charge zero gives the vacuum.

## An exact oscillator calculation

In the [one-hole expression](../lean/math/D3LowerColumn.lean), lowering by
\(q\) moves the hole up \(q\) levels. A move by zero counts all \(N\)
levels. Put \(R_{N,k,q}=(N-k+q)!/(N-k)!\). The
[centered combination](../lean/math/D3Emission.lean) multiplies the usual
signed amplitude by

\[
 d_{N,q}=(1+1/N)\left[(1+1/N)^{q-1}-N^{1-q}\right].
\]

Both the centered jump and its adjoint preserve the constraint.
This proves [commutation with projection](../lean/math/D3ColumnStep.lean).
Annihilation takes \(B_k\) to
\((-1)^{q-1}d_{N,q}R_{N,k,q}B_{k-q}\) in the brane representation.
Passing to the [matrix pairing](../lean/math/D3ThreePoint.lean) gives

\[
 \langle T_q B_{k-q},B_k\rangle =
 (-1)^{q-1}d_{N,q} P_{N,k-q}\frac{N!}{(N-k)!}.
\]

For the light norm, start with the [uncentered trace](../lean/math/D3LightNorm.lean).
For \(s>0\) let \(U_s=\sum_{j=N-s}^{N-1}(j+s)!/j!\) and let \(U_0=N^2\).
Differentiating simultaneous translations and applying the [finite
subtraction formula](../lean/math/D3LightCenter.lean) gives

\[
 L_{N,q}=\|T_q\|^2=\sum_{j=0}^q
 \frac{(-1)^j}{j! N^j}\left(\frac{q!}{(q-j)!}\right)^2 U_{q-j}.
\]

In particular \(C_{N,k,q}\) is \((-1)^{q-1}\) times the square root of

\[
 d_{N,q}^2 \frac{R_{N,k,q}}{L_{N,q}}
 \frac{P_{N,k-q}}{P_{N,k}} .
\]

The [rank-four check](../lean/checks/CheckEmission.lean) for \(k=4,q=2\)
gives \(-75/4\) before normalization and \(10/123\) for the squared
normalized coefficient.

## A comparison with a bulk mode

Keep \(q\ge2\) fixed and send \(k,N\) to infinity with \(k/N\to a\).
The [bounds from two projections](../lean/math/D3LightBounds.lean) imply
\(L_{N,q}/N^q\to q\). The two column weights have the
[same nonzero limit](../lean/math/D3LightScaling.lean). Therefore
[the coefficient tends to](../lean/math/D3ExtremalLimit.lean)

\[
 (-1)^{q-1}\sqrt{(1-a)^q/q}.
\]

This recovers the sphere-giant expression in
[Bissi et al., eq. (25)](https://arxiv.org/pdf/1103.4079#page=7)
from the traceless oscillator, with both finite-rank corrections
kept through the calculation. At maximal charge the coefficient is
nonzero for every \(N\ge q+2\) and tends to zero.

Independently, a [rotating brane](SphericalGiant.md) at wrapped radius
\(r\) has charge density \(a=r^2\). Evaluating the
[linearized scalar](ScalarModes.md) on its orbit cancels the time
dependence. At zero initial phase the [mode value](../lean/math/D3ModeValue.lean)
is \((1-a)^{q/2}\), using the explicit separated solution at the
coordinate endpoint. The matrix limit is the signed
[mode value divided by \(\sqrt q\)](../lean/math/D3ProbeLimit.lean).
With the [quadratic action normalization](../lean/physics/ChiralNormalization.lean)
this factor becomes \(4N/(q+1)\) times the value of the normalized mode.
The comparison does not derive an interaction vertex, its boundary terms,
or an extension to the full type IIB theory.
