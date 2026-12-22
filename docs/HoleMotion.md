# Quantizing the position of a circular hole

The [classical comparison](GiantCorrections.md) isolated a rising
factorial on the matrix side. Here it arises independently from
integrals over the allowed positions of the hole. The calculation
accounts for the first finite-rank correction and misses the second
one. All powers on this page are squared absolute values of normalized
far-field amplitudes.

## Geometry and quantization choices

Take the centered [two-circle family](ClassicalGiant.md) with
\(s=1/N,\ R=\sqrt{1+s}\). The outer circle has center \(sp/R\)
and radius \(R\). The hole has center \(Rp\) and radius \(\sqrt s\).
Use the oriented sum of boundary forms in
[Maoz and Rychkov, equations (3.20)–(3.24)](https://arxiv.org/pdf/hep-th/0508059#page=19)
with the [same units as the light wave](DropletEdge.md).

* [Normal displacements](../lean/math/FluxTranslations.lean) of the two
  circles under translation give coefficients \(-Ns^2\) and
  \(Ns(1+s)\) multiplying \(dx\wedge dy\), for \(p=x+iy\).
  Their sum is one. Dividing by \(2\eta\) gives \(N\).
* In the [rescaled coordinate](../lean/math/FluxModuli.lean)
  \(z=-\sqrt N p\) the charge is \(N-|z|^2\). Strict containment is
  equivalent to \(|z|<D_N=\sqrt N R(R-\sqrt s)\).
  Every such geometry has the required flux and zero dipole.
* Choose holomorphic polarization with the central state at charge
  \(N\), use area measure, and restrict to nonnegative charges. For
  a radial Hermitian weight \(e^{-K(u)}\), \(u=|p|^2\), the
  curvature equation \((uK')'=N\) and regularity at the origin
  [force](../lean/math/FluxPotential.lean) the weight to be proportional to
  \(e^{-|z|^2}\). The proportionality cancels in normalized readings.
* The rotation generator is \(N-z\partial_z\). Every holomorphic
  [eigenfunction](../lean/math/FluxWaves.lean) at integer charge \(0\le k\le N\)
  is a multiple of \(z^{N-k}\) on the disk. Charges above \(N\)
  have only the zero solution. Different charges are
  [orthogonal](../lean/math/FluxGram.lean). At any probe, phases and scales
  of nonzero eigenfunctions drop out of the
  [normalized power](../lean/math/FluxTransition.lean).

These choices describe a reduced collective coordinate. The proof
does not derive the full quantum gravity measure or remove other
degrees of freedom from the ten-dimensional theory.

## Far-field prediction

Measure the same vacuum-calibrated moment on each geometry. It is a
constant times \(z^q\). In the chosen polarization its only allowed
transition from \(k\ge q\) among the chosen charge states is to \(k-q\).
For \(2\le q\le k\le N\), let \(m=N-k\), and write

\[
 b_{N,j}=\frac{\int_{|z|<D_N}|z|^{2j}e^{-|z|^2}\,d^2z}{\pi j!},
 \qquad F=(1+s)^{q/2}\left(1-(s/(1+s))^{q-1}\right).
\]

The [bulk integral](../lean/math/FluxQuantized.lean) gives

\[
 Q=\frac{F^2}{q}\prod_{j=1}^q\frac{m+j}{N}\,
    \frac{b_{N,m+q}}{b_{N,m}}.
\]

The last ratio [cannot exceed one](../lean/math/FluxConditioning.lean).
For any fixed \(q\) and \(k/N\to a\in(0,1]\), it
[approaches one](../lean/math/FluxConcentration.lean) with error smaller than
every fixed inverse power of \(N\). This statement need not be
uniform as \(a\) tends to zero.

## Comparison with the matrix power

Only the [comparison module](../lean/math/FluxQuantizedTest.lean) uses the
matrix coefficient \(M\). With the [trace coefficient](GiantCorrections.md)
\(c_q=q^2(q-1)(q+1)(q-2)/24-q^2(q-1)+2\mathbf1_{q=2}\),

\[
 \lim N(M-Q)=0,\qquad
 \lim N^2(M-Q)=-\frac{(1-a)^q}{q^2}c_q.
\]

Thus the order-two discrepancy at half charge drops from
\(3/(4N)+o(N^{-1})\) to \(1/(8N^2)+o(N^{-2})\).
For \(k=N-d\) at fixed \(d\), both \(N^q M\) and \(N^q Q\) tend to
\((d+1)\cdots(d+q)/q\). The [finite-rank check](../lean/checks/CheckHoleMotion.lean)
at \(N=k=4,\ q=2\) gives \(0<Q\le1/16<10/123=M\).
A proposed exact bulk description must explain this remaining gap.
