# From the oscillator vacuum to the disk geometry

[U23](../todo.txt#L197) remains open. This calculation starts with the
filled vacuum of the [finite-rank oscillator dictionary](OscillatorDictionary.md)
and applies the classical metric prescription of
[Lin, Lunin and Maldacena](https://arxiv.org/abs/hep-th/0409174),
equations (2.5)–(2.8) and (2.12)–(2.27). The result is a limit of
quadratic forms along paths. The only input from the supergravity
construction here is the choice of formulas. In particular the disk
profile, its integrals and the target metric are calculated separately.

The main result is [Path.vacuum_product](../lean/math/VacuumGeometry.lean).
The [regression check](../lean/checks/CheckDroplet.lean) includes a fixed-radius
clock, the rank-one error and the rim of the disk.

## Measurements at finite rank

For polynomials \(p,q\) in the \(N\) fermionic coordinates put

\[
 R_{p,q}(z)=e^{-|z|^2}\sum_i
 \langle p|_{x_i=z},q|_{x_i=z}\rangle_{\rm Fock}.
\]

This is a one-body Husimi symbol. See the discussion of phase-space
densities in [Balasubramanian et al.](https://arxiv.org/abs/0705.4431).
The [Gaussian integrals](../lean/math/PlaneGaussian.lean) give the
[coordinate identity](../lean/math/FockSlice.lean) and the
[mixed moments](../lean/math/HusimiMoments.lean). The normalization is \(d^2z/\pi\).

* For the fermion states associated to words \(l,r\), the zeroth moment
  equals \(N\langle l,r\rangle\) on the matrix side. Inserting \(z^k\)
  or \(\bar z^k\), \(2\le k\le N\), gives the [matrix elements of
  creation or lowering](../lean/math/HusimiBulk.lean). The power sums in the
  integral are ordinary powers. The [scalar-direction derivative](../lean/math/TraceHusimi.lean)
  removes the center correction between relative states.
* For a normalized alternating polynomial, \(0\le R_{p,p}\le1\).
  [Truncated kernels](../lean/math/SliceKernel.lean) lift the coordinate evaluations
  to mutually orthogonal vectors by [exclusion](../lean/math/HusimiExclusion.lean).
  If \(N>0\), the set where the density lies strictly between zero and
  one has [positive area](../lean/math/HusimiGray.lean). Thus these finite-rank
  data fail the binary boundary condition used for regular classical
  droplets. Off-diagonal symbols are complex and used only linearly.

## The vacuum and the edge

For the normalized Slater determinant with levels \(0,\ldots,N-1\),
[Cramer's rule](../lean/math/SeaProfile.lean) gives the density directly.
In coordinates \(x=z/\sqrt{N}\), with \(t=|x|^2\), it is

\[
 u_N(x)=e^{-Nt}\sum_{k=0}^{N-1}\frac{(Nt)^k}{k!}.
\]

Its total integral is \(\pi\). For \(t\ne1\), the error relative to
\(D=\mathbf1_{\{|x|<1\}}\) is [at most](../lean/math/FermiEdge.lean)
\((t e^{1-t})^N\). The [radial primitive](../lean/math/EdgeIntegral.lean)
and [disk integration](../lean/math/PolarDisk.lean) give the [exact absolute error](../lean/math/VacuumDisk.lean)

\[
 \int_{\mathbb C}|u_N-D|\,d^2x =
 2\pi e^{-N}\frac{N^N}{N!},\qquad
 \sqrt{2N}\int_{\mathbb C}|u_N-D|\,d^2x \longrightarrow 2\sqrt\pi.
\]

Each side of the circle contributes half. The finite-rank bound and
leading constant use Mathlib's Stirling theorems.

## The positive-height fields

For real \(f\), planar velocity \(v\in\mathbb C\), and \(y>0\) put

\[
 U_f(x,y)=\frac1\pi\int\frac{y^2 f(z)}{(|z-x|^2+y^2)^2}\,d^2z,\qquad
 W_f(x,y)=\frac1\pi\int\frac{(x-z) f(z)}{(|z-x|^2+y^2)^2}\,d^2z,\qquad
 V_f(v)=\operatorname{Im}(\overline{W_f}v).
\]

Write \(Z=1/2-U_f\). For every integrable real \(f\),
[the coupled system](../lean/math/LLMEquations.lean) holds with \(\epsilon_{12}=1\),

\[
 (\Delta_x+\partial_y^2-y^{-1}\partial_y)Z=0,\qquad
 y\partial_yV_i=\epsilon_{ij}\partial_jZ,\qquad
 y(\partial_1V_2-\partial_2V_1)=\partial_y Z.
\]

The proof checks [differentiation under the integral](../lean/math/DropletIntegral.lean)
and [the two real components](../lean/math/LLMForm.lean). The scalar also
works for complex transition data. For bounded continuous data the
[boundary limit](../lean/math/DropletKernel.lean) recovers the input at every point.
For the disk the vertical limit is [one-half on the circle](../lean/math/DiskBoundary.lean)
and agrees with \(D\) elsewhere. Values directly at \(y=0\) are never
substituted for this limit.

The errors of \(U_{u_N}\) and \(W_{u_N}\) are at most the above absolute
error divided by \(\pi y^2\) and \(\pi y^3\), respectively. The
[scalar](../lean/math/BulkLimit.lean) and [one-form](../lean/math/ConnectionLimit.lean)
converge uniformly on every \(y\ge\varepsilon>0\).

## The metric calculation

Choose [coordinates](../lean/math/DiskChart.lean) \(A,B>0\) with
\(y^2=AB\), \(|x|^2=(1-A)(1+B)\). A [disk automorphism](../lean/math/DiskMobius.lean)
centered at \(x/(1+B)\) makes the transformed kernel radial.
[Direct integration](../lean/math/DiskPotential.lean) gives \(U_D=A/(A+B)\).
The [holomorphic mean value property](../lean/math/DiskMean.lean) then gives
the [one-form](../lean/math/DiskConnection.lean) \(V_D=(1-A)d\phi/(A+B)\).
Our orientation takes the disk angle \(\phi=\psi+t\).

Use the [metric prescription](../lean/math/LLMMetric.lean) with
\(e^G=\sqrt{(1-U_f)/U_f}\) and \(H=2y\cosh G\),

\[
 ds_f^2=-H(dt+V_f)^2+
 H^{-1}(|dx|^2+dy^2)+ye^Gd\Omega_3^2+ye^{-G}d\widetilde\Omega_3^2.
\]

For every \(N>0\) the occupation \(U_{u_N}\) is
[strictly interior](../lean/math/LLMInterior.lean). Substitute
\(y=\sinh\rho\sin\theta\), \(x=e^{i(\psi+t)}\cosh\rho\cos\theta\).
The [derivative calculation](../lean/math/LLMCoordinates.lean) and
[cancellation of the mixed term](../lean/math/LLMGlobal.lean) yield

\[
 ds_{u_N}^2\longrightarrow
 -\cosh^2\rho\,dt^2 + d\rho^2 + \sinh^2\rho\,d\Omega_3^2
 + d\theta^2 + \cos^2\theta\,d\psi^2 + \sin^2\theta\,d\widetilde\Omega_3^2.
\]

This holds on each differentiable path at a point with \(\rho>0\)
and \(\sin\theta>0\). The [independent comparison](../lean/math/ProductQuadric.lean)
uses the existing [universal time cover](../lean/math/AdSGlobalTime.lean) in
signature \((2,4)\) and the Euclidean unit sphere in six dimensions.
No exchange of the boundary and large-rank limits is required.

The metric prescription is an input. This proof does not construct
the quantum type IIB theory, prove that this matrix oscillator is a
sector of the interacting gauge theory, or establish a unitary
equivalence of those physical theories at finite rank.
