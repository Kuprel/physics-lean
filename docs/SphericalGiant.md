# What the flux bound explains

In a spherical D3 probe model, flux \(N\) implies the one-brane
spectrum \(0,1,\ldots,N\), with one wave at each charge. The
[separated scalar family](ScalarModes.md) independently gives one
saturated wave at each \(k\ge2\). Their intersection is exactly the
set of charges of the nonzero [projected matrix traces](SingleTrace.md).

## Classical calculation

Use the unit-radius [product of quadrics](../lean/math/ProductQuadric.lean).
At the AdS center wrap the internal three-sphere at \(r=\sin\theta\)
and let \(v=\dot\theta,\ w=\dot\psi\). The D3 probe action, tension
times the volume of the unit three-sphere equal to \(N\), and the
sphere flux are physical inputs. Compare [McGreevy, Susskind and
Toumbas, equations (3.36)–(3.42)](https://arxiv.org/abs/hep-th/0003075)
and [Grisaru, Myers and Tafjord, equations (14)–(20)](https://arxiv.org/abs/hep-th/0008015).
The [induced volume and flux integral](../lean/math/D3Geometry.lean) give
\[
 A=1-v^2-(1-r^2)w^2,\qquad
 L=N(-r^3\sqrt A+r^4 w).
\]
The [momenta and Legendre transform](../lean/math/D3Hamiltonian.lean) give
\(E=Nr^3/\sqrt A,\ p_\theta=Ev,\ J=E(1-r^2)w+Nr^4\).
For \(A>0\), \(0<r\le1\), \(N>0\), the [exact gap](../lean/math/D3Bound.lean) is
\[
 2(E-J)= E\big[v^2+(1-r^2)(w-1)^2+(\sqrt A-r)^2\big].
\]
Hence \(E=J\) requires \(v=0\) and \(w=1\) unless the circle has
collapsed at \(r=1\). On this branch \(J=Nr^2\). Expanded solutions
exist precisely at \(0<J\le N\). This excludes the degenerate
pointlike probe and leaves arbitrary nonsaturating trajectories
outside the charge bound.

For \(\theta\mapsto\theta+s f(t)\) and
\(\psi\mapsto\psi+s g(t)\) about the circular orbit, the derivative
of the [integrated action](../lean/math/D3Variation.lean) on \([a,b]\) at
\(s=0\) is \(J[g(b)-g(a)]\). The proof
[differentiates under the integral](../lean/math/LocalVariation.lean) for
\(C^1\) profiles. Thus the orbit is stationary under fixed endpoint
variations in this ansatz.

## Projective quantization

As in [Biswas et al., sections 5–6](https://arxiv.org/abs/hep-th/0606087),
use the projective completion and a holomorphic polarization. For
\(u=|z|^2\) take \(r^2=u/(1+u)\). The [moment map](../lean/math/D3Phase.lean)
and symplectic density are \(J=Nu/(1+u)\) and \(J'=N/(1+u)^2\)
in \(du\,d\psi\). The area is \(2\pi N\). The potential \(K=N\log(1+u)\)
has \(u K'=J\).

* Equip the two charts with the fiber metric \(e^{-K}\). Allow
  **any** holomorphic transition that preserves it. With real
  coefficient \(a\) in place of \(N\), its [lift](../lean/math/D3Lift.lean)
  to the logarithm plane has the form \(T(e^z)=T(1)e^{az}\),
  \(|T(1)|=1\). Periodicity forces \(a\) integral.
* For nonnegative integer \(N\), the gluing rule up to a constant
  phase is \(g(w)=w^N f(1/w)\). Requiring both expressions to be
  entire [forces](../lean/math/ProjectiveSection.lean) degree at most \(N\)
  and [admits every such polynomial](../lean/math/D3Sections.lean).
  The [charge calculation](../lean/math/D3Harmonics.lean) uses the angular
  rotation of the wave function.
* In the [normalized area measure](../lean/math/D3Measure.lean), \(r^2\)
  is uniform. Normalize the constant wave to one. The
  [integrated Hermitian form](../lean/math/D3Gram.lean) is diagonal in the
  monomials, with squared norms \(1/\binom Nk\). The
  [orthonormal frame](../lean/math/D3Frame.lean) yields the
  [evaluation kernel](../lean/math/D3Coherent.lean)
  \((1+\overline w z)^N\). In the corresponding coherent state the
  expectation of \(z\,\partial_z\) equals the classical \(J\).

## What follows for U23

[Intersection of the spectra](../lean/math/D3Bridge.lean) gives \(2\le k\le N\).
Requiring the brane test on **each** occupied saturated scalar mode
gives precisely the capped scalar sector, hence a unitary to the
traceless matrix oscillator matching the vacuum and time. Requiring
both tests is an extra physical choice. In particular, the brane
quantization by itself retains charge one.

The proof does not identify a single brane wave with a specific
microscopic boundary operator or impose an upper bound on total
charge. It uses a collective coordinate with worldvolume fluctuations
and backreaction omitted. The full interacting construction in
[U23](../todo.txt) remains open. See the [checks](../lean/checks/CheckD3.lean).
