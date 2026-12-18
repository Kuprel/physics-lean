# KMS states and the switched Unruh detector

### Gibbs and KMS

Work in an energy eigenbasis with repeated energies allowed. Use
\(\hbar=1\) and the dimensionless strip coordinate \(z\), so physical
complex time is \(-i\beta z\). Fix \(\beta>0\). For any two matrices the
finite exponential sum for the trace correlator is holomorphic and
bounded on \(0\le\Re z\le1\). By [strip uniqueness](../../../math/ModularStrip.lean)
the continuation required by KMS is this sum. Pairing the opposite-edge
identity with arbitrary matrices gives
\(\rho\,\alpha_{-i\beta}(X)=X\rho\). Matrix units kill all off-diagonal
entries and give \(\rho_{ii}e^{\beta(E_i-E_j)}=\rho_{jj}\).
Normalization fixes the diagonal. Conversely the
[finite Gibbs identity](../../../math/Thermal.lean) gives the other edge.
The [equivalence](../../../math/KMSFinite.lean) holds for every trace-one
matrix, including faithful states.

For each pair of local observables let the strip functions have a common
bound and both time orderings converge pointwise to continuous functions.
[Average over a short real-time window](../../../math/KMSSmoothing.lean).
Dominated convergence now gives convergence uniform on compact intervals.
[Divide by \(1+z\)](../../../math/KMSLimit.lean) to control the tails on
both edges, use the three-lines theorem and restore the factor. The
limiting strip has the same bound. Repeating the argument as the window
shrinks proves [persistence](../../../math/KMSPersistence.lean).

### Accelerated detector

Use the leading stationary transition response of a pointlike two-level
detector linearly coupled to the four-dimensional free massless scalar
in Minkowski vacuum. There is a common nonzero coupling and matrix element.
Switch with \(\chi(\tau/T)\) for a fixed nonzero real Schwartz function,
including smooth compactly supported functions.

The [vacuum boundary values](../../../math/KMSBoundary.lean) supply the two
ordered Planck weights. With \(b=2\pi c/a\), the positive light-cone
quadrant has energy density \(w\,dw\) for \(w>0\) by a
[measure-preserving shear](../../../math/DetectorSpectrum.lean).
The [mode integrals](../../../math/DetectorModes.lean) therefore give the
signed-gap spectrum \(F(w)=w/(e^{bw}-1)\), up to a common normalization.
Inertial motion instead gives \(\max(-w,0)\).

In the [switched response](../../../math/SwitchedDetector.lean), Fourier
scaling changes the rate to
\(\int |\widehat\chi(u)|^2 F(\omega-2\pi u/T)\,du\).
The spectrum grows at most linearly. Dominated convergence and Plancherel
give \(F(\omega)\int|\chi|^2\). The switching factor cancels and the
[existing transition rates](../../../math/HorizonReadings.lean) give
\[
  \lim_{T\to\infty}\frac{R_T(E/\hbar)}{R_T(-E/\hbar)}
    = e^{-2\pi c E/(\hbar a)} .
\]
The [same limit theorem](../../../math/UnruhDetector.lean) gives zero
inertial excitation for \(E>0\).
