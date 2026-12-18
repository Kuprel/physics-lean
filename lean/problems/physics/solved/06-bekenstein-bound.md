# Wedge entropy and the size–energy bound

For a standard vacuum vector \(\Omega\) let \(M\) be the complementary
algebra and \(M'\) the wedge. Use a unit vector \(\psi\) and assume that the
relative modular logarithm is integrable in its spectral law.
[Araki.logarithm](../../../math/ArakiEntropy.lean) identifies the relative
entropy on \(M'\) with the integral of graph projection deficits.
In the orthogonal complement of the scaled graph the identity gives
\((\psi,-\sqrt r\,\Omega)\). Its squared norm is \(1+r\) and its inner
product with \((\psi,0)\) is one. The [projection inequality](../../../math/NullResolventGraph.lean)
makes each deficit nonnegative, so \(D(\psi\Vert\Omega)\ge 0\).

The continuum vacuum subtraction is
\(\Delta S=\Delta K-D(\psi\Vert\Omega)\), with finite boost reading \(\Delta K\).
Hence \(\Delta S\le\Delta K\). This definition agrees with the
[finite-cutoff entropy difference](../../../math/NullSlab.lean) whenever
the modular and relative readings converge, as proved in
[WedgeEntropy.regulators](../../../math/WedgeEntropy.lean).

For the wedge vacuum use the boost modular Hamiltonian
\(\Delta K=(2\pi/\hbar c)\int d(x)\rho(x)\,dx\), where \(d\) is proper
distance from the edge and \(\rho\) is the energy density above vacuum.
The [scalar vacuum calculation](../../../math/BisognanoWichmann.lean)
fixes the boost parameter. In a general theory the boost identification
is a physical input. For integrable \(\rho\ge0\) supported where
\(0\le d\le R\), the first moment exists and is at most \(R E\).
Thus \(\Delta S\le 2\pi R E/(\hbar c)\) in nats. Only this last step
uses the sign restriction.
