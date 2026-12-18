# Two Virasoro algebras on the AdS₃ cylinder

The boundary conditions are those of the reconstructed vacuum AdS₃
cylinder. [Cylinder descent](../../../math/AdSCylinderData.lean) supplies
two independent, smooth \(2\pi\)-periodic waves \(W_\pm=P\pm Q\). The
[Brown–York limit](../../../math/BrownYork.lean) and the BTZ scale fix
\(T_\pm=LW_\pm/(4G)\) when the integral uses \(dx/(2\pi)\).

[AdSSymmetry](../../../math/AdSSymmetry.lean) computes the Lie derivative
of the bulk metric. Each wave changes by
\(XW'+2X'W-X'''/2\) with its own boundary generator. The normalized
coefficient of \(-X'''\) is \(L/(8G)=c/12\). The Hamiltonian convention
is that the charge generates this boundary diffeomorphism, with
\(\{Q_m,Q_n\}=\delta_n Q_m\).

[CylinderModes](../../../math/CylinderModes.lean) proves that the
one-form \(\int e^{imx}\delta T\,dx/(2\pi)\) is the Fréchet derivative
of \(Q_m=\int e^{imx}T\,dx/(2\pi)\) in the uniform norm.
[AdSCharges](../../../math/AdSCharges.lean) applies that derivative to
the geometric variation. Opposite sectors commute. In each sector,
periodicity cancels the integrated derivative and Fourier orthogonality
isolates the central term,
\[
 i\{Q_m,Q_n\}=(m-n)Q_{m+n}+\frac{c}{12}m^3\delta_{m+n,0},
 \qquad c=\frac{3L}{2G}.
\]
[Virasoro](../../../math/Virasoro.lean) also checks antisymmetry and Jacobi.
Matching the [global hyperboloid](../../../math/AdSConstantStress.lean)
sets both waves to \(-1/4\), so the vacuum modes are
\(-c\delta_{m,0}/24\). Adding \(c/24\) to each zero mode gives the
central polynomial \(m^3-m\).
