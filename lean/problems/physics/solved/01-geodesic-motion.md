# Redshift and distance duality

[The null geodesic equation](../../../math/PhotonFluid.lean) in cosmic time
gives \(d(a\omega)/d\lambda=0\), so a comoving observer sees
\(1+z=\omega_e/\omega_o=a_o/a_e\). The spatial metric can have any of the
three Robertson–Walker curvatures.

For comoving endpoints on a fixed light path, conformal time satisfies
\(\eta(t_o)-\eta(t_e)=\chi\) with \(\eta'=1/a\).
[Differentiation](../../../math/DistanceDuality.lean) gives
\(dt_o/dt_e=a_o/a_e\). This supplies the arrival rate independently of
the redshift of each quantum.

Let \(R=|S_k(\chi)|>0\) be the transverse comoving radius from the
angular part of the metric. Away from a caustic a transverse angle
\(d\theta\) corresponds to proper size \(a_eR\,d\theta\), and the receiving
sphere has area \(4\pi(a_oR)^2\). For isotropic luminosity
\(L=N\hbar\omega_e\), photon conservation with transparent propagation gives
\(F=N\hbar\omega_o/(4\pi(a_oR)^2\,dt_o/dt_e)\).
Taking the positive square root of \(L/(4\pi F)\) yields
\(D_L=(1+z)^2D_A\). The theorem **DistanceDuality.distances** uses both
endpoint derivatives and the same geodesic for the two observables.
