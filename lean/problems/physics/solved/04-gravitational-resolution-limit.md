# Spherical Gaussian probes and trapped spheres

**Model.** On an ingoing spherical slice use the metric
\(-(1-2m(r)/r)\,dv^2+2\,dv\,dr+r^2d\Omega^2\).
Deposit the mean energy \(E\) of a massless packet according to its
normalized position density, so \(m(r)=GE F(r/s)/c^4\).
This specifies the mass aspect on the slice. It is a choice of model
for backreaction and makes no prediction of a universal minimum length.

**Widths.** The amplitude is proportional to \(\exp(-|x|^2/(2s^2))\).
[Fourier transformation and radial integration](../../../math/GaussianRadii.lean)
give the same normalized density \(w(t)=4t^2 e^{-t^2}/\sqrt\pi\) for
\(r/s\) and \(s|p|/\hbar\). Write \(F(x)=\int_0^xw(t)\,dt\).
The first two moments are \(2/\sqrt\pi\) and \(3/2\). With \(v=3/2-4/\pi\)
the radial spread is \(s\sqrt v\), the mean energy is
\(2\hbar c/(s\sqrt\pi)\), and any resolution \(R\ge\Delta r\) obeys
\(\Delta E\,R\ge v\hbar c\), with equality at \(R=\Delta r\).

**Sharp threshold.** The [two null expansions](../../../math/GaussianCollapse.lean)
are \(-2/r\) and \((1-2m(r)/r)/r\).
[Maximizing \(F(x)/x\)](../../../math/GaussianCompactness.lean) gives the
unique positive root \(u\in(1,3)\) of \(u w(u)=F(u)\). Indeed the derivative
of \(x w(x)-F(x)\) is \(2w(x)(1-x^2)\), and the difference is negative at
3. The maximum is \(w(u)\). A strictly trapped sphere exists exactly when
\[
 s^2 < \frac{16 u^2 e^{-u^2}}{\pi}\frac{G\hbar}{c^3}.
\]
At equality \(r=su\) is marginal. In the absence of trapping the squared
radial spread is at least \(v\) times the right side.
