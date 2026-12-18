# Free scalar modes and boundary data in AdS

Write \(\mu=m^2L^2\) for the signed mass parameter, \(d\) for the boundary
dimension, and \(\nu=\sqrt{d^2/4+\mu}\).

## Indicial equation and the source

[AdSScalar](../../../math/AdSScalar.lean) contracts the Poincaré metric
and scalar Hessian. The leading radial power obeys
\(\Delta(\Delta-d)=\mu\). The two roots \(d/2\pm\nu\) are real precisely
when \(\mu\ge -d^2/4\). This also applies to regular leading profiles
under the tangential and radial derivative limits stated there.

Take the upper root with \(\nu>0\), and put \(\alpha=d-\Delta\).
Use the semiclassical Dirichlet prescription \(W[J]=\log Z[J]=-S_{\rm ren}[J]\)
and a symmetric linear free response \(R\). These are the physical
dictionary and reciprocity inputs. Use unit bulk normalization. After
local subtractions take the boundary expansion
\(\phi=z^\alpha J+z^\Delta v(z)\) where \(v\to RJ\) and \(zv'\to0\)
in the real boundary pairing space. The proof does not construct the
dual QFT or solve the interior boundary value problem for \(R\).
See [Klebanov and Witten, section 2](https://arxiv.org/pdf/hep-th/9905104#page=7).

[AdSFlux](../../../math/AdSFlux.lean) computes the subtracted normal
derivative and takes the cutoff limit. [AdSSource](../../../math/AdSSource.lean)
then differentiates the quadratic form.

\[
 S_{\rm ren}=\lim_{z\downarrow0}-\tfrac12 z^{-d}
 \langle\phi,(z\partial_z-\alpha)\phi\rangle
 =-\tfrac{2\Delta-d}{2}\langle J,RJ\rangle,\qquad
 D_K W[J]=(2\Delta-d)\langle K,RJ\rangle .
\]

Thus \(J=\lim z^{-\alpha}\phi\) sources the response. Under active
dilation by \(r>0\), the leading coefficient has factor \(r^{\Delta-d}\)
and the response \(r^{-\Delta}\), both evaluated at \(x/r\).
The integral pairing is unchanged by the Jacobian \(r^d\).
At the double root the second solution contains a logarithm.
[AdSLog](../../../math/AdSLog.lean) uses \(z^{d/2}(V-J\log z)\),
extracts the log source and varies the action with the inverse-log
counterterm. Rescaling shifts \(V\) by \(J\log r\) before the common
scaling. The two distinct power formula does not apply there.

## Global modes and stability

For the global metric \(L^2\sec^2\rho(-dt^2+d\rho^2+\sin^2\rho\,d\Omega^2)\),
use angular eigenvalue \(\ell(\ell+d-2)\) and radial measure
\(\tan^{d-1}\rho\,d\rho\). [AdSGlobal](../../../math/AdSGlobal.lean)
changes both the separated wave operator and the measure to
\(x=\cos^2\rho\). Put \(a=\ell+d/2,\ b=1+\Delta-d/2\), and factor out
\(g=x^{\Delta/2}(1-x)^{\ell/2}\).
[AdSRadial](../../../math/AdSRadial.lean) cancels both poles, leaving
\[
 Ju=-4x(1-x)u''-4[b-(a+b)x]u'+(a+b-1)^2u .
\]
[AdSJacobi](../../../math/AdSJacobi.lean) constructs the polynomials
\(P_n\) by a finite recurrence, proves \(P_n(0)=1\), and telescopes
the differential equation. The modes are \(g P_n\), with squared
frequencies \((2n+\ell+\Delta)^2\) in global time.

The conjugated weight is \(w=x^{b-1}(1-x)^{a-1}\), up to the common
factor \(1/2\). For \(a>0\), [AdSNorm](../../../math/AdSNorm.lean)
proves integrability exactly when \(b>0\), including necessity at
the endpoint. Both distinct branches are available precisely for
\(0<\nu^2<1\). For a pure falloff, including the log-free BF case,
[AdSGreen](../../../math/AdSGreen.lean) proves the boundary term vanishes
and the spatial form is
\[
 \int_0^1 w\big(4x(1-x)|u'|^2+(\ell+\Delta)^2|u|^2\big)\,dx .
\]
This is the energy with the boundary subtraction appropriate to the
chosen falloff. [AdSMoments](../../../math/AdSMoments.lean) and
[AdSBasis](../../../math/AdSBasis.lean) prove completeness using the
nonzero leading coefficients and Fourier uniqueness. In these
coordinates [AdSStability](../../../math/AdSStability.lean) proves that
the maximal diagonal realization is positive and self-adjoint and
extends the differential expression on regular profiles. Each oscillator
energy is constant, hence their sum is nonnegative and conserved for all
finite-energy data, including sums over angular sectors.

**Boundary qualification.** Vanishing skew flux alone is insufficient
for positivity. [AdSRobin](../../../math/AdSRobin.lean) proves a
counterexample with \(d=3,\ell=0,\mu=-2>-9/4\). Set \(u=\tan\rho\,f\).
The spatial expression becomes \(-u''\). The reflecting conditions
\(u(0)=0,\ u'(\pi/2)=\coth(\pi/2)u(\pi/2)\) allow \(u=\sinh\rho\)
with eigenvalue \(-1\), finite norm and time factor \(e^t\). The physical
radial profile has center limit one. See also the classification in
[Ishibashi and Wald](https://arxiv.org/pdf/hep-th/0402184#page=35).

## Smearing

For a supplied orthonormal angular family \(Y_j\), let
\(B_{jn}(s)=e^{-i\omega_{jn}\pi s}Y_j\) for \(0<s<1\). Within each
angular sector frequencies differ by even integers. [AdSBoundaryModes](../../../math/AdSBoundaryModes.lean)
proves orthonormality in boundary time \(dt/\pi=ds\) and the individual
boundary limits. At a given bulk point let
\(v_{jn}=g P_n e^{-i\omega_{jn} t}Y_j(\Omega)\).
[AdSSmearing](../../../math/AdSSmearing.lean) constructs the finite
kernel vector \(K_S=\sum_{i\in S}\overline{v_i}B_i\). For boundary
data \(f=\sum_i c_i B_i\), its pairing equals \(\sum_{i\in S}v_i c_i\).
Passing to any converging exhaustion gives the bulk field. If \(v\)
is square summable the kernels also converge in the boundary Hilbert
space. No pointwise convergence outside this domain is asserted.
Use the positive-frequency data and add the conjugate for a real
classical field. Compare the [global mode construction of Hamilton et al.](https://arxiv.org/pdf/hep-th/0606141#page=5).
