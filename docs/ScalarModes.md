# Linearized scalar modes and finite rank

The [disk vacuum](../lean/math/LLMGlobal.lean) has the global
\(\mathrm{AdS}_5\times S^5\) line element of unit radii. Which modes
of this geometry give the [tower](TraceSpectrum.md), and can the
free theory give the finite-rank cutoff?

## What enters the calculation

We start with the two linearized scalar equations for the internal
metric trace \(H\) and four-form coefficient \(B\) after imposing the
linear constraints. In the conventions of
[Lee, Minwalla, Rangamani and Seiberg, §3.3](https://arxiv.org/abs/hep-th/9806074)
these are
\[
 \Box_{10}B-\tfrac45 H=0,\qquad
 (\Box_{10}-32)H+80\Delta_{S^5}B=0.
\]
We take these equations and the restriction \(k\ge2\) as physical
inputs. We choose the positive-frequency Jacobi family without
logarithmic boundary terms. We use free bosonic quantization with
one mode per separated label. Neither the quantization prescription
nor the reduction from the full type IIB equations is proved here.

## From the metric to the modes

In \(x=\operatorname{sech}^2\rho,\ y=\cos^2\theta\), the [coordinate
change](../lean/math/ProductChart.lean) gives
\[
 -\frac{dt^2}{x}+\frac{dx^2}{4x^2(1-x)}
 +\frac{1-x}{x}d\Omega_3^2+\frac{dy^2}{4y(1-y)}
 +y\,d\psi^2+(1-y)d\widetilde\Omega_3^2.
\]
The volume density relative to the two unit three-spheres is
\((1-x)(1-y)/(4x^3)\). The [differential operators](../lean/math/MetricOperators.lean)
use this density. On the open chart the [explicit angular
functions](../lean/math/ProductHarmonics.lean) have eigenvalues
\(-l(l+2)\) and \(-k(k+4)\). At fixed angular labels the
[latitude modes](../lean/math/LatitudeBasis.lean) are complete after absorbing
the square root of the volume weight.

[Diagonalization](../lean/physics/ScalarMixing.lean) gives precisely two squared
masses. [Normalizability](../lean/math/ScalarBranches.lean) within the chosen
family fixes the falloff exponent.

| Field | Squared mass | \(\Delta\) | \(B\) | \(H\) |
| --- | --- | --- | --- | --- |
| \(s\) | \(k(k-4)\) | \(k\) | \(-s\) | \(10ks\) |
| \(t\) | \((k+4)(k+8)\) | \(k+8\) | \(t\) | \(10(k+4)t\) |

The \(k=2\) light field saturates the Breitenlohner–Freedman bound.
The [solutions](../lean/physics/CoupledWaves.lean) are functions of all ten
coordinates. Lean verifies both equations by differentiating them
and [exhibits a point](../lean/math/NonzeroWaves.lean) where both fields are
nonzero. The PDE claims concern the interior chart.

## What finite rank changes

The [time and angle translations](../lean/math/ModeClocks.lean) read off
\(E=\Delta+l+2r\) and signed circle charge \(J\), where \(r\)
is the AdS radial index. There is [one label](../lean/math/SaturatedModes.lean)
with \(E=J=p\) at every integer \(p\ge2\). It is the light branch
with \(k=p\), no radial excitation and both three-sphere degrees zero.

On the [occupation Hilbert space](../lean/math/ModeQuantization.lean) the
[generator of simultaneous translation and rotation](../lean/math/ProtectedGenerator.lean)
is nonnegative. Its kernel consists exactly of states supported on
occupations of these labels. The result includes infinite superpositions.

* [Without a cutoff](../lean/math/ScalarTower.lean) the multiplicities agree
  with the traceless matrix oscillator through energy \(N\). At
  \(N+1\) there is one surplus state. For every linear isometry into
  the matrix space some unit state at this energy incurs a time
  evolution error of \(\sqrt{2}\) in the first period.
* With the [extra restriction](../lean/math/ScalarCutoff.lean) \(k\le N\)
  on each occupied mode, a unitary matches time, the vacuum and
  normalized single particles. The [transition source theorem](../lean/math/ScalarDictionary.lean)
  covers independent smooth compact time currents for matrix units
  among these states.

## Interior two-point function

The [saturated waves](../lean/math/ChiralProfile.lean) have the form \(z^k\)
with \(z=\operatorname{sech}\rho\cos\theta\exp(i(\psi-t))\).
The [Klein–Gordon current](../lean/math/WaveCurrent.lean) integrated over
\(x,y\) and averaged over \(\psi\) gives
\(1/[2(k-1)(k+1)(k+2)]\). [Different charges](../lean/math/ChiralIntegrals.lean)
are orthogonal. The other angular factors give \((2\pi)^5/4\).
With the [coupling and kinetic factor](../lean/physics/ChiralNormalization.lean)
from [equations (3.16) and (3.23)](https://arxiv.org/abs/hep-th/9806074)
the squared norm is \(16N^2 k/(k+1)^2\). The spherical harmonic norm
is already included in the integral.

For two interior points let \(u=\overline z w\). The [inner
product](../lean/math/ChiralPacket.lean) of the normalized-mode evaluation
vectors has the [closed form](../lean/math/ChiralKernel.lean)
\[
 K_N(u)=\frac1{16N^2}
 \left[\frac{u}{(1-u)^2}+\frac{2u}{1-u}
              -\log(1-u)-4u\right].
\]
[Projection](../lean/math/CappedPacket.lean) onto the capped sector keeps
exactly the terms through \(k=N\). Use the same coefficients on
the normalized [single traces](SingleTrace.md). Their packet inner
product, multiplied by \(N^2\), [converges](../lean/math/ChiralTraceLimit.lean)
to \(K_1(u)\). The weights come from the bulk convention. This
does not identify a microscopic boundary operator at matched couplings.

The obstruction applies to this free construction. [U23](../todo.txt)
asks about interacting theories. See the [regression checks](../lean/checks/CheckKaluzaKlein.lean).
