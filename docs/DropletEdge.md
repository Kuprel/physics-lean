# One vacuum scale for the giant signal

The [two-height calculation](ClassicalGiant.md) cancels any common
gain. Here the gain is fixed before evaluating the giant. The
reference is the vacuum norm of a unit circular droplet excitation.
At order two, half charge and height one, the [squared magnitudes](../lean/checks/CheckDropletEdge.lean)
on both sides tend to **32/6561**. This is a dimensionless intensity
in a specified normalization. There is no claim it is a probability.

## Physical inputs

Use the reduced droplet Hamiltonian, fixed-area constraint and sign
kernel in [Maoz and Rychkov, equations (3.15)–(3.18)](https://arxiv.org/pdf/hep-th/0508059#page=18).
These formulas occur in the collective description and are compared
with supergravity in that paper. The derivation by reduction of the
ten-dimensional action is outside this proof. In units with area \(\pi\)
and \(N\) cells of area \(2\pi\eta\), take \(\eta=1/(2N)\).
Write \(u(\phi)=r(\phi)^2\). The inputs are

\[
 H=\frac1{16\pi\eta^2}\int u^2\,d\phi,\qquad
 \omega=\frac1{32\pi\eta}\iint
 \mathrm{sgn}(\phi-\theta)\,\delta u(\phi)\wedge\delta u(\theta)
 \,d\phi\,d\theta .
\]

Use the canonical commutator \(i\eta\) times the bracket on a common
invariant domain, and use a unit vacuum annihilated by the
positive-frequency part. The energy convention is normal ordering.
No extra Lean axioms supply these inputs. They specify which model is
being studied.

## From geometry to the measurement

1. Write \(u=1+2x\cos(q\phi)+2y\sin(q\phi)\) for \(q>0\).
   [Polar integration](../lean/math/DropletRegion.lean) shows that the
   [binary region](../lean/math/DropletEdgeCharge.lean) has area \(\pi\)
   for small amplitudes, and zero dipole for \(q\ge2\).
   Its excess second moment in charge units equals
   \(H-H_0=N^2(x^2+y^2)\).
2. [Real Fourier orthogonality](../lean/math/DropletHarmonics.lean) and
   [integration on both sides of the jump](../lean/math/DropletSymplectic.lean)
   give zero between distinct frequencies. On one plane
   \(\omega(\partial_x,\partial_y)=-N/q\) and \(\{x,y\}=q/N\).
   [Hamiltonian motion](../lean/math/DropletHamiltonian.lean) of the complex
   amplitude \(x+iy\) has frequency \(q\).
3. For any continuous test on the plane, the [first variation of
   its integral](../lean/math/DropletShape.lean) at the disk along a
   squared-radius perturbation \(w\) is one half of the angular
   integral of \(w\) times the test at the edge. For the moment
   \(\pi^{-1}\int z^p\,d^2z\), this [selects](../lean/math/DropletProjection.lean)
   \(x+iy\) if \(p=q\), and zero otherwise. The corresponding
   [scalar reading](../lean/math/DropletEdgeSignal.lean) at height \(Y>0\)
   has the additional factor \([Y^2/(1+Y^2)]^{q+2}\).
4. With \(X,Y_{\rm op}\) the real quantized coordinates, take
   \(A=X+iY_{\rm op}\). The [canonical relations](../lean/math/DropletCanonical.lean)
   imply \([A,A^\dagger]=q/N^2\) and
   \(\|A^\dagger\Omega\|=\sqrt q/N\) in every such realization.
   The normal-ordered energy of this excitation is \(q\). A
   [factorial Fock model](../lean/math/DropletFock.lean) exists for every
   positive frequency and rank. [The standard](../lean/math/DropletEdgeStandard.lean)
   is computed from the two derivatives of the ordinary moment.

## Absolute prediction

Divide the giant's scalar reading by \(\pi\) and by the vacuum
standard. On the matrix side divide the weighted trace by its own
light and heavy state norms. [The two results](../lean/math/FluxCalibrated.lean)
have the same limiting squared magnitude for fixed \(q\ge2\),
\(Y>0\) and \(k=\lfloor aN\rfloor\), \(0<a\le1\),

\[
 \frac{(1-a)^q}{q}
 \left(\frac{Y^2}{1-a+Y^2}\right)^{2(q+2)}.
\]

All admissible two-circle orientations give this intensity. For the
signed comparison fix the small hole on the negative real axis. The
sign is a phase convention. The result uses the **asymptotic moment**
to fix a common unit, so a separate calibration at each height is
excluded. The absolute comparison is stronger than the ratio test
within this model. A derivation of the two-circle ansatz from a
quantum brane, an interacting gravity calculation and the full
source dictionary of U23 remain open.
