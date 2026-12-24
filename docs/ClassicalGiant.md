# One flux quantum and a giant matrix transition

At half charge and angular order \(q=2\) the limiting ratio of magnitudes between heights 1 and 2
is \(81/256\). Reserve height 3. The ratio between heights 1 and 3 must be
\((19/27)^4\). Both [predictions](../lean/checks/CheckFluxGiant.lean) hold for the
weighted traceless matrix transition and for **every** member of a family
of classical holes. They also hold if one fits the charge fraction from
the first ratio. They concern two calculations in a specified model.
No physical experiment has been run.

## Fix the inputs first

Use units in which the unit disk carries \(N\) quanta of flux. Choose a
fixed positive charge fraction \(a\le1\) and \(k=\lfloor aN\rfloor\), or
any integer sequence with \(k/N\to a\) and \(k\le N\) eventually.

* The [matrix calculation](../lean/math/D3MatrixScan.lean) uses the centered
  minors of degrees \(k,k-q\), the light trace norm and the complex
  plane symbol obtained from the trace recursion. At height \(Y>0\)
  weight that symbol by \(z^q[NY^2/(|z|^2+NY^2)]^{q+2}\). The
  [finite-height estimate](FixedHeight.md) controls its large-rank limit.
* The [probe](SphericalGiant.md) has a rotating solution at \(J=k\).
  Saturation forces its squared wrapped radius to be \(r^2=k/N\).
  [Existence and stationarity](../lean/math/FluxOrbit.lean) hold for every
  positive integer \(k\le N\) within the reduced action.
* On the classical side choose a binary region of area \(\pi\) with
  zero dipole. Excise a circular hole of area \(\pi s\), \(s=1/N\),
  from a larger disk. Require the second moment above that of the
  unit disk to be \(\pi s\,k/N\). These are the area and angular
  momentum prescriptions in rescaled [Lin–Lunin–Maldacena
  coordinates](https://arxiv.org/abs/hep-th/0409174).

The [constraints](../lean/math/FluxCharacterization.lean) determine the outer
radius \(R=\sqrt{1+s}\), the outer center \(sp/R\), the inner center
\(Rp\) and \(|p|^2=1-k/N\). The phase is free. The small disk eventually
lies strictly inside the large one, and \(r^2+|p|^2=1\).
The [positive-height fields](../lean/math/FluxHole.lean) satisfy the linear
droplet equations.

## Compare outputs

Differentiate the classical scalar horizontally on its vertical axis.
With the [same derivative convention](BulkMultipoles.md), divide the
reading by the area of one quantum. The [small-hole limit](../lean/math/FluxReading.lean)
at fixed \(p\) and integer \(q\ge2\) is

\[
 -p^q\left(\frac{Y^2}{|p|^2+Y^2}\right)^{q+2}.
\]

The displaced outer disk has vanishing first variation for any smooth
angular test of order at least two. The small disk contributes minus
the value of the test at its limiting center. The proof handles
[moving centers](../lean/math/FluxSequence.lean) and [arbitrary rotations](../lean/math/FluxPhase.lean)
even when their phases do not converge.

For \(0<a<1\), [the two derivations](../lean/math/FluxComparison.lean) give
the same height ratio

\[
 \left(\frac{Y^2(1-a+Z^2)}{Z^2(1-a+Y^2)}\right)^{q+2}.
\]

Neither an overall gain nor a phase enters this statement. For a
signed comparison choose \(p=-\sqrt{1-k/N}\) and divide the one-cell
reading by \(\sqrt q\). The difference from the matrix signal then
tends to zero, including at \(a=1\). At that endpoint both leading
signals vanish, so the ratio theorem excludes it.

The matching of the charge, the two-circle ansatz, the probe branch and
the common choice of measurement are physical inputs. In particular a
single flux quantum is a very small feature for classical supergravity.
The comparison is a precise statement about the defined scalar and
oscillator. It leaves open the derivation of a brane interaction, the
validity of a classical approximation to that interaction and U23.
