# Two-flavour Gell-Mann–Oakes–Renner relation

Take the non-singlet axial Ward identity and a common isolated pion
pole of the axial–pseudoscalar and pseudoscalar correlators as the
finite-mass QCD inputs. See [Sazdjian, §8.6](https://inspirehep.net/files/9fe11467c086cf371e156655ee58a78e#page=12).
No existence theorem for the QCD vacuum is assumed to follow from the
flavour algebra.

[PionWard](../../../math/PionWard.lean) computes
\(\{M,T\}=(m_u+m_d)T\) and \(\{T,T\}=I/2\) for \(T=\tau_1/2\).
Write \(s=m_u+m_d\), \(G_\pi\) for the pseudoscalar overlap, \(U,D\)
for the two condensates and \(R\) for the pole-subtracted susceptibility.
Taking the pole residue gives \(f_\pi m_\pi^2=sG_\pi\). Evaluating the
same identity at zero momentum and eliminating the overlap gives exactly
\[
 f_\pi^2 m_\pi^2=s\left[-(U+D)/2-sR\right].
\]

[PionMass](../../../math/PionMass.lean) takes the two masses to zero
independently from the positive quadrant. For a subtracted spectral
remainder with a finite local subtraction limit, integrably dominated
weights, squared masses bounded below by a positive multiple of \(s\)
and positive limiting squared mass almost everywhere, dominated
convergence gives \(sR\to0\). This allows continuous spectral weight
down to zero in the limit. The separate ratio theorem needs only
\(sR\to0\) and \(U,D\to-\Sigma\). Thus the error in
\(f_\pi^2m_\pi^2=s\Sigma\) is \(o(s)\), with \(\Sigma\) per flavour.
