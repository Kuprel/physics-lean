# The electron magnetic moment at one loop

Use rationalized natural units, \(m>0\), \(\alpha=e^2/(4\pi)\), and divide
the vertex by the tree charge. The physical input is the single QED
vertex diagram in Feynman gauge with its Wick prescription, symmetric
loop integration and the local Dirac counterterm. See
[McGreevy, §6.6](https://mcgreevy.physics.ucsd.edu/w17/2017-215B-lectures.pdf#page=36).
The contour prescription is an input. The calculation is perturbative.

* [VertexParameters](../../../math/VertexParameters.lean) combines three
  positive denominators, completes the square on shell and proves the
  parameter exchange symmetry. For electron weights \(ut,u(1-t)\),
  spacelike transfer \(Q^2\) and photon mass \(\lambda\), the denominator
  after rotation is \((r^2+D)^3\), where
  \(D=(m^2+Q^2t(1-t))u^2+\lambda^2(1-u)\).
* [VertexContraction](../../../math/VertexContraction.lean) uses the four
  Clifford matrices. Pairing opposite loop momenta removes the odd part.
  The trace of the quadratic part contributes only to the Dirac current.
  [VertexPauli](../../../math/VertexPauli.lean) reduces the remaining
  matrix element between arbitrary on-shell spinors. After exchanging
  the two electron weights and using the Gordon identity, the Pauli
  coefficient is \(-4m^2u(1-u)\), independent of any Dirac subtraction.
* The four-dimensional integral of \((r^2+D)^{-3}\) is \(\pi^2/(2D)\).
  Including \(-e^2/(2\pi)^4\) and the triangle weight \(2u\) gives
  \[
    F_2(Q^2,\lambda)=\frac{\alpha}{\pi}
    \int_0^1\!\int_0^1\frac{m^2u^2(1-u)}D\,du\,dt .
  \]
  [SchwingerMoment](../../../math/SchwingerMoment.lean) proves joint
  continuity by domination, ignoring only the null endpoint \(u=0\).
  The integrand tends to \(1-u\). The existing
  [Breit-frame response](../../../math/MagneticResponse.lean) with
  \(F_1(0)=1\) then gives \((g-2)/2=F_2(0,0)=\alpha/(2\pi)\).
