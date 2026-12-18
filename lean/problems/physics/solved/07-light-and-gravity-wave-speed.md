# Strain and quadrupole radiation

Use physical time and spatial components in an orthonormal frame. The
inputs from linearized gravity are the outgoing retarded Green function
with coupling \(4G/c^4\) and the quadratic TT wave flux
\(c^3\sum_{ij}\dot h_{ij}^2/(32\pi G)\), averaged over wave cycles.

* The constant time column of the synchronous metric makes every
  \(\Gamma^\mu{}_{00}\) vanish. Initially stationary test bodies keep their
  coordinates. For an arm short compared with a wavelength, the fractional
  length change is \(\sqrt{n^T(1+h)n}-1\) for a unit vector \(n\). Its first
  variation is \(n^Thn/2\). See [free fall and strain](../../../math/QuadrupolePower.lean).
* Test the mass continuity equation with \(x_i x_j\) and the momentum
  equation with \(x_j\). Symmetry of the stress gives
  \(\ddot I_{ij}=2\int T_{ij}\,d^3x\), where \(I_{ij}=\int \rho x_i x_j\,d^3x\).
  [The proof](../../../math/QuadrupoleSource.lean) takes the trace-free part
  \(Q=I-\operatorname{tr}(I)\mathbf 1/3\) after differentiation.
* At fixed \(\tau=t-r/c\), the distance factor \(r/|rn-y|\) tends to one
  and is at most two on the source for sufficiently large \(r\).
  In the slow-motion limit the remaining delay in source time,
  \(\epsilon(r-|rn-y|)/c\), vanishes. [Dominated convergence](../../../math/QuadrupoleRadiation.lean)
  applies to continuous, uniformly supported stresses with an integrable
  envelope. The [TT projection](../../../math/TransverseTrace.lean) kills
  the pure trace. Thus the leading strain field is
  \(h=2G\ddot Q^{TT}(\tau)/(r c^4)\).
* The normalized [sphere integral](../../../math/SolidAngle.lean) has
  second moment \(\delta_{ij}/3\) and [fourth moment](../../../math/AngularMoments.lean)
  equal to the sum of the three pairings divided by 15. Consequently the
  [mean squared projection](../../../math/QuadrupoleAverage.lean) of a
  symmetric trace-free tensor is \(2/5\) of its squared norm.
  [Integrating the flux](../../../math/QuadrupolePower.lean) over the
  sphere and averaging in time gives
  \[
    \langle P\rangle=\frac{G}{5c^5}
         \left\langle\sum_{ij}\bigl(Q^{(3)}_{ij}(\tau)\bigr)^2\right\rangle .
  \]

The power formula applies to the differentiated leading waveform, with
a nonzero averaging interval and integrable squared third derivatives.
It asserts no bound on higher multipoles or the near-zone field.
