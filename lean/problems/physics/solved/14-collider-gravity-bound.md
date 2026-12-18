# Quantum corrections in perturbative Einstein gravity

These are conditional predictions of the low-energy quantum theory of
the metric. Here a graviton denotes a quantum of either of the two
transverse traceless polarizations used in perturbation theory. The
calculation assumes those quantum scattering rules. Gravitational waves
have been measured, while individual gravitons remain unconfirmed. See
[Physics Today on detection](https://physicstoday.aip.org/features/demystifying-graviton-detection).

## The scattering potential

Use the static, collinear threshold prescription for two massive scalars,
the factorized scalar Compton rule, the two-body unitarity cut and
Born-subtracted matching of its constant term to the momentum logarithm.
These are the physical inputs to the calculation. See
[Holstein, Eqs. 30–40](https://arxiv.org/pdf/1609.00714#page=9).

1. [GravitonHelicities](../../../math/GravitonHelicities.lean) contracts
   the two polarization tensors in the transverse plane. For polar cosine
   \(x\), the reduced numerator is
   \((1-x^2)^4+[(1+a^2)(1+b^2)]^2\) over
   \((x^2+a^2)(x^2+b^2)\).
2. [GravityPole](../../../math/GravityPole.lean) integrates the two poles
   together with their inverted tail, including coincident poles.
   [GravityThreshold](../../../math/GravityThreshold.lean) divides the
   numerator and proves joint continuity of the remainder. Its limit is
   \(\int_0^1(x^4-6x^2+10)\,dx=41/5\).
   [GravityExpansion](../../../math/GravityExpansion.lean) proves that
   when \(a=z/\sqrt{4m_A^2-z^2}\) and likewise for \(b\), the subtracted
   terms have orders \(z^{-3}\) and \(z^{-1}\) with zero constant term.
3. [LogarithmicPole](../../../math/LogarithmicPole.lean) and
   [LogarithmicTail](../../../math/LogarithmicTail.lean) use resolvents
   and the Yukawa transform to send \(\log(q^2/\mu^2)\) to
   \(-1/(2\pi r^3)\) off the origin, with the scale term supported at
   contact. [QuantumNewton](../../../math/QuantumNewton.lean) combines
   the factors for \(\kappa^2=32\pi G\).
   [GravityMatching](../../../math/GravityMatching.lean) passes from
   test functions to continuous representatives. For \(r>0\),
   \[
     \frac{V_{\rm quantum}(r)}{-Gm_A m_B/r}
       =\frac{41G\hbar}{10\pi c^3r^2}.
   \]

## The two-loop counterterm

Use the all-plus four-graviton amplitude with its external helicity
phase and common coupling factors stripped. The inputs include the
dimension-shifted scalar boxes, the Einstein tree amplitude, subtraction
of the soft terms and crossing of the two-particle cuts. See
[Bern et al., Appendix D](https://arxiv.org/pdf/hep-th/9811140#page=49)
and [the cut calculation](https://arxiv.org/pdf/1701.02422#page=14).

* [BoxMoments](../../../math/BoxMoments.lean) and
  [GravitonBox](../../../math/GravitonBox.lean) integrate the Feynman
  parameters and take the regulator limit. Summing the three boxes gives
  \(-(s^2+t^2+u^2)/240\). [GravitonTrace](../../../math/GravitonTrace.lean)
  reduces the chiral trace. [GravitonPhase](../../../math/GravitonPhase.lean)
  integrates the soft-subtracted angular kernel. The crossed sum gives a
  scale coefficient \(-stu/4\) for two polarizations.
* In minimal subtraction with \(\epsilon=(4-D)/2\), take the one-loop
  Gauss–Bonnet coefficient \(53/90\) and its single- and double-insertion
  factors \(26/15\) and \(24\) from
  [Bern et al., Table I](https://arxiv.org/pdf/1507.06118#page=3).
  [GravityDivergence](../../../math/GravityDivergence.lean) uses the
  different powers of the scale to solve for the bare residue. The total
  pole before the cubic counterterm is \(209stu/(24\epsilon)\).
* [RiemannCounterterm](../../../math/RiemannCounterterm.lean) checks the
  uniqueness of the symmetric cubic on \(s+t+u=0\) and rules out any
  quadratic or lower subtraction along a nonexceptional scaling ray.
  With the [tree insertion convention of Eq. 6](https://arxiv.org/pdf/1701.02422#page=5),
  the local term \(R_{\alpha\beta}{}^{\gamma\delta}
  R_{\gamma\delta}{}^{\rho\sigma}R_{\rho\sigma}{}^{\alpha\beta}\)
  cancels this pole precisely for coefficient \(209/1440\) in units of
  \((\kappa/2)^2/((4\pi)^4\epsilon)\). This is an on-shell obstruction
  in a specified scheme. The pole and scale coefficients differ.
