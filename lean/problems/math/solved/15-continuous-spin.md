# The continuous-spin label and helicities

Use the unitary [circle representation](../../../math/ContinuousSpin.lean)
on Haar `L²(S¹)`, of positive orbit radius `r` and full-turn sign
`(−1)ˢ`, where `s = 0` or `1`. Its radius has the same normalization as
[the translation spectrum](../../../math/CircleSpectrum.lean).
The generator convention is `dU(X) = −iD(X)`.

* [The lifted paths](../../../math/ContinuousPaths.lean) project to
  Lorentz matrices with tangent `aA + bB + cJz`. Every element of the
  reference little algebra is of this form.
* [The Fourier modes](../../../math/ContinuousModes.lean) have dense span.
  [The rotation law](../../../math/ContinuousTower.lean) gives weight
  `k − s/2` to `zᵏ`, for every integer `k`. Density and invariance of
  the inner product exclude any other weights. `tower` proves
  unboundedness above and below for each fixed sign.
* [The translation derivatives](../../../math/ContinuousTranslations.lean)
  are strong derivatives in Hilbert norm. The two coordinate generators
  multiply by `r Re z` and `r Im z`. [Their sum of squares](../../../math/ContinuousRadius.lean)
  is `r² I` on the entire fiber. Each maps a mode to a combination of its
  two neighbors.
* [The common domain](../../../math/ContinuousDerivative.lean) of finite
  Fourier sums is invariant under all three generators. The
  [real-linear differential](../../../math/ContinuousDifferential.lean)
  gives the strong derivative on this domain and obeys the Lie brackets.
  This construction keeps the unbounded rotation generator on its domain.
* [The Casimir calculation](../../../math/ContinuousCasimir.lean) applies the
  [null reference formula](../../../math/LittleCasimirs.lean) and transports
  it to every lightlike momentum. With signature `(+−−−)`, `W² = −r² I`,
  so the invariant has magnitude `r²`. `extension` and `packets` identify
  the unique continuous extension on each fiber and the resulting operator
  on the full induced packet space for any choice of proper standard frames.
