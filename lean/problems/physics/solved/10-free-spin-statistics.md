# CPT for Wightman fields and conjugate particle sectors

The assumptions are the Wightman word inner products, cyclicity, the
adjoint rule, Lorentz covariance, graded locality and continuation to a
connected extended tube with the specified ordered boundary values. The
argument follows [Greenberg’s presentation of the Jost proof](https://personal.lse.ac.uk/robert49/teaching/partiii/2020-2021/pdf/Greenberg2006cpt.pdf#page=13).
The continuation hypothesis includes the boost paths through the real
spacelike patch and the common domain for reversed, inverted arguments.

1. Resolve a finite tensor component into undotted and dotted spinor
   indices. Continue a boost followed by a half-turn from real rapidity
   to \(\pm i\pi\). Both endpoints invert spacetime. The
   [spin factors](../../../math/CPTSpin.lean) differ by the grading,
   so odd vacuum correlations vanish.
2. [Reverse the field order](../../../math/CPTLocality.lean) by adjacent
   spacelike exchanges. For an even number \(f\) of fermions the sign
   is \(i^f\). Thus on an open patch of Jost points the reversed,
   inverted correlation is the original times the product of
   \(i^{\text{fermion parity}}(-1)^{\text{number of dotted indices}}\)
   over the components. [Holomorphic uniqueness](../../../math/CPTAnalytic.lean)
   extends this [identity](../../../math/CPTJost.lean) to the common tube.
3. Change variables by reversal and negation in the integrals against
   real compactly supported smooth tests. The imaginary times reverse
   with the required sign. Taking [boundary values](../../../math/CPTBoundary.lean)
   gives the distributional relation.
4. The reflected adjoint words with their phases have the conjugate Gram
   matrix. [Extend](../../../math/AntiExtension.lean) from the total word
   family to the [unique antiunitary](../../../math/CPTWords.lean) fixing
   the vacuum. The [field graph](../../../math/CPTAction.lean) calculation
   implements the field transformation on the common dense domain.
5. With translation covariance the operator reverses translation
   parameters. Antiunitarity cancels the sign in the characteristic
   function. Hence the [joint momentum laws and squared-mass distributions](../../../math/CPTMass.lean)
   coincide. For each additive internal symmetry use a charge eigenbasis
   in the multiplet. Vacuum invariance and the norm of a nonzero word
   force the reverse character on its adjoint. CPT commutes with the
   group and reverses the [generator eigenvalue](../../../math/CPTCharge.lean).
