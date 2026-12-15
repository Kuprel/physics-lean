# Covariant free fields

The target is the input to `SpinStatistics.causality_forces_statistics_and_antimatter`.
Use the one-particle representation and the field transformation law in Weinberg,
The Quantum Theory of Fields, volume I, chapter 5.

1. Fix a massive representation, its conjugate and a finite-dimensional Lorentz
   representation for the field components. Work on the finite-particle domain.
   Normalize the momentum measure against `Wigner.integral_shell_invariant`.
2. Smear creation and annihilation operators against test functions before taking
   products. Derive the two mode coefficients from translation covariance and the
   rest-frame intertwiner, then transport them by boosts. Track the internal charge
   of each coefficient and the assumptions pairing the two mass shells.
3. Sum over polarizations. Check the scalar and Dirac examples before proving the
   reversal identity for a general representation. Keep the statistics sign free
   until imposing spacelike locality. Exhibit a component and spacelike test
   functions with a nonzero pairing so that the final cancellation is informative.
4. Translate the identities to the existing theorem and check the necessity of its
   nonzero and normalization conditions with a zero field and a rescaled field.

Interacting fields require a separate argument using locality and the spectrum
condition. The free mode decomposition applies only to the free-field result.
