# CHSH rigidity

Work in a complex inner product space. Let each side have two isometric
involutions, and assume that every operator on one side commutes with
both operators on the other. Write `A₀,A₁` for the first pair, `B₀,B₁`
for the second, and use signs `+++−` in the CHSH score. For a unit
vector `v` and score at least `2√2 − δ`, set `η = √(√2 δ)`.

[The certification theorem](../../../math/CHSHCertification.lean)
`Rigidity.robust` constructs local isometries and one **unit** auxiliary
vector `u`. The extracted state has distance at most `16η` from

    (|01⟩ − |10⟩) ⊗ u / √2.

On the same state the four extracted observable actions have errors at
most `22η` against `Z`, `X`, `−(Z+X)/√2` and `−(Z−X)/√2`, respectively.
The estimates also hold for the [unnormalized outcome vectors](../../../math/CHSHOutcomes.lean)
for each sign. These are vector norm estimates on the tested state.
`vanishing` proves the bound tends to zero, `maximal` gives exact equality
for the state and all four actions, and `sharp` verifies the score of
the ideal realization. `robust_absolute` includes the opposite sign of
the score by relabeling Bob's two outcomes.

## Argument

1. [Complete two squares](../../../math/CHSHDeficit.lean) using
   `(B₀+B₁)/√2` and `(B₀−B₁)/√2`. Each residual has norm at most `η`.
   Commutation then gives [an anticommutator estimate](../../../math/CHSHAnticommutator.lean)
   of `6η` on either side.
2. Each side extracts a qubit with the [isometry](../../../math/CHSHQubit.lean)
   `x ↦ ((x+Zx)/2, X(x−Zx)/2)`. The two maps
   [commute up to register order](../../../math/CHSHLocal.lean).
   A fixed [basis change](../../../math/CHSHRotation.lean) on Bob's new
   qubit gives the [singlet convention](../../../math/CHSHExtract.lean).
   [Factorization](../../../math/CHSHTensor.lean) proves that on a tensor
   product these are the respective local isometries, including an inert
   spectator.
3. The new qubits' `Z` and `X` sums have norms
   [at most `7η` and `13η`](../../../math/CHSHStability.lean).
   [Projection onto the singlet](../../../math/CHSHSinglet.lean) costs
   at most half the Euclidean norm of these two residuals, hence at most
   `8η`. Normalization costs at most another `8η`, with a separate proof
   for zero projection. The observable bounds follow by the triangle
   inequality.

[The operator version](../../../math/CHSHOperators.lean) accepts Mathlib's
`IsCHSHTuple` of bounded self-adjoint involutions.
[The density matrix version](../../../math/CHSHMixed.lean) uses exactly the
tensor factors and trace expression of `Locc.tsirelson_state`. It purifies
any finite density matrix, acts trivially on the purifying register, and
identifies every lifted expectation with its original trace.
