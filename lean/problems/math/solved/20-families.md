# Three families and a CP-odd quartet

[FamilyMixing.families](../../../math/FamilyThreshold.lean) proves the
threshold for every positive number of copies of the consistent family.
[The catalogue check](../../../checks/CheckSolvedTargets.lean) uses the
original `families` and `cpQuartet` predicates.

## Which matrices can occur?

A [sector](../../../math/YukawaRealization.lean) contains a nonsingular
complex Yukawa matrix with distinct singular values and a genuine singular
basis pair. Both sectors use [one doublet](../../../math/BrokenFamily.lean),
conjugated for the up coupling and direct for the down coupling. At the same
positive vacuum scale v, each mass is v/√2 times the corresponding singular
value. The charged current gives V = Lᵤᴴ Lᵈ.

Every unitary V occurs. Start from any positive simple diagonal spectrum,
take a singular basis pair and rotate only its left basis. This preserves
the right Gram matrix and the ordered singular values. Prescribe the identity
as the up basis and V as the down basis. Conversely, the two left bases are
unitary, so V is unitary.

## Why three?

[The quartet proof](../../../math/FamilyQuartets.lean) writes the product as
aⱼ times the conjugate of aₗ, where aⱼ = Vᵢⱼ conj(Vₖⱼ). Repeated rows or
columns make this real. With two distinct rows and two distinct columns
in dimension at most two, row orthogonality gives aⱼ + aₗ = 0. The product
is then −|aₗ|².

In dimension three the [explicit matrix](../../../math/QuarkPhase.lean)
has imaginary quartet −2/27. Adjoining an identity block preserves both
unitarity and these four entries. The quartet is invariant under rephasing
and independent of the choice of singular bases for each fixed simple
spectrum. Conjugation reverses its imaginary part.

## The mixing matrix leaves mass ratios free

[FamilyMixing.nonunique](../../../math/FamilyRatios.lean) keeps the entire
down sector fixed. Take up singular values {1, 2, 4} or {3, 4, 5}.
Every ratio between distinct entries of the first triple lies outside
(1/2, 2), and every ratio of the second lies inside. The shared factor
v/√2 cancels. All distinct up-mass ratios change, while both choices
produce exactly the same matrix with imaginary quartet −2/27.
