# Majorana eigenfields and electric charge

For a complex symmetric n × n matrix M, let σᵢ be the ordered
[singular values](../../../math/YukawaSpectrum.lean). Assume they are
pairwise distinct and M is nonsingular.

## A unitary congruence

Write Lᴴ M R = diag(σ) by singular value decomposition. Transposing
this equation gives another pair of singular bases, with conjugate
right and left bases exchanged. By [simplicity](../../../math/YukawaSimple.lean)
and [uniqueness up to phase](../../../math/MassRephasing.lean),
conj(R) = L diag(p) for unit complex numbers pᵢ. Take unit square roots
zᵢ of pᵢ and multiply both original bases on the right by diag(z).
The new left basis is the conjugate of the new right basis U.
[Majorana.takagi](../../../math/TakagiSimple.lean) gives Uᵀ M U = diag(σ).

## Self-conjugate fields

Set H = [[0, Mᴴ], [M, 0]] and let J exchange the two summands and take
complex conjugates. This is an antilinear involution. A column uᵢ of U
satisfies M uᵢ = σᵢ conj(uᵢ) and Mᴴ conj(uᵢ) = σᵢ uᵢ. Thus
χᵢ = (uᵢ, conj(uᵢ)) satisfies H χᵢ = σᵢ χᵢ and J χᵢ = χᵢ.
[Majorana.modes](../../../math/MajoranaModes.lean) proves linear
independence by projection onto the first summand. The σᵢ are positive.

## Charge

[Majorana.mass_and_charge](../../../math/MajoranaCharge.lean) proves that
a phase exp(iqt) preserves self-conjugacy for all t exactly when q = 0.
The bilinear mass term acquires a phase exp(2iqt). The conjugated first
factor of the Dirac mass term cancels the second factor's phase for every q.

With a right-handed singlet, the [four charge sums](../../../math/Charges.lean)
vanish along 3u + e = 1. Taking u = 1, e = −2 gives neutrino charge −1
and permits every nonzero Dirac mass. In contrast, requiring the Majorana
term to be invariant fixes u = 2/3 and e = −1. The
[catalogue check](../../../checks/CheckSolvedTargets.lean) also checks
the original `neutrinoCharges` predicate.
