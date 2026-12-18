# Energy on the full symmetric Fock space

A [configuration](../../../math/SymmetricPackets.lean) is a finite
multiset of labels. `pack_eq_iff` proves that two ordered lists of
the same length give the same configuration exactly when a permutation
relates them. Repetition is allowed. `descend` proves that every family
of symmetric measurable representatives gives a unique measurable
function on configurations.

Use the sum over $n\ge0$ of the pushforwards of the $n$-fold product
measures. Then `square_sum` identifies membership in $L^2$ with finiteness
of the sum of the symmetric sector squared norms, including the
one-dimensional vacuum sector.

For any measurable real one-particle energy $e$,
[`hamiltonian`](../../../math/SymmetricEnergy.lean) acts on sector $n$
by multiplication by $E_n(x)=\sum_i e(x_i)$. Its domain is exactly
$$\left\{\psi:\sum_n\int |E_n\psi_n|^2 < \infty\right\}.$$
The [real multiplier theorem](../../../math/SchrodingerDomain.lean)
and [Stone's theorem](../../../math/Stone.lean) give a densely defined
self-adjoint operator and a strongly continuous unitary group. For
$h>0$ the physical phase at time $t$ is $e^{-it E_n/h}$. On the
domain the Hilbert-space derivative gives the Schrödinger equation.
Nonnegative one-particle energy implies a nonnegative quadratic form.
The normalized vacuum has energy zero and is fixed for all times.
