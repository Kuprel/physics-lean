# Comparing Wilson phases

These results concern U25 and the gap in U18. They use the November Wilson
definitions and the reconstruction assumptions named in the Lean statements.
A run can have a probability distribution over phases and also a distinguished
phase. The distinction matters for spectral statements.

## What the data determine

Fix a raw token for each insertion before comparing two reconstructions. Use
the same spacetime tests in both. In a pair of phases, the following give the
same information.

1. All separated Euclidean readings agree on those tokens.
2. Every vacuum expectation of an ordered product of smeared fields agrees.
3. There is a unitary taking each field word applied to one vacuum to the
   corresponding word applied to the other, including the empty word.

Here the tokens range over the whole common family. The first equivalence
uses the phase sources and reconstruction in `CheckSparseInverse`. The
second uses the Wightman axioms, surjectivity and the common adjoint rule
in `CheckTokenWords`. The unitary is unique because the words span a dense
subspace. Faithful field actions give a unique complex linear identification
of labels. It preserves the adjoint, the invariant domains and the graphs of
all smeared fields on those domains. It also identifies each grade of the
raw quotient, including all its null relations and the unit in grade four.
See `CheckTokenFields`, `CheckSparseUnitary` and `CheckSparseGrades`.

For the harder direction from real time to Euclidean time, take a ray whose
imaginary time components are strictly increasing. Smear its kernel against
one product test. Real translation along the ray preserves product form.
The difference of the two smeared functions therefore has zero boundary
values on the whole real line. Slice growth controls positive heights, and
uniform boundedness on joint Schwartz tests controls the moving translates
at the boundary. Holomorphic continuation through the boundary by zero
forces equality at every positive height. Products of smooth bumps detect
pointwise differences of continuous kernels. Varying the ray recovers the
whole ordered tube. Permutation and continuity recover separated points
at equal time. This argument uses no pointwise real-time boundary limit.
See `CheckSparseRay`, `TemperedRay`, `HalfPlaneIdentity` and
`TensorDetermination`.

## Averages and the chosen vacuum

With both reconstruction laws, the common adjoint rule and both phase
correlation laws, `Sparse.coupling_iff` gives an equivalent formulation of
the measure-preserving match between phase spaces. There need only be a
joint probability with the right marginals such that word unitaries exist
almost everywhere. No measurable choice of those unitaries is required.

To see why this suffices, integrate the Euclidean signatures against the
two marginals. This gives identical averaged readings. The train moment
and full-support arguments then identify a unique homeomorphism. Since
signatures separate phases, almost every pair in the coupling lies on its
graph. The coupling is itself unique. Along this graph the word unitary
exists at every phase, even when that phase has probability zero.

For a single reconstruction, test a word and its reflected copy at increasing
integer separations. Subtract the squared modulus of the averaged reading
from the limiting pair reading. The result is exactly the phase variance.
Under the table, reconstruction, adjoint and phase correlation laws,
`Sparse.factorization_iff` says that the character space is a singleton
exactly when all these differences vanish on the raw basis samples.
Use a countable dense set of spatial sites and the prescribed time offsets
to make this a countable test. Full support and continuity turn zero variance
into equality at every character. The basis samples separate the characters.

For a given alignment, `Aligned.selected_iff` shows that the homeomorphism
carries the selected character to the other selected character exactly when
the selected words admit the unique unitary. Translation covariance then
intertwines all translations. Uniqueness of Fourier transforms of the
diagonal spectral measures, followed by polarization, transports every
measurable joint energy–momentum projection. On the time axis,
`Aligned.chosen` conjugates the unbounded Hamiltonians, identifies the
energy sets and transfers the gap condition in both directions.

[CheckSparseMatch](../lean/checks/CheckSparseMatch.lean) applies these results
to all schedules of a matched run. Full convergence of the period readings
is equivalent to the coupling condition for every two schedules and every
choice of their phase representations. In that case the kernels of the raw
label maps agree grade by grade. If the two-copy test factorizes on one
schedule, its selected Hamiltonian is unitarily conjugate to the selected
Hamiltonian on every schedule of this run.

**Open inputs.** These arguments give neither a matched run nor convergence
of its period readings. They do not prove factorization in an actual limit,
selection in a multiphase theory, or a positive energy gap in any phase.
