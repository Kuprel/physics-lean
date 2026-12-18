# Scattering states and Poincaré generators

## Incoming and outgoing particles

[Ruelle.scattering](../../../math/FilteredScattering.lean) constructs two
complex linear isometries from the completed symmetric Fock space into
the physical Hilbert space. On each separated packet word these are
the two strong limits of the same product of operators. This is the
local, bosonic case. The theorem makes no assertion that the ranges
exhaust the physical space.

The vacuum representation has a closed isotone local net with a cyclic
family of norm-continuous translates, scalar translation spectral
measures, positive energy, a unique invariant vacuum and an isolated
massive hyperboloid containing the rest point. Local sources are smeared
with Schwartz tests, with compact transfer in a small open neighborhood
of the shell. The time phase is
\(\exp(it(p^0-\sqrt{|\mathbf p|^2+m^2}))\).
The packet inputs include the usual smooth packet propagation estimates
on both rays, a velocity partition of unity and a total one-particle
family with continuous velocity projections and smooth inner cutoffs.
The estimates in [Packets](../../../math/RuelleLocality.lean) require
polynomial bounds and rapid approximation inside each enlarged
velocity tube, including for the time derivative. They are inputs
about the packet construction. See
[Dybalski and Gérard, §6 and Appendix B](https://arxiv.org/pdf/1308.5187#page=26).

* [FrequencyTransfer](../../../math/FrequencyTransfer.lean) approximates
  two arbitrary translation orbits by bounded finite character sums.
  Fourier integration tests the momentum difference.
  [RuelleTransfer](../../../math/RuelleTransfer.lean) passes to supports,
  also for the adjoint. [MomentumFilter](../../../math/MomentumFilter.lean)
  and [LocalFilters](../../../math/LocalFilters.lean) construct arbitrarily
  narrow almost local spectral probes from the cyclic local algebra.
* [RuelleCluster](../../../math/RuelleCluster.lean) uses the invariant
  projection onto an asymptotically annihilated subspace to show that
  two probes have a nonzero product after a suitable translation.
  [RuelleGap](../../../math/RuelleGap.lean) obtains spectral addition in
  the closure. Adding soft momentum to the rest particle would violate
  isolation. [RuelleShell](../../../math/RuelleShell.lean) uses the
  resulting energy gap to compute the one-particle contraction exactly.
* On separated velocities, locality makes single and double
  commutators rapidly decreasing. [RuelleCook](../../../math/RuelleCook.lean)
  proves integrability of the product derivative and norm convergence.
  [RuelleGram](../../../math/RuelleGram.lean) moves each annihilator to
  the right, producing all pairings. The two words need no separation
  from one another.
* [BosePairings](../../../math/BosePairings.lean) obtains the same Gram
  matrix from the sum of slot insertions divided by \(\sqrt{n!}\).
  [RuelleDiagonal](../../../math/RuelleDiagonal.lean) bounds the
  coincident-band contribution by the largest one-particle cell norm
  times the remaining norms. [RuelleTotal](../../../math/RuelleTotal.lean)
  removes every overlap by induction. Matching Gram matrices on this
  total set gives the isometries in [HaagRuelle](../../../math/HaagRuelle.lean).

## A common invariant domain

For a strongly continuous unitary action of the double cover of the
proper orthochronous Poincaré group,
[GardingDomain](../../../math/GardingDomain.lean) proves density by
averaging with smooth compact bumps against Haar measure. The smooth
orbit condition uses local extensions to the translation and spinor
matrix coordinates. [PoincareDifferential](../../../math/PoincareDifferential.lean)
shows invariance under differentiation. The symmetric second derivative
cancels from the commutator.

[PoincarePaths](../../../math/PoincarePaths.lean) constructs the ten
one-parameter groups. [PoincareBrackets](../../../math/PoincareBrackets.lean)
checks the infinitesimal Pauli action against every entry in the existing
real bracket table. [PoincareMomentum](../../../math/PoincareMomentum.lean)
differentiates group covariance to give
\(P^\mu U(g)x=\sum_\nu\Lambda(g)^\mu{}_\nu U(g)P^\nu x\).
Finally, for a nontrivial irreducible positive-energy particle family,
[MomentumCasimir](../../../math/MomentumCasimir.lean) uses
[SharpMass](../../../math/SharpMass.lean) and twice differentiates in
each scalar spectral channel. On the common domain,
\((P^0)^2-\sum_{j=1}^3(P^j)^2=m^2 I\).
The joint statement is [PoincareDomain.poincare](../../../math/PoincareGenerators.lean).
