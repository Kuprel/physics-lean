# Wilson mass gap

The continuum gap remains open. These results use the public definitions of the [Wilson construction](https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464).

## The matched theory used by U18

[The registered target](UnsolvedTargets.lean) is
`UnsolvedTargets.yangMillsGap`. It has no parameters. It asks for one
matched Wilson construction and one refinement per compact matrix group
with simple nonabelian Lie algebra. The open interval must be empty in
the spectrum of the Hamiltonian of that refinement's selected phase.

This gives a sufficient construction for the
[Jaffe–Witten problem, §4](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6).
The prize problem allows other rigorous constructions. It requires no
uniqueness of the infinite-volume limit or isolated one-particle pole.
The October and November existence checks below still use the general
[spectral predicate](../UnsolvedTargets.lean) on their respective models.

The November release supplies two separate theorems. The
[existence theorem](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/Comparators/Existence/Solution.lean)
constructs a continuum theory satisfying the Wightman axioms from the
Wilson lattice. The
[matching theorem](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/Comparators/Matching/Solution.lean)
supplies a [MatchedRun](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/PerturbativeMatching.lean).
For every requested volume sequence its chosen refinement carries the
continuum limit, the stress tensor and the perturbative expansions of
correlations and operator products. Its field labels use gauge-invariant
curvature polynomials and derivatives in ultraviolet coordinates.

[CheckMatched](CheckMatched.lean) retains the whole matching witness.
`MatchedModel.properties` recovers those two expansions and the three
established spectral clauses on a single hierarchy. `matched_gap_iff`
leaves precisely the isolation of zero on some such refinement for each
group. `matched_partition_select` shows that choosing periods from
finite partition bounds preserves the given run. This is needed because
an existence proof for one theory and a gap for a different theory would
leave the problem open.

## Finite spatial slice

[WilsonReflection](../../../math/WilsonReflection.lean) proves positivity of the reflection form from real and imaginary matrix entries. [WilsonFiniteGap](../../../math/WilsonFiniteGap.lean) integrates the temporal Haar links. No nontrivial central phase is required.

For any nonnegative $\beta$, let $T$ be the resulting transfer operator, $E$ the set of spatial links and $\mu$ the probability law on a slice. The spatial Boltzmann factor can be included in $\mu$. Theorem `Colour.finite_gap` constructs a strictly positive eigenfunction $h$ with simple eigenvalue $r>0$. Every real continuous $f$ with $\int fh\,d\mu=0$ satisfies

$$
0\leq \int fTf\,d\mu\leq (1-e^{-2\beta |E|})\,r\int f^2\,d\mu.
$$

For inverse spacing $d$, the energy bound $-d\log(1-e^{-2\beta |E|})$ tends to zero on the running family. This is a limit of the bound alone.

## Volume-independent decay at strong coupling

[WilsonClustering](../../../math/WilsonClustering.lean) proves exponential clustering for the normalized Wilson law on periodic four-dimensional lattices when $0\leq\beta\leq 1/1152$. Each link touches at most six plaquettes. Resampling one link at a time yields

$$
|\operatorname{Cov}(F,f)|\leq 8\,\|F\|_\infty\,\|f\|_\infty\,|S|\,2^{-k}.
$$

Here $F$ uses links based in layer zero, while $f$ uses a set $S$ of links based at periodic distance at least $k$ from that layer. Both observables are real and continuous. The estimate uses lattice steps. The [upstream running condition](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/ChallengeSpec.lean#L12-L14) makes $\beta$ eventually exceed this range uniformly in volume.

## Selected continuum phase

[WilsonSpectrum](../../../math/WilsonSpectrum.lean) works with the joint spectral projections. Write $P_u$ for the projection onto energies in $(0,u]$ and define

$$
D_M = \{x : \|P_u x\|^2\leq M u^2\text{ for every }0<u\leq1\}.
$$

[CheckWilson](CheckWilson.lean) specializes the following statements to the public reconstruction.

* `test` proves that a gap exists exactly when some $D_M$ intersected with the field domain has closure containing an open ball. A ball of radius $\varepsilon$ gives a gap at least $\min(1,\varepsilon/(8(M+1)))$.
* `low_vectors` proves that in a gapless theory every $0<u\leq1$ admits a unit vector $v$ in that energy window with $|\langle v,x\rangle|^2\leq Mu^2$ simultaneously for all $M$ and all $x\in D_M$.
* `overlap_gap` gives a sufficient condition. For fixed $M$ and $c>0$, each unit vector in the range of $P_1$ must have squared overlap at least $c$ with some field vector in $D_M$.

The upstream [low-energy theorem](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/EveryPhase/Light.lean#L221-L232) allows a different constant for each finite sum of compactly supported field words. The uniform overlap condition is unproved.

## Local fields in the continuum

Let $A$ be a finite polynomial of fields smeared inside $|t|+\max_i|x_i|<R$. Write $x=A\Omega$ and $y=A^*\Omega$ for its action and its adjoint's action on the vacuum. For every $R,u>0$, `local_bound` proves

$$
\|P_u x\|^2+\|P_u y\|^2
\leq 15552 (Ru)^2 (\|x\|^2+\|y\|^2).
$$

The estimate holds in every reconstruction satisfying the public axioms. It extends to simultaneous norm limits of $(x,y)$ by `closed_bound`. For Hermitian polynomials the two terms on each side agree. Here all adjoint identities hold on the common invariant field domain. A Hermitian polynomial satisfies $\langle Av,w\rangle=\langle v,Aw\rangle$ there. Essential self-adjointness is unnecessary.

[WilsonLocalization](../../../math/WilsonLocalization.lean) averages the imaginary part of the vacuum commutator over time and over pairs of points on a finite spatial grid. The time average is nonnegative at every positive energy. Locality cancels the terms for distinct grid points. At low energy the grid phases are close, so their sum grows faster than the surviving diagonal terms. [CheckWilson](CheckWilson.lean) derives this cancellation from field locality, adjoints and translation covariance.

If $v$ is a unit vector with $P_u v=v$ and $\|v-x\|\leq 1/2$, `adjoint_cost` gives

$$
\|y\|^2\geq \frac{1}{62208(Ru)^2}-\frac94.
$$

In a gapless theory such a $v$ exists for each $0<u\leq 1$. The inequality constrains any successful approximation. It allows large adjoint norms and growing regions, so it cannot rule out these vectors.

## Real-time test

Write $U(t)$ for time translation. Say a nonzero vector $y$ changes by time $T$ if

$$
\|U(t)y-y\|>\tfrac12\|y\|\qquad\text{for some }0<t\leq T.
$$

For a Hermitian observable supported in the region of radius $R$, subtract its vacuum expectation and apply it to the vacuum. If the resulting vector is nonzero, `local_change` proves it changes by time $360R$. The numerical constants are sufficient bounds.

[WilsonTime](../../../math/WilsonTime.lean) proves that the real part of a correlation determines its spectral measure on the forward cone. [CheckTime](CheckTime.lean) uses this to approximate a spectral projection of a vector by finite real linear combinations of its spacetime translates.

Theorem `change_criterion` tests the centered Hermitian parts of individual field products, allowing finite real linear combinations of translates of each part. A common time $T$ for all nonzero test vectors implies a gap through $1/(4T)$. A gap through $u$ gives the common time $2/u$.

For a nonzero centered vector $y$ which has not changed by $T$, `long_lived` gives a further constraint. Suppose a sum of translated Hermitian excitations $x_i$ approximates $y$ to error at most $\|y\|/4$, and each $x_i$ has localization radius $R_i$ before translation. Then

$$
\sum_i R_i\|x_i\| > T\|y\|/600.
$$

The translations can be arbitrarily far apart.

## Bounded regions suffice

[SchwartzApprox](../../../math/SchwartzApprox.lean) constructs compactly supported cutoffs converging in the Schwartz topology. [CheckCompact](CheckCompact.lean) proves norm continuity in each slot of a field product using the adjoint identities. Theorem `compact_cyclic` then shows that products smeared with compact tests have dense complex span on the vacuum.

For a Hermitian field polynomial $A$ supported in some bounded region, set

$$
y_A=A\Omega-\langle\Omega,A\Omega\rangle\Omega.
$$

Theorem `local_criterion` proves that the selected phase has a mass gap **if and only if one finite time $T>0$ works for every nonzero $y_A$**. Each polynomial may have its own support radius. The bound $360R$ proves this only when the radii are bounded together.

In particular, `gapless_local` proves that without a gap, every $T>0$ admits a nonzero $y_A$ with $\|U(t)y_A-y_A\|\leq\|y_A\|/2$ for every $0<t\leq T$. Such a vector requires radius greater than $T/360$, even for simultaneous norm limits in `localPairs`.

The continuum arguments above use the Wightman axioms of the public reconstruction. The missing estimate is a common time bound for the Wilson dynamics at all radii.

## Spectral clauses

[CheckEnergy](CheckEnergy.lean) defines the closed energy set using the supports of the time marginals of all vector measures. In each reconstruction, the vacuum contributes zero and the spectrum is nonnegative. Theorem `energies_gap` proves that an empty open interval above zero is equivalent to the projection criterion. No condition on the upper endpoint is needed.

The trace test excludes every finite Wick profile, including the empty sum. Given linearity of a grade-four insertion, this implies that the centered trace label is nonzero. Faithfulness then rules out a one-dimensional Hilbert space. Theorem `positive_level` produces a strictly positive energy without assuming that the trace acting on the vacuum is nonzero. The October interface requires `TraceLinear` separately. The [November trace test](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean#L177-L198) includes it as `linearInsertion`.

[Jaffe and Witten, §4](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6)
also require the supremum of the admissible gap widths to be finite.
[SpectralMass](../../../math/SpectralMass.lean) proves that these widths
are bounded above exactly when a positive spectral value exists.
[CheckMass](CheckMass.lean) proves that this finite, positive supremum
formulation is equivalent to the spectral clauses of
`UnsolvedTargets.massGap`. For the reconstructed Hamiltonian the supremum
is then the least positive spectral value. This allows continuous spectrum
at the endpoint. The existence of an empty interval remains to be proved.

## Hamiltonian and ground state

[CheckHamiltonian](CheckHamiltonian.lean) constructs the self-adjoint generator $H$ of the reconstructed time evolution. The public spectral representation uses $e^{itE}$. The inverse translation therefore matches the convention $U(t)=e^{-itH}$ in [Stone](../../../math/Stone.lean).

Theorem `generator_spectrum` identifies the closed energy set with the real numbers $r$ for which $H-r$ has no bounded inverse from the Hilbert space into the operator graph. This includes continuous spectrum. [StoneSupport](../../../math/StoneSupport.lean) proves the identification by estimating the motion relative to $e^{-itr}$. Spectral mass near $r$ supplies arbitrarily slow relative motion. An empty neighborhood gives a lower bound on $\|(H-r)x\|$ on the full domain, hence a bounded inverse by self-adjointness.

Theorems `vacuum_ground` and `unique_ground` prove $\ker H=\mathbb C\Omega$. A one-dimensional kernel still allows positive spectral values accumulating at zero.

## A sufficient test involving only the stress tensor

[CheckStressGap](CheckStressGap.lean) proves `matched_of_stress`.
For each group it suffices to find one matched refinement on which the
sum of the reflected diagonal two-point functions of the Ward tensor
converges exponentially to its limit. The [argument](ROADMAP.md#local-stress-correlations)
uses reflection positivity, the operator product expansion, rotations
and the translation Ward identity. The existence of a strictly positive
rate in this test is open.

## Project target

[CheckOctober](CheckOctober.lean) instantiates `UnsolvedTargets.massGap` with the spectrum of this Hamiltonian on a Wilson hierarchy. Each witness carries its actual lattice family, volume sequence, refinement and continuum properties. Theorem `october_iff` reduces the target to a nonzero excitation and a common time for the selected phase of one such witness per compact simple group. The October existence theorem supplies the hierarchies. The two further conditions are explicit premises of `october_from_construction`.

## November specification

[CheckNovember](CheckNovember.lean) connects the target to the
[November public definitions](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills).
[CheckScale](CheckScale.lean) proves a conditional reduction using a bounded
cube test along a trajectory. The construction and the required estimate
remain inputs. [The roadmap](ROADMAP.md) describes the open steps.

## Verification

Run the relevant command from the `lean` directory. The script uses this
project's toolchain and builds the public definitions in a temporary directory.

```sh
bash problems/math/yang-mills/check.sh /path/to/OpenAI-YM-20261028
bash problems/math/yang-mills/check.sh /path/to/OpenAI-YM-20261104
```

The October run checks eleven local modules. The November run checks 49,
including ten common modules, the new U18 statement and an axiom audit.
Use the [pinned November release](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317).
[matching.py](matching.py) verifies a digest of the 330 original interface
modules and their dependencies outside Mathlib and prepares temporary
copies. Lean 4.33 needs five small proof-script changes to the Lean 4.32
release. Four remove redundant tactics and one identifies the nonzero
summand explicitly. They leave definitions and theorem statements intact.

The checks import the public definitions. They do not import the challenge
placeholders or replay the full upstream proofs. Theorems using
`MatchingExistence` take the exact type of the released matching theorem
as a hypothesis. The target itself contains no such hypothesis.
