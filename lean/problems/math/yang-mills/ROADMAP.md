# Yang–Mills mass gap

**The continuum mass gap remains open.**
The missing estimate is exponential suppression of long-distance
fluctuations for at least one matched construction per group. Below
are sufficient conditions on [finite boxes](#a-sufficient-estimate)
and [one stress correlation](#local-stress-correlations). No such
estimate has been proved for a matched run.

The [registered statement](UnsolvedTargets.lean) uses the matching interface.
OpenAI's [matching theorem](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/Comparators/Matching/Solution.lean)
supplies a matched construction for each group. Our local checks express
this external result as `MatchingExistence`. The open issue is a gap for
a matching construction. Neither the existence theorem nor matching
by itself gives a long-distance bound.

## A sufficient estimate

For each compact matrix group with simple nonabelian Lie algebra, find
one perturbatively matched Wilson construction with the following property. Write
$d_N$ for the inverse lattice spacing and $P(q)$ for the Haar probability
integral of the Wilson Boltzmann weight on a periodic four-dimensional
cube of side $q$ lattice units. Use the **same** bare coupling
$\beta(N,m)$ for both cubes.

There must be a positive integer $S$ such that for arbitrarily large
period indices $m$, and for arbitrarily large cutoff indices $N$ at
each such $m$, some positive integer $n\le S d_N$ satisfies

$$
74 P(2n)^{16}\le 75 P(4n).
$$

The successful $n$ may depend on both indices. The bound $S$ must be
independent of both. A fixed-cutoff computation or a bound limited to
strong coupling leaves this obligation open.

In [CheckScale](CheckScale.lean), `Reflected.BoundedCubeTest` states
these quantifiers. In [CheckMatched](CheckMatched.lean),
`Reflected.matched_of_one_test` proves the implication for one matched
construction per group. A proof for all matched runs would also suffice
by `Reflected.matched_of_test` and the public matching theorem.

## Checked proof path

| Step | Lean result |
| --- | --- |
| Recover the public Wilson action and its transfer identities in all four directions | [CheckRectangle](CheckRectangle.lean), `Rectangle.square` and `Rectangle.transfer` |
| Propagate a deficit of at most $1/75$ to exponential decay on larger even cubes | [WilsonBootstrap](../../../math/WilsonBootstrap.lean), `Transfer.exponential`, and [WilsonChain](../../../math/WilsonChain.lean) |
| Identify the doubled-time integral with the rectangular torus | [CheckTorus](CheckTorus.lean), `Rectangle.doubled_time` and `Rectangle.shortfall_axial` |
| Derive exponential decay in the physical period with rate $\log(300/299)/(4S)$ | [CheckScale](CheckScale.lean), `Reflected.test_exponential` |
| Pass the estimate through the volume refinement and exclude an open interval above zero in the reconstructed Hamiltonian spectrum | [CheckPartition](CheckPartition.lean), `Reflected.partition_select`, and [CheckNovember](CheckNovember.lean) |

The displayed rate bounds a partition error. The spectral argument
chooses a separate positive gap. The conditional proofs were checked in
a Lean session using the public definitions. The axiom audits allowed
only `propext`, `Classical.choice` and `Quot.sound`. File-by-file builds
and the upstream proof replay are separate verification tasks.

## Alternative for multiple sectors

The public simplicity condition on the Lie algebra allows disconnected
groups. A partition ratio sensitive to vacuum multiplicity could be too
restrictive. Taking a time difference cancels contributions of equal energies.
Keep all three spatial sides at $4L$ and write $Z(t)$ for the partition
integral of time length $t$. For $0<s<L$ consider

$$
\frac{Z(2L-2s)Z(2L+2s)-Z(2L)^2}{Z(4L)}.
$$

1. [WilsonCurvature](../../../math/WilsonCurvature.lean) proves the
   abstract kernel estimate `shifted_estimate` for even shifts and
   `bend_mono` for comparing shifts. [WilsonPath](../../../math/WilsonPath.lean)
   proves composition of adjacent intervals and the empty-interval identity.
2. [CheckWindow](CheckWindow.lean) identifies the determinant with
   the kernel expression and bounds the fourth power of an opposed
   Wilson correlation of a time difference by 16 times two four-copy
   integrals times the **square** of this determinant. The shift $s$
   is even. See `Rectangle.shifted_bound` and `Rectangle.shifted_fourth`.
   The determinant is nonnegative and nondecreasing in $s$.
3. [WilsonSlide](../../../math/WilsonSlide.lean) proves log-convexity
   of the translated fourth moments. [CheckSlide](CheckSlide.lean)
   bounds all intermediate translates by their endpoint moments.
   `Rectangle.steps_fourth` controls a shift of $ns$ using the
   determinant at $s$ with a factor of $n^4$ in the fourth-power bound.
   In particular $s=2$ is independent of lattice spacing.
4. [CheckBend](CheckBend.lean) carries this estimate through the ordered
   limits to a matched continuum refinement. Write $4L=P_m d_N$, where
   $P_m$ is the physical period. The remaining sufficient estimate is

   $$
   d_N^2\left|\frac{Z(2L-4)Z(2L+4)-Z(2L)^2}{Z(4L)}\right|
   \le K e^{-\alpha P_m}.
   $$

   The constants $\alpha,K>0$ may depend on the group and run. The
   bound is needed for arbitrarily large $m$ and, at each such $m$,
   arbitrarily large $N$. All four integrals use the same bare coupling.
   See `Reflected.ExponentialBend` and `Reflected.matched_of_one_bend`.
   `Reflected.gapless_bend` gives a necessary divergence along each
   refinement with positive energies below a specified rate.

## How small can a successful box be?

[CheckRates](CheckRates.lean) proves two bounds without assuming a gap.
For a realizing construction let $E$ be the smaller of the shortfall
from [CheckPartition](CheckPartition.lean) and the square of the
scaled determinant above.

* On any refinement containing a positive energy $x$, for every $R>x$
  and fixed $K$, eventually $E>K\exp(-2RP_m)$ in the ordered limit.
  The converse bound on a cofinal set excludes the full open interval
  $(0,R)$. The proof uses [WilsonSubdivision](../../../math/WilsonSubdivision.lean)
  to test a dense set of rates at integer lattice displacements.
* Some finite $R>0$ works for the lower bound with $K=1$ across all
  sufficiently large periods and all sufficiently fine cutoffs at
  each such period. Otherwise a diagonal sequence of periods would
  select a refinement with no positive energy, contradicting the
  nontriviality theorem.

It follows that there is a constant $a>0$ depending on the run such that
every successful two-cube test at these periods and cutoffs has $n>a d_N$.
See `Reflected.cube_floor` and [WilsonRates](../../../math/WilsonRates.lean).
The unresolved direction is to **find** a successful test with
$n\le S d_N$ along the required sequences. The lower bound does not
assert that the test ever succeeds.

[CheckCutoff](CheckCutoff.lean) gives the same obstruction in terms of
the bare Wilson coefficient. If $b=2 b_0>0$ is the slope in the public
normalization, every fixed $0<c<1/b$ eventually satisfies
$\exp(c\beta(N,m))<n$ for every successful test. The proof checks that
the measured slope and the slope in the renormalization group history
coincide. It gives no bound between the two leading exponential scales
that could control a subleading factor growing with $N$.

## Local stress correlations

The translation Ward identity represents derivatives of a correlation
by integrals with one additional stress tensor insertion. A first step is
to control the other insertions independently of their separation.
[CheckGrade](CheckGrade.lean) identifies every grade-zero field with a
multiple of the unit in the physical table. It uses the Maxwell polynomial
weights and the ultraviolet coordinate map.
[CheckUniform](CheckUniform.lean) then applies the operator product
expansion to a single insertion at its own centre. The remainder bound
is uniform over separated spectators. Removing the scalar term gives
by induction a bound on each fixed Wilson mixture correlation throughout
the set of configurations with a fixed positive minimum separation.

[CheckForm](CheckForm.lean) passes reflection positivity for every finite
real combination of positive-time words through both limits. Applying
[WilsonForms](../../../math/WilsonForms.lean) to `EuclideanData.flow`
gives complete monotonicity for each diagonal correlation and a backward
estimate for mixed ones. If the latter are bounded by $K 32^{-n}$ between
$9nd$ and $10nd$, their value at $8nd$ has absolute value at most
$(K+M)2^{-n}$, where $M$ bounds the mean of the two diagonal values
at zero. This estimate still needs a bound in the later interval.

[CheckHalf](CheckHalf.lean) considers an insertion at time $t>0$
followed by a shift of $s\ge 0$. If the remaining fields lie behind the
reflection plane, the squared change of the real part is bounded by
$M(Q(2t)-Q(2t+s))$. Here $Q$ is the reflected two-point function of the
single insertion on the time axis and $M$ bounds the reflected norm
squared of the remaining word. For fixed fields and a fixed minimum
separation from each other and the plane, $M$ can be taken uniform.
The proof gives convergence of $Q$ and vanishing of the change without
assuming a gap. The stronger estimate `Fast` requires an exponential rate.

[CheckDirection](CheckDirection.lean) extends the one-dimensional
estimate to arbitrary positions in a half-space. For each pair of
parallel rays choose a single tilted frame in which a fixed displacement
from the first ray to the second becomes temporal. Both rays still
advance in that frame. The qualitative bound there suffices for the
comparison at infinity. Consequently the exponential rate is needed
only along the original axis. The same argument in a rotated frame
applies to an arbitrary fixed separating plane.

[CheckStress](CheckStress.lean) defines a scalar $S(r)$ by summing the
16 reflected diagonal two-point functions of the Ward tensor at time
separation $r$. It is nonnegative and decreasing with a finite limit
$b$. The estimate `StressTail` is equivalent to
$S(2t)-b\le A^2\exp(-2\alpha t)$ for $t\ge 1$.
Every component decrease is bounded by the total decrease. Rotation
covariance and linearity give oscillation bounds for every component
across each fixed separating plane. Establishing the rate for this
scalar remains open.

[CheckReturn](CheckReturn.lean) applies the mixed estimate to a pair
of words on one side of a plane and a third word on the other. When
the groups have at least $8nd$ of spare separation in a fixed direction,
a $K32^{-n}$ bound on the difference after translating the third word
by $t$ in that direction, $nd\le t\le 2nd$, gives a $(M+K)2^{-n}$
bound before translating it. The constant $M$ is uniform in the
positions subject to the separation and field-list conditions.

[CheckShell](CheckShell.lean) now handles a stress insertion on the
entire shell $L/16\le |x|\le L/8$ between two fixed clusters at distance
$L$. In each of the eight directions in
[WilsonShell](../../../math/WilsonShell.lean), displace the far cluster
until both clusters are behind the separating plane. Apply the stress
estimate and move the far cluster back. Two comparisons suffice to
reach a common reference point. For $\alpha>0$, the scalar hypothesis
`StressTail` gives an oscillation bound with rate $\alpha/1000000$
independent of both lists of fields. Only the prefactor and the lower
cutoff on $L$ depend on the cluster data.

[CheckWard](CheckWard.lean) derives simultaneous translation of any
nonempty group of insertions from the public single-insertion identity.
[WilsonPatches](../../../math/WilsonPatches.lean) splits a smooth cutoff
into pieces that isolate one point at a time. The summed flux is the
directional derivative for moving all points of the group together.
[WilsonFlux](../../../math/WilsonFlux.lean) proves cancellation of a
constant against a cutoff derivative, absolute integrability, and the
exact $L^3$ scaling of its $L^1$ norm.

[CheckTransport](CheckTransport.lean) applies the identity to the
negative-time group of a reflected correlation $Q_w(L)$ of a nonempty
word $w$. For large $L$, the scalar hypothesis gives
$|Q'_w(L)|\le B_w L^3\exp(-\alpha L/1000000)$. The estimate controls
products of any finite length. It requires no decay input for composite
operators other than the specified Ward tensor.

[CheckStressGap](CheckStressGap.lean) combines this with the mean value
theorem in [WilsonSlope](../../../math/WilsonSlope.lean) to establish
a common sampling interval for the entire family of reflected products.
The replica argument transfers the bound to the selected phase. For the
same matched model, `MatchedModel.stress_gap` excludes all energies in
$(0,\alpha/4000000)$. The constants are sufficient bounds and need not
be optimal. `matched_of_stress` asks for one such model per group.
The open step in this proof path is the positive rate for $S(r)$.

[CheckEnergyDensity](CheckEnergyDensity.lean) reduces the test further.
Only the reflected time-time component $Q(r)$ of the same Ward tensor is
needed. A cone of unit vectors with time projection at least $3/4$
suffices for [polarization](../../../math/WilsonPolarization.lean).
For a fixed spectator, rotate the time-time estimate through this
cone and recover all the tensor entries, using symmetry. Taking the
corresponding reflected spectator for each entry gives the full
stress test with half the exponent. Thus $Q(r)-Q(\infty)=O(e^{-\alpha r})$
with $\alpha>0$ would exclude $(0,\alpha/8000000)$ in the selected
spectrum. The observable is local and evaluated at a single spatial point.

[CheckDensity](CheckDensity.lean) identifies the reflected energy
density with the ordinary time-time two-point function in the Wilson
mixture. The Wick factors cancel for this component. The common
physical adjoint and multilinearity remove any dependence on the
choice of microscopic representative. Reflection positivity now holds
for finite combinations of insertions at arbitrary positive times
and spatial positions.

[CheckAngular](CheckAngular.lean) expands the rotation of both
stress insertions. Translation, inversion and permutation let us
exchange the two index pairs at fixed separation. Differentiating
the four-index rotation formula by [WilsonSpin](../../../math/WilsonSpin.lean)
then gives the coefficient four in the infinitesimal identity.

[CheckPower](CheckPower.lean) proves an unconditional estimate on each
matched limit. Let $Q(r)$ be the reflected energy-density correlation and
$b=\lim_{r\to\infty}Q(r)$. For $0<r\le s$,
$
0\le Q(s)-b\le(r/s)^6\,(Q(r)-b).
$
In particular, doubling the separation reduces the remaining excess by
at least a factor of 64. This gives a power law. The gap criterion needs
an exponential rate.

Write $F(x)$ for the corresponding two-point function off the axis and
$X=-Q'$, $W=Q''$, $K=-\Delta_{\rm space}F$, $J=\Delta_{\rm space}^2F$
on the axis. The derivative insertion and divergence laws give
conservation. [WilsonLaplace](../../../math/WilsonLaplace.lean) combines
it with the angular identity to give $rK=7X$ and $rJ=-9K'$.
[WilsonJet](../../../math/WilsonJet.lean) preserves positivity under
differentiation of both arguments. [WilsonGram](../../../math/WilsonGram.lean)
uses finite combinations to bound the pairing of a time derivative
with a spatial Laplacian integrated along a finite time interval.
[WilsonRadial](../../../math/WilsonRadial.lean) uses that inequality to
improve any uniform bound $W\ge uK$ with $u\ge0$ to
$W\ge (2+7u)K/9$. Starting at zero gives $W\ge K$ in the limit.
[WilsonPower](../../../math/WilsonPower.lean) supplies all of these
hypotheses from the conserved tensor and reflection positivity. No
spectral gap or particular value of the plateau is assumed.

## Verification checkpoint

The public interfaces are pinned to the
[October release](https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464)
and [November release](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317).
`NovemberExistence` is an explicit input with the release theorem's type.
The upstream comparator proof has not been replayed locally. Keep the
challenge placeholder out of the imports.

The matching verification imports 330 pinned modules from the release.
The local audit checks the Wilson modules, the closed problem statement
and the public matching module, including private and generated proofs.
It allows only `propext`, `Classical.choice` and `Quot.sound`.
See the [verification instructions](README.md#verification) for the build
commands and the compatibility changes for Lean 4.33.
