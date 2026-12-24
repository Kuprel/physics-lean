# What remains for U23

The [combined roadmap](HolographyAndClocks.md) joins the four-dimensional
comparison to the clock and gravity tests.

The [roadmap table](../refactor-plan.md#u23-roadmap-for-adscft) tracks eight
stages. Stage 8 asks a further question about the origin of gravity. The [open problem](../todo.txt) asks for the physical theories
at every matched finite rank and coupling. The
[Lean predicate](../lean/math/UnsolvedTargets.lean) specifies how supplied
vacua, time evolutions, observables and normalized source functionals
must match. Satisfying that predicate for particular model inputs
leaves the construction and comparison of the physical theories open.

The strategy is to find a physical quantity on both sides, calculate
it independently and use any discrepancy to test which part of the
description needs changing. The first example measures the strength
of a transition in which a state loses a small amount of charge.
The geometrical starting point is a moving hole in a circular droplet.
The finite-rank model replaces the localized circle with a
[missing orbital](Vacancy.md). The field-theory calculation uses
a matrix oscillator. [Multiple paths](VacancyWords.md) agree on the
same far-field amplitudes. At [finite height](FiniteHeight.md) a
charge-dependent signal survives calibration.

A second test goes beyond free dynamics. A [cyclic spin chain and a
rotating string](BMN.md) predict the same two leading energy coefficients
and the first correction in inverse charge. The two-loop term survives
a check that distinguishes different local interaction rules.
With [mixing between pairs](BMNModes.md), one unitary rotation
aligns the matrices through the first correction at fixed bandwidth.
The rotation uses both calculated interactions. On the entire
[two-loop ring](BMNFull.md), reversing the order of limits changes
the first correction. The [scattering test](BMNBethe.md) identifies
the extra phase needed to match the string correction within a
one-parameter family of proposed equations. At weak coupling the
[third particle coefficient](BMNThree.md) instead selects the rule
with the extra phase switched off through this order. The
[coupling-dependent BES phase](BMNBES.md) preserves that coefficient
while recovering the string correction. Its leading effect on the
energy changes continuously between the limits. The [fourth
coefficient](BMNFour.md) agrees for every allowed mode on five
or more letters. On four letters the [sum over virtual particles](BMNWrapping.md)
supplies a separate correction required for agreement. The
[diagram calculation](BMNDiagrams.md) fixes the first dressing
coefficient without using a string energy.

A parallel test asks whether [counting states](ThermalCircle.md)
reproduces [black hole thermodynamics](BlackHole.md). In one
charged spherical family even the states compatible with just
[three clock probabilities at known radii](ClockEntropy.md) give
the leading quarter-area coefficient. The geometry has a circle
lift involving BTZ. U23 specifies a different spacetime and theory.

An [exact reconstruction](EuclideanWord.md) starts with scalar data at
integer steps in imaginary time and produces states, real-time evolution,
bounded probes and normalized source amplitudes. It applies to a class
of theories specified by scalar tests. Constructing such data for the
two physical theories is still open.

The [axiom audit](../lean/checks/Audit.lean) permits only `propext`,
`Classical.choice` and `Quot.sound` on top of Lean's rules. Physical
choices enter through definitions and explicit hypotheses. A clean
axiom report certifies the proof dependencies. It cannot establish
that a model describes the two physical systems.

## What changed

At half charge and order two, let $M_N$ denote the matrix power,
$C_N$ the classical circular-hole prediction and $Q_N$ the prediction
after quantizing the hole position. Write $A_N$ for the additional
[centered vacuum calibration](AffineCalibration.md). Use the far-field
observable at finite $N$, then send $N$ to infinity.

| Comparison | Lean result | Meaning |
|---|---|---|
| [Classical error](../lean/checks/CheckFluxRank.lean) | $N(M_N-C_N)\to3/4$ | The leading disagreement scales as $1/N$. |
| [Quantized error](../lean/checks/CheckHoleMotion.lean) | $N^2(M_N-Q_N)\to1/8$ | Quantizing translations accounts for the entire first correction. |
| [Centered vacuum](../lean/checks/CheckDropletAffine.lean) | $N^r(M_N-A_N)\to0$ for every fixed integer $r\ge0$ under the bracket assumptions. | The residual is strictly positive at every rank divisible by four at exactly half charge. |
| [Orders 4–6](../lean/checks/CheckDropletCell.lean) | At half charge $N^2(D_4-1/N)$ goes from [$+1$](../lean/checks/CheckFluxSpacing.lean) to $-3$ under the occupied-orbital rule. | This matches the separately computed matrix prediction. |
| [Sharp circle at order two](../lean/checks/CheckCellBoundary.lean) | At half charge $E_N=M_N-A_N$ is eventually positive and $\log(E_N)/N\to(\log 2-1)/2$. | The nesting condition is the leading source of the error in this model. |
| [Two charge fractions](../lean/math/DropletCellGain.lean) | No scale factor depending only on $N$ and $q$ fits both powers at all sufficiently large ranks. | A vacuum rescaling alone cannot complete the match. |
| [Orbital vacancy](../lean/checks/CheckVacancyComparison.lean) | Exact signed far-field amplitude at every $2\le q\le k\le N$. | The state space changes. The harmonic polynomial and vacuum calibration stay fixed. |
| [One position measure](../lean/checks/CheckVacancyOrder.lean) | A common quadratic multiplier fits the matrix powers at charges six and five exactly for ranks 6 through 25. | From rank 26 no common positive measure works with monomial waves. |

Here $D_4$ is the [difference between successive weighted power
ratios](HoleProbes.md). A separate finite-rank test uses maximal
charge. At $N=k=4$ and $q=2$, the classical power vanishes,
the quantized power lies in $(0,1/16]$, the centered calibration gives
at most $1/15$, and the [orbital vacancy](../lean/checks/CheckVacancyPrediction.lean)
and matrix both give $10/123$.

## How to read the evidence

| Stage | Inputs and scope | Where to verify |
|---|---|---|
| 1 | Two independently defined oscillator Hilbert spaces. Time evolution is free. The exact result includes the closed trace fields and smooth compact time drives of the bounded graph blocks. | [Statement](../lean/math/FiniteHolographyStatement.lean), [proof](../lean/math/FiniteHolography.lean), [domain and source details](FiniteHolography.md) |
| 2 | A [D3 probe action](SphericalGiant.md), a binary two-circle family and the classical scalar prescription. The vacuum scale comes from a [reduced symplectic form](DropletEdge.md). | [Stationary probe and hole](../lean/math/FluxOrbit.lean), [calibrated comparison](../lean/math/FluxCalibrated.lean) |
| 3 | The hole can translate while the circle areas stay fixed and the total dipole vanishes. Choose holomorphic polarization and assign charge $N$ to the state at the center. The eigenstates and radial metric follow under these choices. | [Quantization](HoleMotion.md), [comparison](../lean/math/FluxQuantizedTest.lean) |
| 4 | Take fixed harmonic order $q\ge2$, fixed positive height and positive limiting charge fraction. The signed amplitude uses a fixed phase convention. The power allows arbitrary phases. | [Quantum readings](HoleProbes.md), [comparison](../lean/math/FluxProbeComparison.lean), [checks](../lean/checks/CheckHoleProbe.lean) |
| 5a | Represent the dipole and quadrupole brackets exactly and assign the disk inertia to the vacuum. This additional assumption has a polynomial realization. | [Derivation](AffineCalibration.md), [comparison](../lean/math/DropletAffineComparison.lean), [finite obstruction](../lean/math/DropletAffineStrict.lean) |
| 5b | Assume unit orbital capacity, occupied commutator powers and a free Gaussian center. This fixes the higher vacuum scales. The two-point data have a simultaneous realization. | [Calibration](CellCalibration.md), [all orders](../lean/math/DropletCellComparison.lean), [residual](CellBoundary.md) |
| 5c | Replace the localized hole by a vacancy in the filled levels $0,\ldots,N$. Use the whole-plane wave norm and require that restoring the independent translation oscillator preserves every superposition. Charge one vanishes. | [Assumptions](Vacancy.md), [realization](../lean/math/DropletVacancyIsometry.lean), [exact comparison](../lean/math/DropletVacancyComparison.lean), [obstruction for position measures](VacancyOrder.md) |
| 5d | Compare any finite path in the far field. Opposite signs suppress the equal-coefficient sum of the quartic and double quadratic amplitudes. | [Matrix entries and vacancy](VacancyWords.md), [checks](../lean/checks/CheckVacancyWords.lean) |
| 5e | Use both finite-height quantum instruments. Keep the intermediate states. At large finite height the cross-ratio recovers the charge difference even after independent gains. | [Derivation and numerical check](FiniteHeight.md), [Lean checks](../lean/checks/CheckHeight.lean) |
| 6a | Use the planar one- and two-loop exchange densities. Compare a positive mode of the two-impurity trace with the corresponding level-matched pair in the plane wave. | [Spectral interval](../lean/math/BMNError.lean), [coefficient comparison](../lean/math/BMNMatch.lean) |
| 6b | Keep the first curvature correction in a single circular polarization. Use the uniform gauge constraints and normal ordering. The particle coefficient of $g^2/J$ vanishes. Omitting the contact term spoils this cancellation. | [String derivation](../lean/math/BMNSphereSymbol.lean), [comparison](../lean/math/BMNCurvature.lean), [checks](../lean/checks/CheckBMN.lean) |
| 6c | Compress both dynamics to modes $0,\ldots,M$ and keep $M$ fixed. The rotated first corrections agree. The outgoing distributions satisfy a total variation bound. The linearized map has no square-summable column as the cutoff is removed. | [Pair scattering](BMNModes.md), [unitary map](../lean/math/BMNUnitaryMatch.lean), [time evolution](../lean/math/BMNDynamicsTime.lean), [checks](../lean/checks/CheckBMNModes.lean) |
| 6d | In the projected string model, let the pair count $L$ and charge $J$ grow. The predicted first energy correction survives exactly when $L^2/J\to0$. | [Joint limit](BMNCutoff.md), [criterion](../lean/math/BMNCutoffCharge.lean), [checks](../lean/checks/CheckBMNCutoff.lean) |
| 6e | Diagonalize the entire two-loop ring at fixed positive effective coupling. For isolated modes the reversed limit adds $g^2n^4/(2J)$. No growing sharp pair cutoff repairs it for $0<gn^2\le4$. | [High modes](BMNFull.md), [orders of limits](../lean/math/BMNFullOrders.lean), [checks](../lean/checks/CheckBMNFull.lean) |
| 6f | At every $J\ge2n>0$, both scattering rules have a unique root. Including the full AFS phase lowers the energy for every positive coupling and gives the string correction. The phase is an input. | [Derivation](BMNBethe.md), [sharp test](../lean/math/BMNBetheMatch.lean), [checks](../lean/checks/CheckBMNBethe.lean) |
| 6g | Let $0\le d\le1$ be the strength of the AFS phase. At fixed $J$, the three-loop particle energy selects $d=0$, while the string curvature at large $J$ requires $d=1$. On four letters the competing cubic coefficients are 336 and 264 in powers of $t=\lambda/(16\pi^2)$. | [Two operators](BMNThree.md), [higher-order robustness](../lean/math/BMNThreeRobust.lean), [checks](../lean/checks/CheckBMNThree.lean) |
| 6h | With one BES phase, the four-letter coefficient is 336 and the string coefficient at $g=n=1$ is $-2$. The intervening energy fraction identifies the limiting microscopic coupling as $J$ grows and $g$ tends to zero. | [Calculation](BMNBES.md), [two limits](../lean/physics/BMNBESDual.lean), [identification](../lean/physics/BMNBESIdentification.lean), [checks](../lean/checks/CheckBMNBES.lean) |
| 6i | For every $J\ge3$ and $0<2n\le J$, fourth-order agreement between the chiral particle operator and the scattering equation holds exactly for $\beta=4\zeta(3)$. | [Calculation](BMNFour.md), [comparison](../lean/physics/BMNFourMatch.lean), [five-letter spectrum](../lean/math/BMNFourExample.lean) |
| 6j | At $J=2$, the virtual-particle integrals sum to $324+864\zeta(3)-1440\zeta(5)$. Adding this to the asymptotic energy reproduces the fourth coefficient from the cyclic operator. | [Calculation](BMNWrapping.md), [integrals](../lean/physics/BMNWrapWorldsheet.lean), [agreement](../lean/physics/BMNWrapAgreement.lean), [checks](../lean/checks/CheckBMNFour.lean) |
| 6k | Two particle diagrams independently fix $\beta=4\zeta(3)$. Their finite master integrals have the same limit, and its value cancels from the prediction. | [Derivation](BMNDiagrams.md), [coefficient](../lean/physics/BMNDiagramCoefficient.lean), [prediction](../lean/physics/BMNDiagramPrediction.lean), [dependency check](../lean/checks/CheckBMNDiagram.lean) |
| 7a | All separated vacuum words of positive contractions fix a cyclic theory. Each finite list has an explicit dimension bound. Exact equality gives the matching unitary and all normalized smooth sources. | [Construction](EuclideanWord.md), [dictionary](../lean/math/EuclideanWordDuality.lean), [cutoffs](../lean/math/EuclideanWordCutoffs.lean), [checks](../lean/checks/CheckEuclideanWord.lean) |
| 7b | Two levels give opposite instantaneous return probabilities even as every separated record approaches agreement exponentially fast. | [Probability](../lean/math/EuclideanWordInterference.lean), [uniform obstruction](../lean/math/EuclideanWordPrecision.lean) |
| 7c | If every separated amplitude converges as a regulator is removed, the response to every smooth compactly supported source converges. No rate, common modulus or limiting system is assumed. The two-level smooth responses share one limit. | [Argument](EuclideanWord.md#smooth-sources-survive-the-limit), [theorem](../lean/math/SmoothedLimit.lean), [checks](../lean/checks/CheckSmoothedLimit.lean) |
| 7d | Two families of cyclic systems need not converge. If their separated amplitudes approach each other, so do their responses to every smooth compactly supported source. With regular limiting tables the converse also holds. | [Argument](EuclideanWord.md#smooth-sources-survive-the-limit), [theorem](../lean/math/SmoothedLimitAgree.lean), [checks](../lean/checks/CheckSmoothedLimit.lean) |
| 7e | Wilson's lattice gauge theory with any compact gauge group, finite spatial graph and coupling $\beta\ge0$ gives an admissible table at every spacing. It equals the transfer-matrix correlation function. Converging lattice tables give converging smooth responses. Convergence is not proved, and fermions and scalars are absent. | [Argument](EuclideanWord.md#lattice-gauge-theory-supplies-tables), [operator](../lean/math/EuclideanWordKernel.lean), [theorem](../lean/math/EuclideanWordLattice.lean), [checks](../lean/checks/CheckEuclideanWordLattice.lean) |
| 7f | U(1) and SU(2) lattice gauge theory on a circle in two spacetime dimensions converge as the spacing goes to zero. Every separated table tends to the continuum table, in which flux costs energy proportional to its Casimir, and every smooth response converges. Two Wilson-loop probes obey the [area law](../lean/math/EuclideanWordFluxArea.lean). For SU(2) the flux form of the lattice transfer matrix is taken as given here and derived in row 7j. Gluons do not propagate in two dimensions. | [Argument](EuclideanWord.md#two-dimensional-gauge-theory-has-a-continuum-limit), [Bessel limits](../lean/math/EuclideanWordBessel.lean), [theorem](../lean/math/EuclideanWordFlux.lean), [checks](../lean/checks/CheckEuclideanWordFlux.lean) |
| 7g | For U(1) on one spatial link, the Fourier series is a unitary map from the flux model onto Wilson's lattice theory. It matches the vacua, intertwines the transfer operators and carries each flux probe to its Wilson-loop partner. The flux form of the transfer matrix is derived, so Wilson's own tables converge to the continuum theory and obey the area law. | [Argument](EuclideanWord.md#two-dimensional-gauge-theory-has-a-continuum-limit), [theorem](../lean/math/EuclideanWordAbelian.lean), [checks](../lean/checks/CheckEuclideanWordAbelian.lean) |
| 7h | For U(1) on a spatial circle of $L$ links, with the temporal links integrated as in row 7e, the powers of the holonomy diagonalize Wilson's transfer operator for every law of the temporal links. Every positive ground state is constant. The holonomy modes map the flux model isometrically into Wilson's theory, so its tables equal the flux tables with factor $(I_m/I_0)^L$. When $Ln/\beta\to\tau$ they converge to the continuum theory and obey the area law. Row 7j treats SU(2). Higher dimensions remain open. | [Argument](EuclideanWord.md#two-dimensional-gauge-theory-has-a-continuum-limit), [theorem](../lean/math/EuclideanWordLinks.lean), [checks](../lean/checks/CheckEuclideanWordLinks.lean) |
| 7i | For U(1) in the continuum, a sum over windings of the circle defines a second theory. Its transfer kernel is the winding sum $\sum_n e^{-(\theta'-\theta-2\pi n)^2/(2\tau)}$, a sum over classical solutions, and its probes are Wilson loops. Poisson summation equates the winding sum with the flux sum up to the factor $\sqrt{2\pi/\tau}$. That gives the bounds of the kernel, the eigenvalues $e^{-\tau m^2/2}$ and reflection positivity. The Fourier series is an exact dictionary with the continuum flux theory, so Wilson's lattice tables converge to the tables of the winding theory. On a torus the flux and instanton sums agree, exchanging $\tau$ and $4\pi^2/\tau$. For U(N) at large N the analogous sum is Gross and Taylor's string expansion, whose leading term on the torus is row 7l. | [Argument](EuclideanWord.md#winding-paths-give-the-continuum-theory), [theorem](../lean/math/EuclideanWordWinding.lean), [checks](../lean/checks/CheckEuclideanWordWinding.lean) |
| 7j | For SU(2) on a spatial circle of $L$ links, with Wilson's action in the defining representation and the temporal links integrated as in row 7e, the invariant measure on the unit quaternions is constructed from the four-dimensional ball. Wilson's weight multiplies each character $U_j(\mathrm{Re}\,g)$ by $c_{j+1}(\beta)/(\pi\beta)$, and the characters are orthonormal. The characters of the holonomy therefore diagonalize Wilson's transfer operator with normalized eigenvalues $(I_{j+1}/I_1)^L$, and a Wilson loop moves the spin by one half. They map the SU(2) flux model of row 7f isometrically into Wilson's theory, so its tables equal the flux tables. When $Ln/\beta\to\tau$ they converge to the continuum SU(2) theory and obey the area law $1/4+e^{-3\tau}\cos x\cos y/16$. SU(N) for $N\ge3$ and higher dimensions remain open. | [Argument](EuclideanWord.md#su2-from-wilsons-integral), [invariant measure](../lean/math/EuclideanWordSU2Haar.lean), [theorem](../lean/math/EuclideanWordSU2Links.lean), [checks](../lean/checks/CheckEuclideanWordSU2.lean) |
| 7k | The continuum SU(2) theory of row 7f is a free fermion on the circle. The fermion's wavefunctions are functions of the holonomy angle $\theta$ that are odd under the exchange $\theta\mapsto-\theta$ of the two eigenvalues $e^{\pm i\theta}$. Its transfer step is $e^{\tau/2}$ times the winding step of row 7i, placed between two projections onto odd functions. Its vacuum is $\sqrt2\sin\theta$, and its probes are the Wilson loops $(1+\cos x\cos\theta)/2$. Weyl's formula sends the character of spin $j/2$ to $\sqrt2\sin((j+1)\theta)$. This is an isometry that preserves the vacuum, the transfer step and the probes, so the fermion has the continuum SU(2) tables. With row 7j, Wilson's SU(2) lattice tables converge to the fermion's tables. By the method of images, the fermion's propagator is the winding kernel minus its mirror image. For U(N), row 7l writes the Casimir as the kinetic energy of $N$ free fermions with distinct momenta. The U(N) fermion dictionary itself remains open. | [Argument](EuclideanWord.md#su2-as-a-free-fermion), [theorem](../lean/physics/EuclideanWordSU2Fermion.lean), [checks](../lean/checks/CheckEuclideanWordSU2Fermion.lean) |
| 7l | At large $N$, continuum U(N) gauge theory on a torus becomes a theory of free strings, at leading order. Migdal's formula gives the partition function as a sum over highest weights $w_1\ge\dots\ge w_N$, each weighted by $e^{-tC_2(w)/(2N)}$. Here $t$ is the 't Hooft coupling times the area, and the Casimir $C_2(w)=\sum_i w_i(w_i+N-1-2i)$ is the kinetic energy of $N$ free fermions. Relative to its middle row, a highest weight is a charge $m$ and two Young diagrams $\lambda,\mu$. Then $C_2\ge(N/2)(m^2+|\lambda|+|\mu|)$, a bound uniform in $N$. Tannery's theorem gives the limit $\theta(t)\,P(e^{-t/2})^2$ for every $t>0$, where $\theta$ is the U(1) flux sum of row 7i and $P(x)=\sum_n p(n)x^n$. Conjugacy classes of permutations correspond to partitions, so $p(n)\,n!$ is the number of commuting pairs of permutations of $n$ sheets. These pairs are the monodromies of the $n$-sheeted covering maps of the torus, string worldsheets without branch points, each with area weight $e^{-nt/2}$. The square comes from the two orientations of the strings. Migdal's formula and Weyl's classification are taken as the definition of the continuum theory. Branch points, the torus corrections in $1/N$ and the sphere remain open. Row 7r treats higher genus. | [Argument](EuclideanWord.md#un-on-a-torus-at-large-n-is-a-theory-of-free-strings), [theorem](../lean/math/EuclideanWordStrings.lean), [checks](../lean/checks/CheckEuclideanWordStrings.lean) |
| 7m | The large-$N$ limit of row 7l is two free chiral bosons and a U(1) charge. Euler's product $\sum_\lambda x^{|\lambda|}=\prod_{k\ge1}(1-x^k)^{-1}$ writes the limit as $\theta(t)/\varphi(t/2)^2$, where $\varphi$ is the Dedekind product of the thermal circle. Each factor $1/\varphi(t/2)$ holds the oscillators of a free chiral boson, one for each column height, one boson for each orientation of the strings. Row 7i's duality between fluxes and instantons and the modular transformation of $\eta$ give an exact form of the limit in the dual variable $8\pi^2/t$. As $t\to0$ the limit grows like $\sqrt{t/(8\pi)}\,e^{2\pi^2/(3t)}$, the growth of a conformal field theory of central charge two. The order of limits is $N\to\infty$ first. | [Argument](EuclideanWord.md#the-string-limit-is-two-free-bosons), [theorem](../lean/math/EuclideanWordBosons.lean), [checks](../lean/checks/CheckEuclideanWordBosons.lean) |
| 7n | Gross and Taylor stated their expansion for SU(N). Its representations are the U(N) highest weights up to a common shift, and its Casimir is the U(N) Casimir minus the square of the U(1) charge over $N$. For $N=2$ the torus sum is the SU(2) theory of rows 7f, 7j and 7k at $\tau=t/4$. As $N\to\infty$ the torus partition function converges to $1/\varphi(t/2)^2$, the sum over covering maps of the torus in both orientations without the U(1) charge: Gross and Taylor's leading term itself. The uniform bound adds the Cauchy–Schwarz inequality for the subtracted square of the charge to the Chebyshev bound of row 7l. Rows 7z–7ac give the torus corrections to every order and count the monodromies of covers with simple branch points. The sphere remains open. Row 7r treats higher genus. | [Argument](EuclideanWord.md#sun-on-a-torus-at-large-n-keeps-only-the-strings), [theorem](../lean/math/EuclideanWordSUStrings.lean), [checks](../lean/checks/CheckEuclideanWordSUStrings.lean) |
| 7o | The free energies of the limits of rows 7l–7n are sums over connected worldsheets. For $b>0$, $-\log\varphi(b)=\sum_{n\ge1}\sigma(n)e^{-bn}/n$, where $\sigma(n)$ is the sum of the divisors of $n$. So the SU(N) free energy tends to $2\sum_n\sigma(n)e^{-nt/2}/n$, and for U(N) the charge adds $\log\theta(t)$. In Gross and Taylor's picture $\sigma(n)$ counts the subgroups of index $n$ in $\mathbb Z^2$, the connected $n$-sheeted covers of the torus, each with $n$ deck transformations. Rows 7p and 7q prove both counts. | [Argument](EuclideanWord.md#the-free-energy-counts-connected-worldsheets), [theorem](../lean/math/EuclideanWordConnected.lean), [checks](../lean/checks/CheckEuclideanWordConnected.lean) |
| 7p | Each subgroup of index $n>0$ in $\mathbb Z^2$ has unique generators of the form $(a,b),(0,d)$ with $a,d>0$, $ad=n$ and $0\le b<d$. Each divisor $d$ gives $d$ offsets, so there are $\sigma(n)$ subgroups. This supplies the numerator of row 7o. | [Argument](EuclideanWord.md#counting-sublattices), [theorem](../lean/math/EuclideanWordSublattices.lean), [checks](../lean/checks/CheckEuclideanWordSublattices.lean) |
| 7q | Lifting the plane through an arbitrary connected $n$-sheeted covering map of the torus recovers its subgroup of periods. This gives a bijection between the subgroups in row 7p and covers up to homeomorphism over the torus. Each cover has exactly $n$ deck transformations. The SU(N) and U(N) free-energy limits now sum over actual connected covers with weight $e^{-nt/2}/n$ per orientation, with absolute convergence for $t>0$. | [Argument](EuclideanWord.md#connected-covers-of-the-torus), [theorems](../lean/math/EuclideanWordCovers.lean), [checks](../lean/checks/CheckEuclideanWordCovers.lean) |
| 7r | At each fixed genus $g\ge2$ and $t>0$ the large-rank limit is $\theta(t)$ for U(N) and $1$ for SU(N). With the heat-kernel sum and Weyl’s product as inputs, every nonconstant highest weight has dimension at least $N$. The contribution above the limit lies between $e^{-t/2}N^{2-2g}$ and the torus contribution above the same baseline times $N^{2-2g}$ for $N\ge2$. The fundamental representation supplies the lower bound. | [Argument](EuclideanWord.md#adding-handles), [theorems](../lean/math/EuclideanWordGenus.lean), [checks](../lean/checks/CheckEuclideanWordGenus.lean) |
| 7s | For SU(N) at fixed $g\ge2$ and $t>0$, both $N^{2g-2}(Z_g-1)$ and $N^{2g-2}\log Z_g$ tend to $2e^{-t/2}$. The fundamental and its dual give this coefficient. Every other nonzero weight has dimension at least $N(N+1)/6$, which bounds the entire remainder by a multiple of the torus sum. The pair coincides at rank two. | [Argument](EuclideanWord.md#the-first-correction-for-sun), [theorems](../lean/math/EuclideanWordGenusFirst.lean), [checks](../lean/checks/CheckEuclideanWordGenusFirst.lean) |
| 7t | For every integer dimension $\Delta\ge2$, radial index and angular momentum, the global AdS₅ Klein–Gordon norm gives the same relative spectral coefficient as the four-dimensional conformal scalar kernel. The calculation includes the coincident roots at $\Delta=2$. | [Derivation](AdSCylinder.md), [theorems](../lean/math/AdSKleinGordon.lean), [checks](../lean/checks/CheckAdSKleinGordon.lean) |
| 7u | The absolutely convergent sum over every radial and angular level is the four-dimensional scalar two-point function for complex time ratio of norm below one. The equality includes coincident and antipodal angles. | [Derivation](AdSCylinder.md#summing-all-levels), [theorems](../lean/math/AdSCylinderSum.lean), [checks](../lean/checks/CheckAdSCylinderSum.lean) |
| 7v | The angular addition formula holds on the measured three-sphere. The vacuum and bulk packets have the same Gram matrix as the vacuum and $\Delta$-fold symmetric powers of free boundary packets. | [Construction](AdSCylinder.md#two-hilbert-space-constructions), [theorems](../lean/math/CylinderPowers.lean), [checks](../lean/checks/CheckCylinderPowers.lean) |
| 7w | One unitary on the closed scalar packet sectors intertwines the vacuum, global time, the entire Hamiltonian graph and the rank-one packet transitions. The normalized functional agrees for all finite lists of those transitions driven by compact smooth time profiles. | [Scope](AdSCylinder.md#time-and-sources), [theorems](../lean/math/CylinderDictionary.lean), [checks](../lean/checks/CheckCylinderDictionary.lean) |
| 7x | Two scalar clocks realize the calibrated homogeneous feedback test. Three boundary returns force the bulk return $601/625$. For input deviations of at most $1/1000$, the bulk prediction stays at least $16/625$ above the fixed-scale forecast. | [Assumptions](AdSCylinder.md#two-clocks), [theorems](../lean/physics/CylinderForecast.lean), [checks](../lean/checks/CheckCylinderForecast.lean) |
| 7y | At fixed integer dimension $\Delta\ge2$ the normalized Born probability $P$ gives the equal-time distance $\operatorname{arcosh}(2P^{-1/(2\Delta)}-1)$. Two labelled tables agree exactly when one global isometry of the sheet matches all their points. | [Derivation](AdSCylinder.md#recovering-an-equal-time-slice), [theorems](../lean/math/CylinderGeometry.lean), [checks](../lean/checks/CheckCylinderGeometry.lean) |
| 7z | The SU(N) torus partition function of row 7n has no $1/N$ term: $N(Z_N(t)-\varphi(t/2)^{-2})\to0$ for every $t>0$. Once $8(|\lambda|+|\mu|)\le N$ the Casimir is exactly $N(|\lambda|+|\mu|)+2c(\lambda)+2c(\mu)-(|\lambda|-|\mu|)^2/N$, where the content $c$ sums column minus row over the boxes. Transposing a diagram keeps its size and reverses its content, so the $1/N$ coefficient cancels. At the next order $N^2(Z_N-\varphi^{-2})\to t^2\varphi^{-1}\sum_\lambda c(\lambda)^2q^{|\lambda|}+t\varphi^{-2}\sum_{n\ge1}n\sigma(n)q^n>0$ with $q=e^{-t/2}$. Rows 7aa–7ac give every order and the reading by branched covers. U(N) remains open. | [Argument](EuclideanWord.md#corrections-on-the-torus), [theorems](../lean/math/EuclideanWordTorusCorrection.lean), [checks](../lean/checks/CheckEuclideanWordTorusCorrection.lean) |
| 7aa | The expansion of row 7z continues to every order. For $t>0$ and every $h$, $N^h\big(Z_N-\sum_{j<h}Z^{(j)}/N^j\big)\to Z^{(h)}$, and the remainder is at most $K_h/N^h$ for all $N\ge1$. Here $Z^{(j)}=\sum_{\lambda,\mu}q^{|\lambda|+|\mu|}p_j(c(\lambda)+c(\mu),|\lambda|-|\mu|)$ with $q=e^{-t/2}$, and $p_j(c,e)$ is the coefficient of $z^j$ in $\exp(-tcz+te^2z^2/2)$. Transposing both diagrams makes every odd coefficient vanish, so the expansion is in powers of $1/N^2$. It satisfies the predicate `evenExpansion` that U28 states for Wilson loops in four dimensions; U28 itself is not addressed. The expansion is asymptotic. No convergence in $1/N$ is claimed, and U(N) is not treated. | [Argument](EuclideanWord.md#every-order-on-the-torus), [theorems](../lean/math/EuclideanWordTorusSeries.lean), [abstract form](../lean/math/EuclideanWordTorusOrders.lean), [checks](../lean/checks/CheckEuclideanWordTorusOrders.lean) |
| 7ab | Let $H(n,k)$ be the number of tuples $(a,b,\tau_1,\ldots,\tau_k)$ of permutations of $n$ points with every $\tau_i$ a transposition and $aba^{-1}b^{-1}\tau_1\cdots\tau_k=1$. These are the monodromies of the $n$-sheeted covers of the torus with $k$ simple branch points. For all $n$ and $k$, $H(n,k)=n!\sum_{|\lambda|=n}c(\lambda)^k$. The proof does not use the characters of the symmetric group. It uses a trace on class functions, the cut-and-join identity with the Vandermonde product, and the independence of the products of power sums. Hence the content term of the $1/N^2$ coefficient in row 7z is $t^2\varphi(t/2)^{-1}\sum_nq^nH(n,2)/n!$, a count of covers with two branch points. What is counted are tuples of permutations. The passage to covering maps is proved only without branch points, in rows 7p and 7q. | [Argument](EuclideanWord.md#counting-branched-covers-without-characters), [count](../lean/math/EuclideanWordBranchedCovers.lean), [generating function](../lean/math/EuclideanWordBranchedCoversSeries.lean), [cut and join](../lean/math/EuclideanWordHurwitzCutJoin.lean), [checks](../lean/checks/CheckEuclideanWordBranchedCovers.lean) |
| 7ac | Rows 7aa and 7ab combine into the form Gross and Taylor gave to the expansion. With $w(n,k)=H(n,k)/n!$, for $t>0$ and every $j$, $Z^{(j)}=\sum_{n,m}q^{n+m}\sum_{2l\le j}\frac{(t(n-m)^2/2)^l}{l!}\frac{(-t)^k}{k!}\sum_{i\le k}\binom kiw(n,i)w(m,k-i)$ with $k=j-2l$. Each term is a pair of covers, one for each orientation, with $n$ and $m$ sheets and with $i$ and $k-i$ simple branch points, and $l$ further insertions weighted by $t(n-m)^2/2$. Odd orders vanish at each pair of sheet numbers. A geometric reading of those insertions, the connected covers and U(N) are not proved. | [Argument](EuclideanWord.md#every-coefficient-counts-pairs-of-covers), [theorems](../lean/math/EuclideanWordTorusGrossTaylor.lean), [checks](../lean/checks/CheckEuclideanWordTorusGrossTaylor.lean) |
| 8 | Change the quantum preparation and derive the curvature response. Predict the next detector probability through that geometry and check it directly in the quantum system. | [Quantum matter and gravity](QuantumGravity.md) |

The geometrical prescription is motivated by
[Lin, Lunin and Maldacena](https://arxiv.org/abs/hep-th/0409174).
The reduced boundary symplectic input comes from
[Maoz and Rychkov](https://arxiv.org/abs/hep-th/0508059).
The Lean proofs analyze equations under those physical choices.
They do not derive the ten-dimensional quantum theory.

## What would advance the table

**5. Test the physical origin and range of the exact match.** The
[projected vacancy](Vacancy.md) passed the test at
[half and three-quarters charge](../lean/checks/CheckVacancyComparison.lean)
with one observable. It also explains the other allowed far-field
transitions. A [direct contraction in matrix entries](../lean/math/MinorNorm.lean)
now explains the normalized matrix column and its signed numerator.
The light trace unit uses the existing vacuum norm calculation.

The [finite-height result](../lean/math/HeightForecast.lean) proves
that a path ratio loses charge information in the far field. The
quantum bulk and matrix definitions agree via the oscillator map.
The numerical program checks their finite expressions in separate
bases. It remains to derive the occupied-orbital and center rules
from the bulk theory and to control the full range of heights in Lean.

**6. Extend the coupling-dependent comparison.** For one pair, the
[comparison](BMN.md) includes a nonzero correction proportional to
$g/J$ and a zero coefficient of $g^2/J$. Here $g=\lambda/J^2$ and
$J$ is the background charge. The particle expansion is taken first
at fixed $J$. With a [finite band of pairs](BMNModes.md), repeated
scattering contributes a negative term quadratic in the cutoff to
the next energy coefficient. The [joint limit](BMNCutoff.md) identifies
the cutoff scale at which even the first correction changes. The
[full polynomial](BMNFull.md) also has a nonuniform limit. Both
[scattering rules](BMNBethe.md) reproduce the two-loop contact term.
The [third coefficient](BMNThree.md) from two published forms of
the particle operator rules out any constant strength between 0 and 1 for the extra
phase across both limits. A single [coupling-dependent phase](BMNBES.md)
passes both tests. The [four-loop calculation](BMNFour.md) also
selects the first dressing coefficient from the particle spectrum.
At length four the asymptotic scattering prediction fails. The
[finite-size contribution](BMNWrapping.md) repairs the discrepancy.
The [regulated particle diagrams](BMNDiagrams.md) independently
predict the coefficient. Further tests are to evaluate the common
finite integral itself and to control the first correction to the
large-coupling phase.

**7. Construct the physical systems.** At each finite $N\ge2$ and
matched coupling, construct type IIB theory on
$\mathrm{AdS}_5\times S^5$ with $N$ flux units and four-dimensional
$\mathcal N=4$ $SU(N)$ super Yang–Mills independently. Prove that a
unitary map matches vacua, dynamics and specified observables, and
prove equality of normalized generating functionals for every smooth
compactly supported source. The [cyclic reconstruction argument](../lean/math/VacuumDictionary.lean)
and [source comparison](SourceDictionary.md) give possible proof
strategies once their hypotheses hold for these systems. One can now
start with only [separated imaginary-time amplitudes](EuclideanWord.md)
for bounded positive probes. Smooth driving gives
[stable predictions](EuclideanWord.md#smooth-sources-survive-the-limit)
whenever those amplitudes converge as the regulators are removed.
Two regulated theories whose amplitudes
[approach each other](../lean/math/SmoothedLimitAgree.lean) make the
same smooth predictions in the limit, even if neither converges.
[Lattice gauge theory](EuclideanWord.md#lattice-gauge-theory-supplies-tables)
supplies admissible amplitudes at every spacing. In two dimensions those of U(1) and SU(2) on a circle
[provably converge](EuclideanWord.md#two-dimensional-gauge-theory-has-a-continuum-limit)
as the spacing goes to zero. For U(1) the Fourier series is an
[exact dictionary](../lean/math/EuclideanWordAbelian.lean) between
Wilson's lattice theory and the flux model, a small instance of the
unitary map that U23 asks for. The
[holonomy](../lean/math/EuclideanWordLinks.lean) extends it to a
circle of any number of links. For SU(2) the
[characters of the holonomy](../lean/math/EuclideanWordSU2Links.lean)
give the same dictionary, the first non-abelian case. In the continuum,
[windings of the circle](../lean/math/EuclideanWordWinding.lean)
build a second theory with the same tables: a gauge theory and a sum
over windings related by an explicit unitary map. For SU(2) the continuum
theory is also [a free fermion on the circle](../lean/physics/EuclideanWordSU2Fermion.lean),
whose propagator is the winding kernel minus its mirror image. For U(N)
on a torus, Migdal's partition function
[converges at large N](../lean/math/EuclideanWordStrings.lean) to a sum
over covering maps of the torus. That limit is the leading term of Gross
and Taylor's string expansion: a gauge theory that becomes a theory of
strings. Euler's product writes that limit as
[two free chiral bosons](../lean/math/EuclideanWordBosons.lean) and a
U(1) charge, with an exact modular form and the small-area growth of
central charge two. For SU(N), Gross and Taylor's own setting, the
charge drops out and
[only the strings remain](../lean/math/EuclideanWordSUStrings.lean).
Their logarithms
[sum over connected worldsheets](../lean/math/EuclideanWordConnected.lean),
with weight $\sigma(n)/n$ in degree $n$. The
[sublattice count](EuclideanWord.md#counting-sublattices) and
[classification of covers](EuclideanWord.md#connected-covers-of-the-torus)
explain the numerator and the symmetry factor. For
[higher genus](EuclideanWord.md#adding-handles) the contribution of
nonconstant weights vanishes at a rate fixed by the genus.
For SU(N), the fundamental and its dual give the
[first correction](EuclideanWord.md#the-first-correction-for-sun).
The next tests are to prove
convergence in more dimensions, to include the fermions and scalars of
the gauge theory, and to find a regulated version of the string theory
that also supplies amplitudes.

**8. Derive how quantum matter bends spacetime.** Start with a quantum
model whose inputs specify neither a bulk metric nor a gravitational
field equation. Recover a measurable change in curvature and use it to
predict the next measurement. [Compare the two predictions](QuantumGravity.md)
with the same detector and no adjustment to its calibration. This test
can start in a reduced model while stage 7 is open.
