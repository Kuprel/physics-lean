# Quantum dynamics from measurements separated in imaginary time

Take the vacuum amplitudes of all finite sequences of probes. The
amplitudes are complex numbers with their phases retained. Put at
least two units of imaginary time between probes. Under the scalar
tests below, these numbers determine a quantum theory on the states
accessible from the vacuum. The time unit is fixed.

[Lean constructs the state space](../lean/math/EuclideanWordReconstruct.lean),
its vacuum, measurements and [real-time evolution](../lean/math/EuclideanWordTime.lean).
For bounded positive probes that vary continuously in operator norm,
[agreement of the numbers](../lean/math/EuclideanWordDuality.lean)
is equivalent to the matching predicate used in
[U23](../lean/math/UnsolvedTargets.lean). The predicate includes
normalized responses to all smooth compactly supported sources.
Applying this to U23 would require deriving the numbers from each
physical theory, proving the tests and the agreement, and justifying
the observable and source classes. Spectator states outside the cyclic
space remain undetectable. A unitary can act freely on such states
when it preserves the unseen dynamics and probes.

## What the data have to satisfy

Write $T$ for a blank letter and $B_i$ for a probe letter.
In a [cyclic realization](../lean/math/EuclideanWordSample.lean) the blank
is $e^{-H}$, and $B_i=T A_i T$ with $0\le A_i\le 1$. Only the
discrete words are given. There is no real-time or zero-separation
measurement in the input.

For a table $s$ define the Gram form on finite superpositions by
$G(p,q)=\sum_{u,v}\bar p_u q_v\,s(u^{\rm rev}v)$.
Write $|p|=\sqrt{\operatorname{Re}G(p,p)}$ and let a letter on
the left of a superposition denote prepending it. The
[scalar tests](../lean/math/EuclideanWordData.lean) are

* $s(\varnothing)=1$ and $s(wT)=s(w)$.
* $G(p,p)$ is real and nonnegative. The real parts of $G(p,Tp)$
  and $G(p,B_i p)$ are nonnegative.
* $|G(p,Tq)|\le |p|\,|q|$ and
  $|G(p,B_i q)|\le |Tp|\,|Tq|$ for all finite superpositions.

Completing the Gram form removes all vectors of zero size. The first
bound represents $T$ as a positive contraction. If $Tx=0$, then $x$
is orthogonal to the vacuum and all words starting with $T$. The
second bound makes it orthogonal to all words starting with $B_i$
as well. Thus $x=0$. Symmetry gives dense range, so the matrix elements
between $Tp$ and $Tq$ [determine the unsmeared probe](../lean/math/EuclideanWordTransfer.lean)
without assuming a bounded inverse for $T$. Replacing $B_i$ in that
bound by $B_i-B_j$ gives a [sharp test](../lean/math/EuclideanWordVariation.lean)
for $\|A_i-A_j\|$.

The [fractional powers](../lean/math/EuclideanWordHeat.lean) $T^t$,
$t\ge0$, are strongly continuous even when zero lies in the spectrum.
The right derivative gives the self-adjoint, nonnegative Hamiltonian
on its full domain. The ground state has energy zero. Stone's theorem
gives the real-time group. A unitary matching the step matches this
group, and [the converse](../lean/math/EuclideanWordConverse.lean)
follows from uniqueness of the heat flow. The same construction
[gives cyclicity in real time](../lean/math/EuclideanWordCyclic.lean).
For the spatial setting of [source reconstruction](SourceDictionary.md),
even weak real tests in an arbitrarily short open time interval,
at all spatial positions, distinguish different admissible continuous
tables. This statement uses exact complex vacuum responses.

## Removing a cutoff

A finite list of words always has an [exact finite realization](../lean/math/EuclideanWordFinite.lean)
when the scalar tests pass. Count each blank once and each probe three
times, then add one for the vacuum. That is an upper bound on the
dimension. The [compression](../lean/math/EuclideanWordCompression.lean)
retains the intermediate states inside each probe. Conversely, exact
realizability of every finite list implies admissibility of the full
table. The finite realizations can differ from list to list.

The set of [admissible tables is compact](../lean/math/EuclideanWordCompact.lean)
for pointwise convergence. Compactness gives a common refinement for
all words. Different refinements can in principle disagree. To get a
unique limit, one sufficient test is that each amplitude is Cauchy on
one side and each difference across the theories tends to zero. A
uniform modulus of probe variation passes to the limit. When both
limits exist separately, [the discrepancy criterion](../lean/math/EuclideanWordCutoffs.lean)
is equivalent to exact matching of the limiting cyclic systems. This
avoids comparing the states of two different regulators directly.

## A warning about precision

Use two levels with energies $0$ and $m$, the first as vacuum.
Take the projection onto the equal superposition as the probe. Put
$r=e^{-m}$. Two adjacent probe letters have vacuum amplitude
$(1+r^2)/4$, which [identifies the energy](../lean/math/EuclideanWordAttenuation.lean)
exactly. On every word, regardless of length, the error relative to the
table with $r=0$ is at most $r^2$.

The first projection clicks with probability $1/2$. Given that click,
the probability of a second click after real time $t$ is

$$
\frac{\|A U(t) A\Omega\|^2}{\|A\Omega\|^2}.
$$

At $t=\pi$ this is [one for even $m$ and zero for odd $m$](../lean/math/EuclideanWordInterference.lean).
For $m=2n$ versus $2n+1$ all separated amplitudes nevertheless
[agree to every inverse power of $n$](../lean/math/EuclideanWordPrecision.lean),
even if the word depends on $n$. Exact reconstruction gives no
uniform error guarantee for this instantaneous measurement.
The two-level Hamiltonian and projection are mathematical choices.
They illustrate an obstruction that any proposed inference from
numerical agreement has to address.

## Smooth sources survive the limit

The warning concerns one instantaneous measurement. Responses to
smooth sources behave differently. Take a sequence of cyclic systems
whose bounded positive probes vary continuously in operator norm, and
suppose every separated amplitude converges along the sequence. Then
the normalized response to every smooth compactly supported source
[converges](../lean/math/SmoothedLimit.lean). The proof assumes no
rate, no common modulus of probe variation and no limiting system. If
a limiting cyclic system has the limiting table, the limit is its
response. If the limiting table passes the regularity test, it
reconstructs such a system.

The first step [averages the real-time evolution over a finite
interval](../lean/math/SmoothedLimitIntegral.lean). The average is a
continuous function of the step $T$ that vanishes at $T=0$, so
[polynomials in $T$ approximate it](../lean/math/SmoothedLimitPolynomial.lean)
with one error bound for every system. A time slice of the source
between two steps is a probe letter integrated against the source.
Words made of such [slice letters](../lean/math/SmoothedLimitWords.lean)
therefore have amplitudes that are
[iterated integrals of the separated table](../lean/math/SmoothedLimitTable.lean).
[Short time intervals](../lean/math/SmoothedLimitRiemann.lean) and the
[Dyson series](../lean/math/SmoothedLimitDyson.lean) give the key
estimate. For each tolerance, one finite superposition of slice words,
chosen from the source alone, reproduces the response of every such
system within that tolerance. Dominated convergence then carries the
limit through the iterated integrals, because every table entry has
modulus at most one.

In the two-level example the smooth responses for even and odd $m$
approach one common limit for every source. The return probability at
$t=\pi$ stays at one and zero. Only the smoothed predictions are
stable.

Two regulated theories need not converge at all. Suppose their
separated tables become [indistinguishable](../lean/math/SmoothedLimitAgree.lean)
entry by entry. Then their smooth responses also become
indistinguishable, because one finite superposition of slice words
approximates both families with the same tolerance. If both tables
converge to limits that pass the regularity test, the converse also
holds. Agreement of every smooth response then forces agreement of
every separated entry. For the even and odd two-level systems the
difference of the smooth responses tends to zero for every source.

## Lattice gauge theory supplies tables

Wilson's lattice gauge theory produces such tables at every lattice
spacing. Take any compact gauge group with a continuous unitary
representation, any finite spatial graph, any coupling $\beta\ge0$
and any probability law for the spatial links. The temporal links are
integrated with an invariant probability measure. One time step of the
lattice then acts on square-integrable functions of a spatial
configuration as an [integral operator](../lean/math/EuclideanWordKernel.lean).
Reflection positivity of the Wilson action makes this operator positive.
The positive ground state from the existing finite-volume Perron
argument bounds its norm by the leading eigenvalue $r$. Divide the
operator by $r$ and normalize the ground state. Continuous functions of
the spatial links with values in $[0,1]$ act by multiplication as
bounded positive probes. These choices form a quantum system of the
type used above.

Its table is the usual [transfer-matrix correlation
function](../lean/math/EuclideanWordLattice.lean). A single insertion
gives the ground-state expectation of the probe. The table is admissible
for every finite lattice. If the probes depend continuously on a
parameter, it also passes the regularity test. The smooth-source
results then apply. Whenever the lattice tables converge as the
spacing goes to zero, every smooth response converges. Whenever they
approach the tables of another regulated theory, the two make the same
smooth predictions.

The convergence itself is not proved. For four-dimensional gauge
theory it is the open problem of constructing the continuum theory.
The lattice here is purely bosonic. The fermions and scalars of
$\mathcal N=4$ super Yang–Mills are not included.

## Two-dimensional gauge theory has a continuum limit

In two spacetime dimensions the lattice theory on a spatial circle can
be followed all the way to zero spacing. A gauge-invariant state is a
function of the holonomy, the group element collected once around the
circle. The characters of the gauge group form a basis of such states,
and each carries a definite electric flux: an integer $m$ for U(1), a
spin $j/2$ for SU(2). One lattice time step with $N$ plaquettes across
the circle multiplies flux $m$ by $(I_m(\beta)/I_0(\beta))^N$, where
$I_m$ is a modified Bessel function. For SU(2) the factor of spin $j/2$
is $(I_{j+1}(\beta)/I_1(\beta))^N$. A Wilson loop around the circle
moves the flux up or down by one unit. This reduction of Wilson's
integral to fluxes is derived below, first for U(1) and then for SU(2).

The [flux model](../lean/math/EuclideanWordFlux.lean) builds the quantum
system directly in this basis. The transfer operator is diagonal. The
probe $(1+\cos(\Theta-x))/2$ of the U(1) holonomy $\Theta$ acts through
the flux shift; for SU(2) the probe is $(1+\cos x\cos\Theta)/2$. The
Bessel ratios lie between 0 and 1 by their
[integral formula](../lean/math/EuclideanWordBessel.lean), so the
transfer operator and the probes are positive contractions.

Remove the spacing $a$ with $\beta=1/(g^2a^2)\to\infty$, while the
number $n$ of plaquettes in each transfer step satisfies
$n/\beta\to\tau$. Then $\tau=g^2A$, where $A$ is the area of one step.
The Bessel ratios obey $\beta(1-I_m/I_0)\to m^2/2$, so each flux factor
tends to $e^{-\tau m^2/2}$. For SU(2) the exponent is $\tau j(j+2)/2$,
proportional to the Casimir. Every separated table therefore converges
to the table of the continuum theory, in which flux costs energy
proportional to its Casimir. By the smooth-source result, every smooth
response converges as well.

The limit makes a definite prediction. A Wilson-loop probe changes the
flux by one unit, so two probes two steps apart are correlated only
through one unit of flux crossing the area between them. For U(1) the
[two-probe table](../lean/math/EuclideanWordFluxArea.lean) of the
continuum theory is $1/4+e^{-\tau}\cos(x-y)/8$. For SU(2) it is
$1/4+e^{-3\tau}\cos x\cos y/16$. Since $\tau=g^2A$, the correlation
decays exponentially in the area between the probes. This is the area
law of confinement, with a string tension proportional to the Casimir of
the fundamental flux. The lattice tables converge to these values.

For U(1) the flux form is a theorem about Wilson's own lattice theory.
Take one spatial link and one vertex, and write the link variable as an
angle $\theta$. The temporal link cancels from each plaquette, so
[Wilson's transfer kernel](../lean/math/EuclideanWordAbelian.lean)
between two time slices is $e^{\beta(\cos(\varphi-\theta)-1)}$, his
weight of the angle difference. This is the kernel of row 7e with the
temporal link averaged out. Haar measure on the angle is invariant under
rotations, so each Fourier mode $e^{im\theta}$ is an eigenfunction. Its
normalized eigenvalue is the Bessel ratio $I_m(\beta)/I_0(\beta)$. The
Wilson-loop probe $(1+\cos(\theta-x))/2$ moves each Fourier mode up or
down by one.

The Fourier series is therefore a unitary map from the flux space onto
the square-integrable functions of the angle. It sends flux $m$ to
$e^{im\theta}$ and the flux vacuum to Wilson's constant vacuum. It
intertwines the two transfer operators and carries each flux probe to
its Wilson-loop partner. The two independently constructed theories
form an exact dictionary, so their tables agree. With $n$ lattice steps
for each transfer step, Wilson's own tables converge to the continuum
theory and obey the area law.

The same holds on a spatial circle of $L$ links, with no gauge fixing.
The [holonomy](../lean/math/EuclideanWordLinks.lean) $e^{i\Theta}$, the
product of the link variables around the circle, is unchanged by the
temporal gauge transformations that row 7e integrates. For each fixed
temporal configuration the average of a power of the holonomy over the
spatial links therefore loses the temporal links. What remains factors
into one Bessel average for each link. So $e^{im\Theta}$ is an
eigenfunction of Wilson's transfer operator with normalized eigenvalue
$(I_m(\beta)/I_0(\beta))^L$, whatever law is used for the temporal links.
Row 7e builds the vacuum from a Perron ground state chosen without a
formula. Every positive ground state is a positive multiple of the
constant function, so that vacuum is the constant function.

The powers of the holonomy are orthonormal, so they map the flux space
isometrically into Wilson's Hilbert space. The map preserves the vacuum,
the transfer operator and the probes, so Wilson's tables on $L$ links
equal the flux tables with $L$ plaquettes per step. On a circle of fixed
length, lattice spacing $a$ gives $L\propto1/a$ links and $n\propto1/a$
steps per letter, and $\beta=1/(g^2a^2)$. Then $Ln/\beta$ tends to $g^2$
times the area covered by $n$ steps, and Wilson's own tables converge to
the continuum theory with that $\tau$.

This is the first case here in which the lattice limit is proved rather
than assumed. It is also the easiest case. In two dimensions gluons do
not propagate, so the continuum theory is quantum mechanics on the gauge
group. Three and four dimensions remain open. In four dimensions this is
the problem of constructing Yang–Mills theory.

The [checks](../lean/checks/CheckEuclideanWord.lean) exercise positive
and negative examples, the limiting table, normalizations and the
axiom dependencies. The [smooth-source checks](../lean/checks/CheckSmoothedLimit.lean)
restate the main results and print their axiom dependencies. The
[lattice checks](../lean/checks/CheckEuclideanWordLattice.lean) do the
same for Wilson's theory, and the
[two-dimensional checks](../lean/checks/CheckEuclideanWordFlux.lean) for
its continuum limit. The [Fourier checks](../lean/checks/CheckEuclideanWordAbelian.lean)
cover the dictionary between Wilson's U(1) theory and the flux model, and
the [circle checks](../lean/checks/CheckEuclideanWordLinks.lean) its
extension to several links, including the physical scaling.

## Winding paths give the continuum theory

The continuum U(1) theory has a second description, built from paths
instead of fluxes. Over one transfer step the holonomy angle moves like
a Brownian path for time $\tau=g^2A$. Unrolled onto the line, a path from
$\theta$ to $\theta'$ can wind around the circle any number $n$ of times,
and the transfer kernel is the
[winding sum](../lean/math/EuclideanWordWinding.lean)
$\sum_n e^{-(\theta'-\theta-2\pi n)^2/(2\tau)}$. Each term is $e^{-S}$
for a classical solution, whose field strength is constant and whose
total flux is $\theta'-\theta-2\pi n$. The sum runs over classical
solutions instead of electric fluxes. The Lean proof starts from this
sum. That Brownian motion on the circle leads to it is a standard fact.

The construction of row 7e turns this kernel by itself into a regulated
theory, with the same Wilson-loop probes as the lattice theory. Every
term of the sum is positive, so the kernel is bounded below. Poisson
summation, a theorem in Mathlib, gives
$\sum_m e^{-\tau m^2/2}e^{im\theta}=\sqrt{2\pi/\tau}\,\sum_n e^{-(\theta-2\pi n)^2/(2\tau)}$.
This identity shows that the kernel is largest at $\theta=0$, that each
Fourier mode $e^{im\theta}$ is an eigenfunction with normalized
eigenvalue $e^{-\tau m^2/2}$, and that the kernel is reflection
positive. The constant function is the vacuum.

The Fourier series is again an exact dictionary, now between the winding
theory and the continuum flux theory. The two theories have the same
tables, including the area law $1/4+e^{-\tau}\cos(x-y)/8$. Wilson's
lattice tables, on one link or on $L$ links, converge to the tables of
the winding theory. At $\theta=0$ the identity is Jacobi's formula for
the partition function on a torus of area $A$. The sum over electric
fluxes at $\tau$ equals $\sqrt{2\pi/\tau}$ times the sum over classical
solutions, which is the flux sum at $4\pi^2/\tau$. Small and large values
of $g^2A$ are exchanged.

This is a small instance of what stage 7 asks for: a theory written in
gauge-theory variables and a sum over windings, built independently and
related by an explicit unitary map. It is not a string theory, and the
paths do not move in a higher-dimensional space. For U(N) at large N the
analogous expansion of two-dimensional Yang–Mills theory is Gross and
Taylor's sum over string worldsheets, which is not proved here.

The [winding checks](../lean/checks/CheckEuclideanWordWinding.lean)
restate Poisson summation, the torus duality, the dictionary and the
lattice limit, and print the axiom dependencies.

## SU(2) from Wilson's integral

For SU(2) the flux form is also a theorem about Wilson's own lattice
theory. SU(2) is the group of unit quaternions, a three-dimensional
sphere in four-dimensional space. Wilson's action takes the trace in the
defining two-dimensional representation, and half that trace is the real
part of the quaternion. The [invariant measure](../lean/math/EuclideanWordSU2Haar.lean)
is constructed directly: the uniform measure on the four-dimensional
unit ball, projected radially onto the sphere. Every rotation or
reflection of four-dimensional space preserves it. Multiplication on the
left or on the right by a fixed unit quaternion is a rotation, so the
measure is invariant under both.

The characters of SU(2) depend only on the real part $\cos\psi$. The
character of spin $j/2$ is the Chebyshev polynomial
$U_j(\cos\psi)=\sin((j+1)\psi)/\sin\psi$. Two calculations give the flux
form. First, Wilson's weight $e^{\beta(\mathrm{Re}(Xx^{-1})-1)}$
integrated against $U_j(\mathrm{Re}\,x)$ is $U_j(\mathrm{Re}\,X)$ times
$c_{j+1}(\beta)/(\pi\beta)$. Here
$c_m(\beta)=\int_{-\pi}^{\pi}e^{\beta(\cos\theta-1)}\cos m\theta\,d\theta$ is
the Bessel coefficient of row 7f. Second, the characters are
orthonormal. Both reduce to integrals over a disk, because two
coordinates of a uniform point on the three-sphere are uniformly
distributed on the unit disk. This is Archimedes' hat-box theorem one
dimension up. A rotation or reflection that fixes the identity leaves
the measure and the real part unchanged and moves $X$ onto the circle of
elements $\cos\theta+i\sin\theta$. What remains is an integral over the
disk, which reduces to the coefficients $c_m(\beta)$.

On a spatial circle of $L$ links the
[holonomy](../lean/math/EuclideanWordSU2Links.lean) is the ordered
product of the link variables. A temporal gauge transformation
conjugates it, so its real part and each of its characters are gauge
invariant. As for U(1), the temporal links drop out, and the spatial
links can then be integrated one at a time. Each link multiplies the
character by the same factor, so $U_j(\mathrm{Re}\,\mathrm{hol})$ is an
eigenfunction of Wilson's transfer operator with normalized eigenvalue
$(I_{j+1}(\beta)/I_1(\beta))^L$. Row 7f took this factor as given. The
Wilson loop $(1+\cos x\,\mathrm{Re}\,\mathrm{hol})/2$ acts through the
recursion $2tU_{j+1}(t)=U_{j+2}(t)+U_j(t)$, so it moves the spin up or
down by one half. The holonomy of independent links is again
distributed by the invariant measure, so the characters of the holonomy
are orthonormal.

They therefore map the SU(2) flux model isometrically into Wilson's
Hilbert space, and the map preserves the vacuum, the transfer operator
and the probes. For every invariant law of the temporal links, Wilson's
SU(2) tables on $L$ links equal the flux tables with $L$ plaquettes per
step. When $Ln/\beta\to\tau$ they converge to the continuum SU(2) theory,
in which spin $j/2$ has energy $\tau j(j+2)/2$. Two Wilson loops obey the
area law $1/4+e^{-3\tau}\cos x\cos y/16$.

SU(2) is the first non-abelian gauge group for which the lattice limit
is proved here. For SU(N) with $N\ge3$ a conjugacy class has more than
one angle, and that case remains open, as do three and four dimensions.

The [SU(2) checks](../lean/checks/CheckEuclideanWordSU2.lean) compute the
mean square $1/4$ of the real part and restate the dictionary for three
links. They also restate it for four links with three steps per letter,
apply the physical scaling, and print the axiom dependencies.

## SU(2) as a free fermion

An element of SU(2) has the eigenvalues $e^{i\theta}$ and $e^{-i\theta}$.
A gauge-invariant wavefunction of the holonomy depends only on $\theta$,
and it does not change when the two eigenvalues are exchanged,
$\theta\mapsto-\theta$. Weyl's formula multiplies such a function by
$\sqrt2\sin\theta$. The product is odd under the exchange, and the
invariant measure of SU(2) becomes the flat measure $d\theta/2\pi$ on
the circle. The character $U_j(\cos\theta)$ of spin $j/2$ becomes the
wave $\sqrt2\sin((j+1)\theta)$. Its energy $\tau j(j+2)/2$ is the kinetic
energy $\tau(j+1)^2/2$ of that wave minus $\tau/2$. So the continuum
SU(2) theory should be a free particle on the circle whose wavefunction
is odd under the exchange of the two eigenvalues. This is the SU(2)
case of Douglas's free fermions.

The [fermion theory](../lean/physics/EuclideanWordSU2Fermion.lean) is built
from the winding theory of row 7i. The wavefunctions are the
square-integrable functions of the angle. The mirror
$\theta\mapsto-\theta$ acts on them, and $(1-\mathrm{mirror})/2$ projects
onto the odd functions. That projection is self-adjoint, because the
mirror preserves the invariant measure of the circle. The transfer step
is $e^{\tau/2}$ times the winding step, placed between two of these
projections, so it is positive. On Fourier modes it multiplies
$e^{im\theta}-e^{-im\theta}$ by $e^{\tau(1-m^2)/2}$. That factor is at
most $1$ for $m\ne0$, so the step is a contraction. The vacuum is the
lowest odd wave, $\sqrt2\sin\theta$. It vanishes at $\theta=0$ and
$\theta=\pi$, where the two eigenvalues meet: two fermions cannot occupy
the same place. The probes are the Wilson loops
$(1+\cos x\cos\theta)/2$, which act by multiplication.

The waves $\sqrt2\sin((j+1)\theta)$ are orthonormal, so they map the
spins of row 7f isometrically into the fermion's Hilbert space. The map
sends vacuum to vacuum. Spin $j/2$ has energy $\tau j(j+2)/2$ on both
sides. The identity
$\cos\theta\sin((j+1)\theta)=(\sin((j+2)\theta)+\sin(j\theta))/2$ matches
the probes. So the fermion has the tables of the continuum SU(2)
theory, including the area law. Combined with row 7j, Wilson's SU(2)
lattice tables converge to the fermion's tables when $Ln/\beta\to\tau$.

The method of images gives the fermion's propagator. The winding step
commutes with the mirror. The fermion's step is therefore $e^{\tau/2}$
times the winding step applied to the odd part of the wavefunction. On
a continuous wavefunction it integrates against
$(K(\theta,\theta')-K(\theta,-\theta'))/2$, where $K$ is the winding
kernel. Paths that end at $\theta'$ count with a plus sign, and paths
that end at its mirror image count with a minus sign.

For U(N) the same reasoning should give $N$ free fermions on the circle.
At large $N$ the fermions fill a droplet, and Gross and Taylor's string
expansion organizes the corrections. The next section proves the leading
term of that expansion on a torus. The U(N) fermion dictionary itself is
not proved here.

The [fermion checks](../lean/checks/CheckEuclideanWordSU2Fermion.lean)
evaluate the vacuum wave and its zeros. They check Weyl's formula for
spin one and the energy $3\tau/2$ of the first excited state, and they
restate the dictionary and the area law. They also apply the physical
scaling and print the axiom dependencies.

## U(N) on a torus at large N is a theory of free strings

On a closed surface, Migdal's formula solves the continuum gauge theory
of row 7f. The partition function is a sum over the irreducible
representations of the gauge group. On a torus each representation has
weight $e^{-tC_2/(2N)}$, where $C_2$ is its quadratic Casimir and $t$ is
the 't Hooft coupling $\lambda=g^2N$ times the area. For U(N) the
representations are labelled by highest weights
$w_1\ge w_2\ge\dots\ge w_N$ in $\mathbb Z$. With rows counted from $0$,
the Casimir is $C_2(w)=\sum_i w_i(w_i+N-1-2i)$. The
[file](../lean/math/EuclideanWordStrings.lean) takes this sum as the
definition of the continuum theory on a torus. Migdal's formula and
Weyl's classification of the representations are inputs, not derived.
For $N=1$ the sum is the flux sum of row 7i, so it obeys that row's
duality between fluxes and instantons.

Gross and Taylor found that at large $N$ the sum becomes a sum over
string worldsheets wrapped on the torus. The leading term is now a
theorem. For every $t>0$,

$$\lim_{N\to\infty}Z_N(t)=\Big(\sum_{m\in\mathbb Z}e^{-tm^2/2}\Big)\Big(\sum_{n\ge0}\frac{c_n}{n!}\,e^{-nt/2}\Big)^2,$$

where $c_n$ is the number of commuting pairs of permutations of $n$
sheets. Such a pair is a homomorphism from the fundamental group
$\mathbb Z^2$ of the torus to the symmetric group, the monodromy of an
$n$-sheeted covering map of the torus with labelled sheets. Dividing by
$n!$ counts the covering maps up to relabelling, each weighted by the
inverse of its number of automorphisms. A covering map is a string
worldsheet without branch points, and $e^{-nt/2}$ is its area weight,
so the string tension is $\lambda/2$. The square comes from the two
orientations of the sheets, the chiral and antichiral sectors of Gross
and Taylor. The first factor is the U(1) charge.

The proof splits each highest weight at its middle row. The middle entry
is a charge $m$. The rows above it exceed it by a Young diagram
$\lambda$. The rows below it fall short of it by a Young diagram $\mu$,
read from the bottom. Once both diagrams fit beside the middle row, the
Casimir is $N(m^2+|\lambda|+|\mu|)$ plus a remainder that depends on
the charge and the shapes but not on $N$. So each term tends to
$e^{-t(m^2+|\lambda|+|\mu|)/2}$. The rows decrease, so Chebyshev's sum
inequality bounds the Casimir below by
$(1+\lfloor(N-1)/2\rfloor)(m^2+|\lambda|+|\mu|)$. Every term is then at
most $e^{-t(m^2+|\lambda|+|\mu|)/4}$, a summable bound that does not
depend on $N$, and Tannery's theorem passes the limit inside the sum.
The diagrams with $n$ boxes correspond to the partitions of $n$. The
cycle type matches the conjugacy classes of $S_n$ with the partitions,
so the count of commuting pairs in Mathlib gives $c_n=p(n)\,n!$.

The Casimir is also the kinetic energy of $N$ free fermions on the
circle, measured from their ground state. With doubled momenta
$k_i=2w_i+N-1-2i$ it is $4C_2=\sum_i(k_i^2-k_i^{(0)2})$, where
$k_i^{(0)}=N-1-2i$. The momenta of a highest weight differ by at least
two, so no two fermions share a momentum. At the level of energies,
this is the U(N) case of the fermion picture of the previous section.

Branch points, corrections in $1/N$ on the torus, the sphere and the
derivation of Migdal's formula from Wilson's lattice theory for U(N)
with $N\ge2$ remain open. A [later calculation](#adding-handles)
treats the large-rank limit at higher genus. These representation sums
leave the construction of an independent physical string theory open.

The [string checks](../lean/checks/CheckEuclideanWordStrings.lean)
evaluate the Casimir of the fundamental, determinant and adjoint
representations of U(3). They check the U(1) case against row 7i with
its instanton form, restate the limit at $t=1$ and print the axiom
dependencies.

## The string limit is two free bosons

Euler's product turns the sum over diagrams into a product. For
$0\le x<1$,

$$\sum_\lambda x^{|\lambda|}=\prod_{k\ge1}\frac1{1-x^k}.$$

The [file](../lean/math/EuclideanWordBosons.lean) proves it by first
allowing only columns whose heights lie in a finite set. Then the sum
splits into one geometric series for each allowed height, and Tannery's
theorem removes the restriction. At $x=e^{-b}$ the product is the
inverse of the Dedekind product $\varphi(b)=\prod_{k\ge1}(1-e^{-bk})$ of
the [thermal circle](../lean/math/ThermalEta.lean), where its modular
transformation is already proved. So the large-$N$ limit of the
previous section is

$$Z_\infty(t)=\frac{\theta(t)}{\varphi(t/2)^2},\qquad \theta(t)=\sum_{m\in\mathbb Z}e^{-tm^2/2}.$$

Each factor $1/\varphi(t/2)$ is the partition function of the
oscillators of a free chiral boson at inverse temperature $t/2$: one
oscillator of frequency $k$ for every $k\ge1$, contributing
$(1-e^{-kt/2})^{-1}$. A column of height $k$ in a diagram is one quantum
of the oscillator of frequency $k$. The two bosons are the two
orientations of the strings, and $\theta$ is the U(1) charge. With
Dedekind's $\eta$ at $\tau=it/(4\pi)$ the limit is
$\theta(t)\,e^{-t/24}/\eta^2$.

Row 7i's duality between fluxes and instantons rewrites $\theta$ in the
variable $4\pi^2/t$, and the modular transformation of $\eta$ rewrites
the bosons in the variable $8\pi^2/t$:

$$Z_\infty(t)=\sqrt{\frac t{8\pi}}\;e^{2\pi^2/(3t)-t/24}\;\frac{\sum_{n\in\mathbb Z}e^{-2\pi^2n^2/t}}{\varphi(8\pi^2/t)^2}.$$

At the self-dual area $t=4\pi$ the exponential factor is one. As
$t\to0$ the dual sum and the dual product both tend to one, so

$$Z_\infty(t)\sim\sqrt{\frac t{8\pi}}\;e^{2\pi^2/(3t)}.$$

A conformal field theory of central charge $c$ at inverse temperature
$\beta\to0$ grows like $e^{\pi^2c/(6\beta)}$, by Cardy's argument. With
$\beta=t/2$ the exponent $2\pi^2/(3t)$ is $c=2$, one unit for each
boson; the charge contributes only the power of $t$. The theorem takes
$N\to\infty$ before $t\to0$.

Not proved: Cardy's formula as a general statement about conformal
field theories, and any construction of the two bosons as a field
theory. The match is between partition functions.

The [boson checks](../lean/checks/CheckEuclideanWordBosons.lean) count
the boxes of a diagram, restate Euler's product at $x=1/2$ and its
Dedekind form, and check that the exponential factor is one at
$t=4\pi$. They restate the limit, its modular form and its small-area
growth, and print the axiom dependencies.

## SU(N) on a torus at large N keeps only the strings

Gross and Taylor stated their expansion for SU(N). The irreducible
representations of SU(N) are the U(N) highest weights up to a common
shift of all entries. The [file](../lean/math/EuclideanWordSUStrings.lean)
takes the representatives with $w_N=0$, the Young diagrams with fewer
than $N$ rows. In the normalization of the previous sections the
Casimir is

$$C_2^{SU}(w)=C_2(w)-\frac1N\Big(\sum_iw_i\Big)^2,$$

which does not change under a common shift. The fundamental has
$(N^2-1)/N$ and the adjoint $2N$, twice the usual normalization. For
$N=2$ the representation of spin $j/2$ has $C_2^{SU}=j(j+2)/2$, and the
torus sum is the partition function of the SU(2) theory of rows 7f, 7j
and 7k at $\tau=t/4$. For every $t>0$,

$$\lim_{N\to\infty}Z_N^{SU}(t)=\frac1{\varphi(t/2)^2}=\Big(\sum_{n\ge0}\frac{c_n}{n!}\,e^{-nt/2}\Big)^2.$$

This is Gross and Taylor's leading term itself: covering maps of the
torus in both orientations, with no U(1) charge.

The proof follows the previous section. Shifting a weight so that its
middle row is zero removes the charge, and the Casimir becomes the U(N)
Casimir minus $(|\lambda|-|\mu|)^2/N$. That correction is bounded for
fixed diagrams, so each term tends to $e^{-t(|\lambda|+|\mu|)/2}$. For
the uniform bound, the Cauchy–Schwarz inequality gives
$|\lambda|^2\le A\sum_i\lambda_i^2$ for a diagram with $A$ rows. With
Chebyshev's inequality this gives
$C_2^{SU}\ge(1+\lfloor(N-1)/2\rfloor)(|\lambda|+|\mu|)$, so every term
is at most $e^{-t(|\lambda|+|\mu|)/4}$ whatever the value of $N$.

At finite $N$ the U(N) sum couples the charge to the diagrams, because
U(N) is $(\mathrm{U}(1)\times\mathrm{SU}(N))/\mathbb Z_N$ rather than a
product. In the limit the coupling disappears: the U(N) limit is
$\theta(t)$ times the SU(N) limit. For SU(N) the
[corrections](#corrections-on-the-torus) in $1/N$ follow below. The sphere
and the derivation of Migdal's formula from the lattice remain open.

The [SU(N) checks](../lean/checks/CheckEuclideanWordSUStrings.lean)
evaluate the Casimir of the fundamental, adjoint and determinant
representations of SU(3) and of the fundamental of SU(2). They restate
the case $N=2$ against rows 7f, 7j and 7k and the limit at $t=1$, and
print the axiom dependencies.

## The free energy counts connected worldsheets

The limits of the previous sections sum over all covering maps of the
torus, connected or not. Their logarithms sum over the connected ones.
For $b>0$,

$$-\log\varphi(b)=\sum_{n\ge1}\frac{\sigma(n)}{n}\,e^{-bn},$$

where $\sigma(n)$ is the sum of the divisors of $n$. The
[file](../lean/math/EuclideanWordConnected.lean) expands each factor,
$-\log(1-e^{-bd})=\sum_{c\ge1}e^{-bdc}/c$, sums the double series over
all pairs $(d,c)$, and regroups it by the product $n=dc$. So at large
$N$ the free energy of SU(N) on a torus tends to
$2\sum_n\sigma(n)e^{-nt/2}/n$, and for U(N) the charge adds
$\log\theta(t)$.

The next two steps explain both parts of the coefficient $\sigma(n)/n$.
The numerator counts connected covers of the torus up to isomorphism.
The denominator counts the symmetries of each cover.

The [checks](../lean/checks/CheckEuclideanWordConnected.lean) evaluate
$\sigma$ at $1$, $2$, $4$ and $6$. They restate the expansion at $b=1$
and the SU(N) free energy at $t=1$, and print the axiom dependencies.

## Counting sublattices

Take a subgroup $H$ of index $n>0$ in $\mathbb Z^2$. Its first
coordinates form $a\mathbb Z$. Its points on the vertical axis form
$\{0\}\times d\mathbb Z$. The [index calculation](../lean/math/EuclideanWordSublattices.lean)
gives $ad=n$. Choose a point with first coordinate $a$ and subtract
vertical periods until its second coordinate $b$ lies in $[0,d)$.
Then

$$H=\{(ak,bk+dj):k,j\in\mathbb Z\}.$$

Indeed, subtracting a multiple of $(a,b)$ from any point of $H$ puts it
on the vertical axis. Two choices of $b$ must differ by a multiple of
$d$, so the chosen range makes $b$ unique. Each divisor $d$ of $n$
therefore gives exactly $d$ choices. For index six the four possible
vertical periods give $1+2+3+6=12$ subgroups.

The [checks](../lean/checks/CheckEuclideanWordSublattices.lean) distinguish
two offsets with the same periods, count subgroups at indices 1, 4, 5
and 6, and restate the SU(N) limit using the subgroup count.

## Connected covers of the torus

The [covering-space proof](../lean/math/EuclideanWordCovers.lean)
starts with a connected space $E$ and a covering map
$p:E\to T$, where $T=\mathbb R^2/\mathbb Z^2$. The fiber over zero
has $n>0$ points. Two covers count as the same when a homeomorphism
between their domains preserves the projection to $T$.

Lift the map from the plane to $T$ through $p$. Any two lifts whose
images meet differ by a translation of the plane. Their images are open,
so connectedness forces a single image, all of $E$. The integer periods
of a lift form a subgroup $H$. Two points have the same image exactly
when their difference belongs to $H$. The lift therefore identifies $E$
with $\mathbb R^2/H$ by a homeomorphism over $T$. Changing the lift
leaves its periods unchanged. Conversely, each subgroup of index $n$
gives such a cover, with $n$ points over every point of the torus.

A deck transformation is a homeomorphism from the cover to itself
preserving the projection. It is determined by where it sends the
origin. Every point of that fiber works by translation. Thus there
are exactly $n$ deck transformations. The [checks](../lean/checks/CheckEuclideanWordCovers.lean)
give twelve distinct classes at degree six, each contributing one
sixth of its area weight. At $t=2$ they contribute $2e^{-6}$ together
in one orientation.

For $t>0$ the sum over individual connected covers converges absolutely.
Writing $[p]$ for an isomorphism class of positive finite degree,

$$\lim_{N\to\infty}\log Z_{\mathrm{SU}(N)}(t)
=2\sum_{[p]}\frac{e^{-t\deg(p)/2}}{|\mathrm{Deck}(p)|}.$$

For U(N) add $\log\theta(t)$. This proves the interpretation of the
leading free energy in terms of unbranched covers. The starting point
on the gauge side remains the two-dimensional representation sum.

## Adding handles

What survives when the target has more than one handle? Write $g=1+h$
for its genus, so $h=0$ recovers the torus. The
[higher-genus calculation](../lean/math/EuclideanWordGenus.lean)
starts from the heat-kernel sum for a closed orientable surface and
Weyl's dimension formula,

$$Z_g(N,t)=\sum_w \frac{e^{-tC_2(w)/(2N)}}{D(w)^{2h}},
\qquad D(w)=\prod_{i<j}\left(1+\frac{w_i-w_j}{j-i}\right).$$

The highest weights and Casimirs are the same as on the torus.
Constant weights have dimension one. For U(N) they are the powers of
the determinant, with $C_2=N m^2$, and together contribute
$B=\theta(t)$. For SU(N) only the zero weight is constant in the
chosen representatives, so $B=1$.

Every other weight has dimension at least $N$. To see this, read its
entries in order. When the first drop occurs at entry $k$, the new
factors have product at least
$\prod_{j=1}^{k-1}(1+1/j)=k$. At every later entry $k$ the factor
involving the first entry alone is at least $k/(k-1)$. All remaining
factors are at least one.

For either group and every $N\ge2$, $t>0$ and $h\ge0$, the result is

$$\frac{e^{-t/2}}{N^{2h}}\ \le\ Z_{1+h}(N,t)-B\ \le\
\frac{Z_1(N,t)-B}{N^{2h}}.$$

The lower bound comes from the fundamental representation alone.
It has dimension $N$ and Casimir $N$ for U(N) or $N-1/N$ for SU(N).
The torus sum on the right has a finite large-$N$ limit. Hence for
every fixed $g\ge2$ the limit is $B$, and the error has order
$N^{2-2g}$. The next step gives the coefficient for SU(N).

The [checks](../lean/checks/CheckEuclideanWordGenus.lean) evaluate the
product on three weights with dimensions 3, 8 and 6, recover both
torus sums, and specialize the two bounds to SU(3) at genus two and
$t=2$. This calculation takes the representation sum and Weyl's
formula as inputs.

## The first correction for SU(N)

For fixed $t>0$ and genus $g\ge2$, the
[first correction](../lean/math/EuclideanWordGenusFirst.lean)
to the SU(N) vacuum comes from two terms. With $Z_g$ denoting the
SU(N) partition function,

$$\lim_{N\to\infty}N^{2g-2}(Z_g(N,t)-1)
=\lim_{N\to\infty}N^{2g-2}\log Z_g(N,t)=2e^{-t/2}.$$

The fundamental weight $(1,0,\ldots,0)$ and its dual
$(1,\ldots,1,0)$ have the same dimension $N$ and the same Casimir
$N-1/N$. They are distinct for $N\ge3$. Every other nonzero weight
either drops by at least two from first to last entry or has a drop
among the interior entries. In either case induction on the number
of entries in Weyl's product gives $D(w)\ge N(N+1)/6$.

This controls the full sum left after removing the vacuum and the
two displayed weights. At every $N\ge3$, writing $k=2g-2$,

$$0\le N^k(Z_g-1)-2e^{-(t/2)(1-1/N^2)}
\le \left(\frac{6}{N+1}\right)^k Z_1.$$

The right side tends to zero. The inequalities
$(Z_g-1)/Z_g\le\log Z_g\le Z_g-1$ give the same coefficient
for the logarithm. For instance, at genus two and $t=2$ the prediction
is $N^2\log Z_2\to 2/e$.

The [checks](../lean/checks/CheckEuclideanWordGenusFirst.lean) include
the coincidence of the defining pair at rank two, the finite-rank
bound at rank three, and the limits at genera two and three.
The torus has $k=0$, so the bound gives no vanishing remainder there.
The next section computes the corrections on the torus separately.

## Corrections on the torus

Row 7n gives the limit $\varphi(t/2)^{-2}$ of the SU(N) torus
partition function. The
[corrections](../lean/math/EuclideanWordTorusCorrection.lean) in $1/N$
start at order $1/N^2$.

Write a highest weight relative to its middle row as two Young diagrams
$\lambda,\mu$, as in row 7n. Once $8(|\lambda|+|\mu|)\le N$, the SU(N)
Casimir is exactly

$$C_2^{SU}=N(|\lambda|+|\mu|)+2c(\lambda)+2c(\mu)-\frac{(|\lambda|-|\mu|)^2}{N},$$

where the content $c(\lambda)$ is the sum over the boxes of the column
index minus the row index. The bounded Casimir term of row 7l is twice
the content. With $q=e^{-t/2}$ the pair therefore has weight

$$q^{|\lambda|+|\mu|}\exp\Big(-\frac{t\,(c(\lambda)+c(\mu))}{N}
+\frac{t\,(|\lambda|-|\mu|)^2}{2N^2}\Big).$$

Transposing a diagram keeps its size and reverses its content. Hence
$\sum_\lambda c(\lambda)q^{|\lambda|}=0$, and the coefficient of $1/N$,
$-t\sum(c(\lambda)+c(\mu))q^{|\lambda|+|\mu|}$, vanishes. For every $t>0$,

$$N\big(Z_N(t)-\varphi(t/2)^{-2}\big)\to0,\qquad
N^2\big(Z_N(t)-\varphi(t/2)^{-2}\big)\to Z_2(t),$$

$$Z_2(t)=\sum_{\lambda,\mu}q^{|\lambda|+|\mu|}
\Big(\frac{t^2(c(\lambda)+c(\mu))^2}{2}+\frac{t(|\lambda|-|\mu|)^2}{2}\Big)
=\frac{t^2}{\varphi(t/2)}\sum_\lambda c(\lambda)^2q^{|\lambda|}
+\frac{t}{\varphi(t/2)^2}\sum_{n\ge1}n\sigma(n)q^n .$$

The coefficient is positive. In the content term the cross term
vanishes by the same symmetry. The series $\sum_n n\sigma(n)q^n$ is the
variance of the number of boxes when a diagram is drawn with probability
$\varphi(t/2)\,q^{|\lambda|}$. The proof computes this variance one
column height at a time and sums it with Lambert's series.

The limits use dominated convergence. Pairs with
$8(|\lambda|+|\mu|)\le N$ use the exact weight and the bounds
$|e^x-1|\le|x|e^{|x|}$ and $|e^x-1-x|\le2x^2e^{|x|}$, with
$|c(\lambda)|\le|\lambda|^2$. Larger pairs use row 7n's uniform bound
$e^{-t(|\lambda|+|\mu|)/4}$, since then $N\le8(|\lambda|+|\mu|)$. Every
term is at most a constant times $n^4e^{-tn/4}$, where
$n=|\lambda|+|\mu|$.

As a numerical illustration outside Lean, at $t=6$ the coefficient is
$Z_2=0.73786$, and the exact sums give $N^2(Z_N-\varphi^{-2})=0.73864$
at $N=128$ and $0.73787$ at $N=1024$.

In Gross and Taylor's expansion the odd powers of $1/N$ are absent on
the torus because branch points come in pairs. The proof here uses only
the transposition symmetry. The next three sections give every order
and read the coefficients as counts of branched covers. The U(N)
theory, whose charge also couples to the diagrams, is not covered.
Migdal's formula and Weyl's classification remain inputs, as in rows
7l and 7n.

The [checks](../lean/checks/CheckEuclideanWordTorusCorrection.lean)
compute the contents of the two diagrams with two boxes, restate the
transposition symmetry, the exact weight of a pair, both limits, the
sign of $Z_2$ and its closed form, and print the axiom dependencies.

## Every order on the torus

The [expansion](../lean/math/EuclideanWordTorusSeries.lean) of the
SU(N) torus partition function continues to every order. For $t>0$
and every $h$,

$$N^h\Big(Z_N(t)-\sum_{j<h}\frac{Z^{(j)}(t)}{N^j}\Big)\to Z^{(h)}(t),
\qquad
\Big|Z_N(t)-\sum_{j<h}\frac{Z^{(j)}(t)}{N^j}\Big|\le\frac{K_h(t)}{N^h}
\quad(N\ge1).$$

The coefficient of $N^{-j}$ is a sum over pairs of Young diagrams,

$$Z^{(j)}(t)=\sum_{\lambda,\mu}q^{|\lambda|+|\mu|}\,
p_j\big(c(\lambda)+c(\mu),\,|\lambda|-|\mu|\big),\qquad q=e^{-t/2},$$

where $p_j(c,e)$ is the coefficient of $z^j$ in
$\exp\!\big(-tcz+\tfrac12te^2z^2\big)$:

$$p_j(c,e)=\sum_{2l\le j}\frac{(-tc)^{j-2l}}{(j-2l)!}\,
\frac{(te^2/2)^l}{l!}.$$

The first coefficients are those of the earlier sections:
$Z^{(0)}=\varphi(t/2)^{-2}$ and $Z^{(2)}=Z_2$.

Only even powers of $1/N$ occur. Transposing both diagrams keeps the
sizes and reverses the total content, and $p_j(-c,e)=(-1)^jp_j(c,e)$,
so $Z^{(2m+1)}=0$ for every $m$. Hence, for every $h$,

$$N^{2h}\Big(Z_N(t)-\sum_{j\le h}\frac{Z^{(2j)}(t)}{N^{2j}}\Big)\to0 .$$

This is the predicate `Infrared.evenExpansion` that the open target
U28 states for Wilson loops of the four-dimensional theory. The
two-dimensional torus is a sequence that satisfies it. U28 itself is
not addressed.

The proof uses the exact weight of the previous section. Once
$8(|\lambda|+|\mu|)\le N$, a pair of diagrams contributes
$q^{|\lambda|+|\mu|}\exp(-tc/N+te^2/(2N^2))$ with $c=c(\lambda)+c(\mu)$
and $e=|\lambda|-|\mu|$. The
[remainder](../lean/math/EuclideanWordTorusOrdersPoly.lean) of the
exponential after $h$ terms in $z=1/N$ is at most a power of
$|\lambda|+|\mu|$ times $N^{-h}$, with an exponential factor that the
weight absorbs. Larger pairs use the uniform bound of row 7n, and
$1\le\big(8(1+|\lambda|+|\mu|)/N\big)^h$ supplies the power of $N$.
An [abstract statement](../lean/math/EuclideanWordTorusOrders.lean) for
any family with such weights carries the sums.

This is an asymptotic expansion. For each fixed $h$ the remainder is
$O(N^{-h})$. Nothing is claimed about convergence of the series in
$1/N$. Migdal's formula and Weyl's classification remain inputs, and
U(N) is not treated. The
[checks](../lean/checks/CheckEuclideanWordTorusOrders.lean) print the
axiom dependencies.

## Counting branched covers without characters

In Gross and Taylor's reading, the diagram sums of the last sections
count maps from a worldsheet to the torus. A map with $n$ sheets and
$k$ simple branch points is described by its monodromy: two
permutations $a,b$ of the sheets for the two cycles of the torus and
one transposition $\tau_i$ for each branch point, with

$$a\,b\,a^{-1}b^{-1}\,\tau_1\cdots\tau_k=1 .$$

Let $H(n,k)$ be the number of such tuples in the symmetric group on
$n$ points. The
[theorem](../lean/math/EuclideanWordBranchedCovers.lean)
`coverCount_eq` says that for all $n$ and $k$

$$H(n,k)=n!\sum_{|\lambda|=n}c(\lambda)^k ,$$

the sum over the Young diagrams with $n$ boxes of the $k$-th power of
the content. Dividing by $n!$ counts each cover, connected or not, with
weight one over the number of its automorphisms.

The classical proof uses the characters of the symmetric group: the
content is the value of the central character on the class of
transpositions. The Lean proof does not define or use characters.

**A trace.** The
[count](../lean/math/EuclideanWordHurwitzCount.lean) is $n!$ times the
trace of the $k$-th power of one operator: multiplication by the sum of
all transpositions, acting on the functions of a permutation that are
constant on conjugacy classes. This is a class-sum argument that goes
back to Frobenius.

**Cut and join.** Send a permutation $\sigma$ to the polynomial
$p_\sigma$ in $N$ variables that sums the monomials of the colourings
of the sheets constant on the cycles of $\sigma$. On paper it is the
product of the power sums of the cycle lengths. Multiplying $\sigma$ by
a transposition cuts one cycle in two or joins two cycles. With the
Vandermonde product $V=\prod_{i<j}(x_i-x_j)$ and
$E=\sum_a(x_a\partial_a)^2$, the
[identity](../lean/math/EuclideanWordHurwitzCutJoin.lean)

$$\sum_\tau V\,p_{\tau\sigma}=\tfrac12\Big(E-\sum_{j<N}j^2-(2N-1)n\Big)
\big(V\,p_\sigma\big)$$

holds for every $\sigma$. This is the cut-and-join equation of Goulden
and Jackson in the form in which the sum over transpositions is the
Hamiltonian of free fermions on a circle. The operator on the right is
diagonal on monomials.

**Independence.** In $n$ variables the polynomials $p_\sigma$, one for
each conjugacy class, are
[linearly independent](../lean/math/EuclideanWordHurwitzIndependent.lean).
The proof colours each sheet by its cycle and compares one coefficient.

**The spectrum.** The polynomial $V\sum_\sigma\varphi(\sigma)p_\sigma$
of a class function $\varphi$ is alternating, so it is determined by
its coefficients at strictly decreasing exponents. These are
$r_i+n-1-i$ for the rows $r_0\ge r_1\ge\cdots$ of a diagram with $n$
boxes, and there $\tfrac12(\sum_i\alpha_i^2-\text{shift})$ is the
content. So the
[operator](../lean/math/EuclideanWordHurwitzSpectrumMap.lean) is
diagonal with the contents as eigenvalues, one for each diagram, and
its $k$-th power has trace $\sum_\lambda c(\lambda)^k$.

Special cases follow. With no branch points the number of commuting
pairs of permutations is $n!$ times the number of partitions of $n$.
An odd number of branch points gives no covers, as transposing a
diagram reverses its content. For two sheets $H(2,k)=2(1+(-1)^k)$.

For $0\le q<1$ the
[generating function](../lean/math/EuclideanWordBranchedCoversSeries.lean)
converges and
$\sum_\lambda c(\lambda)^kq^{|\lambda|}=\sum_nq^nH(n,k)/n!$. With $k=2$
the content term of the $1/N^2$ coefficient becomes

$$Z_2(t)=\frac{t^2}{\varphi(t/2)}\sum_{n\ge0}\frac{H(n,2)}{n!}\,q^n
+\frac{t}{\varphi(t/2)^2}\sum_{n\ge1}n\sigma(n)q^n ,$$

a count of covers of the torus with two simple branch points, times
the factor $\varphi^{-1}$ of the unbranched covers of the other
orientation.

What is counted are tuples of permutations. The step from tuples to
covering maps of surfaces is proved in this library only for
unbranched covers (rows 7p and 7q). The second term of $Z_2$ is not
read as a count of covers. Migdal's formula remains an input. The
[checks](../lean/checks/CheckEuclideanWordBranchedCovers.lean) print
the axiom dependencies.

## Every coefficient counts pairs of covers

The two previous sections combine. Write $w(n,k)=H(n,k)/n!$ for the
weighted number of covers with $n$ sheets and $k$ simple branch points.
For $t>0$ and every $j$ the
[coefficient](../lean/math/EuclideanWordTorusGrossTaylor.lean) of
$N^{-j}$ is a convergent sum over pairs of sheet numbers,

$$Z^{(j)}(t)=\sum_{n,m\ge0}q^{n+m}\sum_{2l\le j}
\frac{\big(t(n-m)^2/2\big)^l}{l!}\,\frac{(-t)^k}{k!}
\sum_{i=0}^{k}\binom ki\,w(n,i)\,w(m,k-i),\qquad k=j-2l .$$

This is the form Gross and Taylor gave to the $1/N$ expansion on the
torus. Each term is a pair of covers, one for each orientation, with
$n$ and $m$ sheets and with $i$ and $k-i$ simple branch points. Each
branch point carries a factor $t$. There are $l$ further insertions,
each weighted by $t(n-m)^2/2$.

At order zero the inner sum is the number of pairs of diagrams with $n$
and $m$ boxes. At order two it is

$$\tfrac12t^2\big(w(n,2)\,w(m,0)+2\,w(n,1)\,w(m,1)+w(n,0)\,w(m,2)\big)
+\tfrac12t(n-m)^2\,w(n,0)\,w(m,0),$$

where the middle term vanishes. For odd $j$ every term vanishes,
because no tuple has an odd number of transpositions. So the absence of
odd powers of $1/N$ holds at each pair of sheet numbers separately.

The proof groups the pairs of diagrams by their two sizes, expands
$(c(\lambda)+c(\mu))^k$ by the binomial theorem and applies the count
of the previous section. The expansion of $Z_N$ is restated with these
coefficients, to every order and with the same remainder bound.

What is proved is an identity between coefficients defined from
Migdal's formula and counts of tuples of permutations. Not proved: a
geometric reading of the insertions weighted by $(n-m)^2$; the count of
connected covers, which would give the free energy; U(N); and the
passage from tuples to covering maps for branched covers. The
[checks](../lean/checks/CheckEuclideanWordTorusGrossTaylor.lean) write
out the two definitions and print the axiom dependencies.
