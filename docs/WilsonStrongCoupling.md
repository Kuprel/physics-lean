# The lattice mass, and confinement at strong coupling

This page is about Wilson's lattice gauge theory in four dimensions at
fixed lattice spacing. Five facts are proved in Lean for SU(n) with
\(n\ge2\):

- for every \(\beta\ge0\) one step in time is a positive operator, and one
  time step of gauge-invariant observables decides the lattice mass;
- for every \(\beta>0\) the gauge-invariant states have exactly one
  Hamiltonian, and the lattice mass is its lowest energy above the vacuum;
- for every \(\beta>0\) the lattice mass is finite, with an explicit upper
  bound;
- for \(0\le\beta\le 1/1152\) the infinite lattice theory has a unique vacuum
  and a mass gap;
- in the same range rectangular Wilson loops obey an area law.

A sixth fact concerns the other end: as \(\beta\to\infty\) the lattice mass
[tends to zero](#the-mass-tends-to-zero-at-weak-coupling). It is proved for the
infinite-volume limits on this page.

The first five are also proved for `wilsonLaw`, the law in the
[public statement](../lean/physics/yang-mills/) behind U18. There the first two
facts hold for every gauge group. The bound for every \(\beta>0\) and the gap
hold for every gauge group with more than one element, so for every simple one.

**This does not prove U18.** U18 concerns the continuum theory. There the
lattice spacing goes to zero and \(\beta\to\infty\). The gap and the area law
are proved only at the opposite end. The bound for every \(\beta>0\) is an
upper bound on the mass, so it does not show that the mass is positive when
\(\beta>1/1152\). Neither positivity of the time step nor the Hamiltonian
shows that. A finite mass in physical units needs the lattice mass to tend to
zero, which is proved here, but at the right rate, which is not.

The results for small \(\beta\) are classical (Osterwalder and Seiler for the
strong-coupling gap and area law, Durhuus and Fröhlich for the slab
argument). Positivity of the time step is classical too
([Lüscher](https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-54/issue-3/Construction-of-a-selfadjoint-strictly-positive-transfer-matrix-for-euclidean/cmp/1103900872.full),
Osterwalder and Seiler). Lüscher's operator is strictly positive on a finite
lattice, which gives a Hamiltonian there. Strict positivity can be lost in a
limit, so the infinite lattice needs its own proof. What is new here is a
complete formal proof for the actual Wilson measure, with explicit constants.

## Convention

The weight of a configuration is \(\exp(-\beta\sum_p(1-\chi(U_p)))\) relative
to product Haar measure. Here \(\chi\) is the real trace divided by the
matrix size. For SU(n) this \(\beta\) is the usual \(2n/g^2\).

The general theorems hold for any compact, second countable, Hausdorff gauge
group with a continuous finite-dimensional unitary representation.

## Limits of periodic lattices

At every real \(\beta\) the periodic lattices with even side have limits on
\(\mathbb Z^4\), because probability measures on a compact space form a
compact space (`exists_limit` in
[`WilsonLimits`](../lean/math/WilsonLimits.lean)). For large \(\beta\) the
limit may depend on how the side goes to infinity. The statements below hold
for every limit.

Each limit is invariant under translations, under time reflection and under
all permutations of the four axes. It is also reflection positive, because the
periodic law with even side is
([`WilsonMirror`](../lean/math/WilsonMirror.lean)). Take the continuous
observables of finitely many links at times \(t\ge0\), with inner product

\[
 \langle F,E\rangle=\int \overline{F(\theta x)}\,E(x)\,dP(x),
\]

where \(\theta\) reverses time. Completing gives a Hilbert space, and moving
one time step gives an operator \(T\). At every real \(\beta\):

- \(T\) is self-adjoint and \(\|T\|\le1\);
- the constant observable is a unit vector \(\Omega\) with \(T\Omega=\Omega\).

The **lattice mass** is \(-\log q\), where \(q\) is the norm of \(T\) on the
vectors orthogonal to \(\Omega\). It is measured in units of the inverse
spacing. `Realizes.gap_iff` in
[`WilsonHalfSpace`](../lean/math/WilsonHalfSpace.lean) says what this means for
correlations: \(\|T\psi\|\le q\|\psi\|\) for all \(\psi\perp\Omega\) exactly when
every local observable has connected correlations at most \(C\,q^n\) with its
copy \(n\) steps later, where \(C\) may depend on the observable.

Time can run along any of the four axes. The mass is the same for all of them
(`RealizesAlong.same_mass` in
[`WilsonVacuumAxes`](../lean/math/WilsonVacuumAxes.lean)).

The observables here need not be gauge invariant. The mass is the same if
only gauge-invariant ones are used
([below](#only-gauge-invariant-states-survive-a-time-step)).

## One step in time is a positive operator

For \(\beta\ge0\) the operator \(T\) is positive: \(\langle\psi,T\psi\rangle\ge0\)
for every \(\psi\). This holds in every limit and along every axis
(`RealizesAlong.positive` in
[`WilsonPositive`](../lean/math/WilsonPositive.lean), and `special_positive`
for SU(n)).

For a local observable \(F\),

\[
 \langle F,TF\rangle=\int \overline{F(\theta x)}\,F(\tau x)\,dP(x),
\]

where \(\tau x\) is the configuration read one time step later. The two factors
are mirror images in the plane halfway between the times 0 and 1. So \(T\) is
positive exactly when the state is reflection positive in that plane
(`Realizes.positive_iff`). On a periodic lattice of side \(2H\) the proof has
three steps ([`WilsonMidplane`](../lean/math/WilsonMidplane.lean)).

1. The reflection \(t\mapsto1-t\) has two planes. They cut the time links from
   0 to 1 and those from \(H\) to \(H+1\). Every other link lies on one side.
2. Write each cut link as a product of two independent Haar variables, one for
   each side. The weight becomes one factor for each side times
   \(\exp(-\beta\sum_p(1-\chi(u_pv_p^{-1})))\). The sum runs over the cut
   plaquettes. Here \(u_p\) depends on one side only, and \(v_p\) is the same
   function of the mirror image of the other side.
3. For \(\beta\ge0\) that exponential is a positive definite kernel. So the
   mean of an observable of one side times its mirror image is nonnegative.

Reflection in a plane of sites, which defines the inner product, works at every
real \(\beta\). Step 3 uses \(\beta\ge0\).

Let \(G_F(n)\) be the connected correlation of \(F\) with its copy \(n\) steps
later. For \(\beta\ge0\):

- \(G_F(n)\) is real, nonnegative, decreasing and log-convex in \(n\)
  (`RealizesAlong.correlations`);
- so the effective mass \(\log(G_F(n)/G_F(n+1))\), where it is defined, never
  increases with \(n\), and each of its values is an upper bound for the
  lattice mass (`RealizesAlong.effective_mass`);
- the spectrum of \(T\) lies in \([0,1]\). If \(\|T\psi\|\le q\|\psi\|\) for all
  \(\psi\perp\Omega\), then it lies in \([0,q]\cup\{1\}\)
  (`Realizes.spectrum_real`);
- \(T\) has positive powers \(T^s\) for all real \(s>0\), and
  \(T^{s+t}=T^sT^t\). With the same bound \(q\),
  \(\|T^s\psi\|\le q^s\|\psi\|\) for all \(\psi\perp\Omega\)
  (`Realizes.real_time`).

The facts about positive operators behind this list are in
[`PositiveStep`](../lean/math/PositiveStep.lean).

## Only gauge-invariant states survive a time step

Every limit is gauge invariant, at every real \(\beta\) (`Limit.regauge` in
[`WilsonSector`](../lean/math/WilsonSector.lean)). Let \(F\) be a local
observable. Move it one step later and average it over all changes of gauge at
the later sites. The average is a gauge-invariant local observable, and its
state is \(TF\) (`Realizes.averaged`). Two criteria follow.

- At every real \(\beta\) the lattice mass is the mass of the gauge-invariant
  states (`RealizesAlong.gauge_mass`).
- For \(\beta\ge0\) one time step decides it. The lattice mass is at least
  \(m\) exactly when \(G_F(1)\le e^{-m}\,G_F(0)\) for every gauge-invariant
  local observable \(F\) (`RealizesAlong.gauge_step`, and `special_one_step`
  for SU(n)).

The second criterion turns the gap into an inequality between neighbouring
times. It does not prove the inequality. For \(\beta>1/1152\) no \(m>0\) is
known here.

## The Hamiltonian

Call the closed span of the states of gauge-invariant local observables the
**physical states**. A time step always leads to a physical state. For
\(\beta>0\) it also loses none of them. Let the representation be faithful, as
it is for SU(n). Then for every \(\beta>0\), in every limit and along every
axis,

\[
 T\psi=0\quad\Longleftrightarrow\quad
 \psi\text{ is orthogonal to all physical states}
\]

(`RealizesAlong.kernel` in
[`WilsonHamiltonian`](../lean/math/WilsonHamiltonian.lean), and
`special_kernel` for SU(n)). So \(T\) is injective on the physical states, and
there \(T=e^{-H}\) for exactly one operator \(H\)
(`RealizesAlong.hamiltonian`, `special_hamiltonian`). It may be unbounded. By
`RealizesAlong.energy`:

- \(H\) is self-adjoint, \(H\ge0\) and \(H\Omega=0\);
- the lattice mass is the lowest energy above the vacuum. For every real
  \(m\), the mass is at least \(m\) exactly when
  \(\langle\psi,H\psi\rangle\ge m\|\psi\|^2\) for all \(\psi\perp\Omega\) in
  the domain of \(H\);
- there is exactly one unitary flow with generator \(H\), the time evolution
  \(e^{-itH}\). Time is measured in lattice steps.

For \(0<\beta\le1/1152\) the Hamiltonian has no spectrum between 0 and
\(\log(1/\beta)-\log576\) (`RealizesAlong.strong_energy`).

Correlations also never vanish. Let \(F\) be a gauge-invariant local observable
whose state is not a multiple of \(\Omega\). For \(\beta>0\) its connected
correlation \(G_F(n)\) is strictly positive at every \(n\)
(`RealizesAlong.never_zero`).

The proof that \(T\) is injective has three steps.

1. The plaquettes between the time slices 0 and 1 enter through the
   exponential of a positive definite kernel. Each single term of its power
   series gives a nonnegative form, which is at most a constant times
   \(\langle F,TF\rangle\). The constant does not depend on the size of the
   lattice ([`WilsonLayer`](../lean/math/WilsonLayer.lean)). Let \(T\psi=0\). By
   the Cauchy–Schwarz inequality \(\psi\) is orthogonal to every observable of
   later times multiplied by such a term
   ([`WilsonNull`](../lean/math/WilsonNull.lean)).
2. In term \(n\) the weight of these plaquettes is replaced by a multiple of
   \((1+\sum_p(1+\chi(U_p)))^n\). In a faithful representation \(\chi(U)=1\)
   only for \(U=1\), so high powers concentrate where all these plaquettes are
   trivial. There the spatial links at time 0 are a gauge transform of those at
   time 1. So a gauge-invariant \(F\) can be read off from later links.
3. Averaging over finitely many links at times \(t\ge1\) with their local
   weight does not change the state of \(F\)
   ([`WilsonMoves`](../lean/math/WilsonMoves.lean)). Average the later
   observables of step 2 in the same way and divide by suitable constants. As
   \(n\to\infty\) they converge uniformly to the average of \(F\). So \(\psi\)
   is orthogonal to the state of \(F\)
   ([`WilsonKernel`](../lean/math/WilsonKernel.lean)).

The proof uses neither a gap nor uniqueness of the limit. The step from an
injective \(T\) to \(H\) is general. A positive operator of norm at most 1 is
\(e^{-H}\) for some \(H\) exactly when it is injective, and then \(H\) is unique
([`PositiveHeat`](../lean/math/PositiveHeat.lean)).

Both hypotheses are needed. At \(\beta=0\) the operator \(T\) is the projection
to the vacuum, and it kills the character of a plaquette, less its mean
(`zero_coupling`). For the trivial representation of SU(n), \(n\ge2\), the same
happens at every \(\beta\) (`trivial_representation`). Both are in
[`CheckWilsonHamiltonian`](../lean/checks/CheckWilsonHamiltonian.lean).

This gives no positive lower bound for the energies above the vacuum when
\(\beta>1/1152\). It is again a result at fixed spacing.

## The mass is finite for every \(\beta>0\)

Let the representation have dimension \(N\) and not be trivial. For every
\(\beta>0\) and every limit there is a gauge-invariant local observable of
mean zero whose state \(\psi\) has \(T\psi\ne0\), and

\[
 \text{mass}\;\le\;140\,\beta+4\log(1/\beta)+\log(49152\,N^{10}).
\]

These are `Realizes.finite_gap` and `Realizes.mass_le` in
[`WilsonMassBound`](../lean/math/WilsonMassBound.lean). For SU(n) see
`special_mass_finite`. The proof has four steps.

1. Take a spatial square at time 0 and its copy at time 1. Four plaquettes
   lie between them. Multiply each square by the inverse weights of all
   other plaquettes that touch it, 17 for each square. On every periodic
   lattice with side at least 5 the eight links can then be integrated
   exactly ([`WilsonPairTorus`](../lean/math/WilsonPairTorus.lean)).
2. What is left is an integral over eight group elements. It is
   \(e^{-4\beta}\) times a power series in \(\beta\) with nonnegative
   coefficients, and the coefficient of \(\beta^4\) is strictly positive
   ([`WilsonPair`](../lean/math/WilsonPair.lean)).
3. That coefficient is bounded below through the Haar variance of \(\chi\),
   which is at least \(1/(2N^2)\) for every nontrivial representation
   ([`WilsonPairVariance`](../lean/math/WilsonPairVariance.lean)).
4. So the two dressed squares are correlated by a definite amount. A small
   norm of \(T\) off the vacuum would make that correlation too small. The
   dressed squares are gauge invariant
   ([`WilsonGauge`](../lean/math/WilsonGauge.lean)).

For \(\beta=0\) the mass is infinite, so the hypothesis \(\beta>0\) is needed.

## The mass tends to zero at weak coupling

Let some one-parameter subgroup of the compact group \(G\) have a nonzero
velocity \(X\) in the representation. For SU(n) with \(n\ge2\) take
\(\operatorname{diag}(e^{it},e^{-it},1,\ldots,1)\) (`special_flow`). A finite
group has no such subgroup (`finite_none`), and the result says nothing about
finite groups.

For every \(\varepsilon>0\) there is \(\beta_0\) such that for all
\(\beta\ge\beta_0\), in every limit and along every axis,

\[
 \text{mass}<\varepsilon .
\]

This is `mass_vanishes` in
[`WilsonCritical`](../lean/math/WilsonCritical.lean), and `special_critical`
for SU(n). It holds already for the mass measured on gauge-invariant local
observables. So no gap is uniform in \(\beta\) (`no_uniform_gap`), and the
lowest energy of the Hamiltonian above the vacuum tends to zero
(`energy_vanishes`). The last two statements are in
[`CheckWilsonCritical`](../lean/checks/CheckWilsonCritical.lean).

The proof gives one slow observable (`slow`). For every \(q<1\) there are a
gauge-invariant observable \(O\) of finitely many spatial links at time 0 and a
number \(\beta_0\) such that for all \(\beta\ge\beta_0\) and in every limit

\[
 \operatorname{Cov}(O,\;O\text{ one step later})>q\operatorname{Var}(O)>0 .
\]

\(O\) does not depend on \(\beta\) or on the limit. Write \(b=\beta/N\), let
\(d\) be the real dimension of the matrices, and let \(L=\|X\|\).

1. For links at time 0 with weights \(\varphi\), carried to one point by a
   gauge-covariant choice of paths, compare a time slice with the next one.
   Reflection positivity through links gives a Gaussian upper bound in which
   the direction may depend on the field
   ([`WilsonGaussian`](../lean/math/WilsonGaussian.lean)). It bounds the mean
   square of the weighted change by \(d\sum\varphi^2/b\), and it gives
   \(b^2\,\mathbb E\|\rho(U_p)-1\|^4\le48d^2\) for every plaquette
   ([`WilsonCurrent`](../lean/math/WilsonCurrent.lean)).
2. In the gauge of a comb of paths the links of a finite region are close to
   the identity in the mean
   ([`WilsonComb`](../lean/math/WilsonComb.lean),
   [`WilsonRough`](../lean/math/WilsonRough.lean)). There a weighted sum of
   plaquettes \(F=\sum\psi(v)\rho(U_{12}(v))\) is the sum of its links with the
   lattice curl \(\varphi\) of \(\psi\) as weights, up to a quadratic error. So
   one time step changes \(\sqrt b\,F\) by at most
   \(d\sum\varphi^2+O(b^{-1/2})\) in mean square
   ([`WilsonProbe`](../lean/math/WilsonProbe.lean)).
3. \(O\) is the maximum over \(h\in G\) of
   \(\langle\rho(h)X\rho(h)^*,F\rangle\). It is gauge invariant and changes no
   faster than \(F\).
4. Move finitely many links along the one-parameter subgroup by angles
   \(a/\sqrt b\). The first order drops out when the move is compared with the
   opposite one, so the density of the move has mean square at most
   \(2\exp(L^2\sum(\operatorname{curl}a)^2)\) for large \(\beta\). One of finitely
   many directions raises the rescaled \(O\) by at least \(L^2/2\). This gives a
   lower bound for its variance
   ([`WilsonVariance`](../lean/math/WilsonVariance.lean)).
5. Products of tent functions, spread over \(T\) time steps, satisfy
   \(T\sum\varphi^2\le(\sum\psi\operatorname{curl}a)^2\) and
   \(\sum(\operatorname{curl}a)^2\le4\)
   ([`WilsonTent`](../lean/math/WilsonTent.lean)). With \(T\) large the change
   is as small as desired against the variance.

In units of the lattice spacing the correlation length \(1/\text{mass}\)
therefore diverges as \(\beta\to\infty\). A continuum limit needs this. The
theorem gives no rate, no positive lower bound for the mass at large
\(\beta\), and no continuum limit. The Lean proof is for four dimensions.

The statement is not new in substance for SU(N) in four dimensions. Three
earlier works state or imply it. An unrefereed note by Rémondière
([Zenodo 24157182](https://doi.org/10.5281/zenodo.24157182)) states it for
SU(2). A Lean proof for SU(N) in
[truth-mines pull request 978](https://github.com/tomato414941/truth-mines/pull/978)
shows that the decay rate of plaquette correlations tends to zero, and this
rate is an upper bound for the mass. An unrefereed preprint by Boiko
([Zenodo 24531438](https://doi.org/10.5281/zenodo.24531438)) proves a free limit
of the plaquette fields for SU(2), from which the statement follows by a short
argument.

## The string tension at weak coupling

Let \(\lambda=N/\beta\), with the weight written as
\(\exp(-\beta\sum_p\operatorname{Re}\operatorname{Tr}(1-U_p))\). For every closed
\(G\subseteq U(N)\) and \(\lambda\le1/4\) the string tension \(\sigma\) is at most
\(C_d\,\lambda^{d-1}\) in every dimension \(d\ge3\). The constant \(C_d\) depends only on the dimension, and not on
\(N\) or \(G\). In dimension three it is very large, and there is also the bound \(C\lambda^2\log(1/\lambda)\) with a
much smaller constant.

Loops with sides \(1\le T\le R\) satisfy
\(1-W(R,T)\le C\lambda R\) for \(d\ge4\) and \(1-W(R,T)\le C\lambda R(1+\log T)\) for \(d\ge3\),
with one absolute constant \(C\).
The paper is the draft [string-tension.tex](string-tension/string-tension.tex). It contains full written
proofs of the bounds in this section.

For U(N), and for SU(N) with \(N\ge2\), the loop bounds are sharp up to constants that do not depend on \(N\).
For all \(\beta>0\) and \(1\le T\le R\):

- \(1-W(R,T)\ge c\min(1,\lambda R(1+\log T))\) in dimension three;
- \(1-W(R,T)\ge\frac cd\min(1,\lambda R)\) in every dimension \(d\ge4\);
- \(W(R,T)^2\le\bigl(1+\frac{\lambda}{4(d-1)}\bigr)^{-T}\) in every dimension \(d\ge3\), also for \(T>R\).

So for \(\lambda\le1/4\) the static potential \(V(R)\) is at least \(\lambda/(16(d-1))\) at every distance.
For \(d\ge4\) it is of order \(\lambda\) up to distances of order \(1/\lambda\).

The bounds for \(\sigma\) come from a theorem about a string that spreads over a box. Let
\(250(d-1)(w+1)\lambda\le1\), and let the \((w+1)\times(w+1)\) loop satisfy
\(4(d^2-d-1)^2(1-W(w+1,w+1))\le1\). Then \(\sigma\le10(d-1)\lambda/w^{d-2}\).
The electric flux of the string is spread over a cross section with \(w^{d-2}\) sites, and its
energy per unit length is that much smaller. The loop bounds allow \(w\) of order \(1/\lambda\), up to the
logarithm in dimension three. For U(N) and SU(N) larger boxes do not satisfy the condition on the loops, so
this theorem cannot give better bounds for \(\sigma\).

All of this is proved in Lean. The upper bounds for \(\sigma\) and \(1-W\) hold for every compact group with a
continuous unitary representation of dimension \(N\) and for every infinite-volume limit of cubic tori:

- all mean Wilson loops are positive for \(\lambda\le1/4\) (`Limit.mean_pos`);
- \(-\log W(R,T)/(RT)\) converges when \(R\) and \(T\) go to infinity, and the
  limit \(\sigma\) is the infimum over all loops (`Limit.rate_tendsto`);
- \(1-W(R,T)\le7840000\,\lambda R\) for \(d\ge4\) and \(T\le R\) (`Limit.loop_le` in
  [`WilsonPerimeter`](../lean/math/WilsonPerimeter.lean));
- \(1-W(R,T)\le11520000\,(1+\lceil\log_2T\rceil)\,\lambda R\) for \(d\ge3\) and \(T\le R\)
  (`Limit.loop_log`, in the same file);
- a combination of paths between two planes at distance \(R\) decays at least like
  \(e^{-\sigma RT}\) in the time \(T\), just as the straight path does (`Limit.charged_decay` in
  [`WilsonCharges`](../lean/math/WilsonCharges.lean) for one time step, `Limit.thick_decay` in
  [`WilsonThick`](../lean/math/WilsonThick.lean) for any number);
- the theorem about the box, with the constants given above (`Limit.tension_width` in
  [`WilsonBreadth`](../lean/math/WilsonBreadth.lean));
- the bounds for \(\sigma\) in all dimensions, with explicit constants (`Limit.tension_dim` and
  `Limit.tension_dim_log` in [`WilsonSharp`](../lean/math/WilsonSharp.lean)). In particular
  \(\sigma\le5\cdot10^{11}\lambda^2\log(1/\lambda)\) for \(d=3\) (`Limit.tension_plane`) and
  \(\sigma\le7\cdot10^{21}\lambda^3\) for \(d=4\) (`Limit.tension_cube`);
- \(\sigma\le C\lambda^2\) for \(d\ge3\) without the logarithm (`Limit.tension_uniform` in
  [`WilsonUniform`](../lean/math/WilsonUniform.lean)). Here \(C\) depends only on \(d\), and it is not
  explicit. An earlier proof with a constant that also depends on \(N\) is `Limit.tension_quadratic` in
  [`WilsonQuadratic`](../lean/math/WilsonQuadratic.lean).

The last bound is better than the others only for \(d=3\). For small \(\lambda\) its proof does not use
the theorem about the box. The logarithm comes from the energy of a thin line, so the string is made of
thick lines. The lattice is divided into blocks, and the line between two neighbouring blocks is a
unitary average of the parallel transports that start at the sites of a block. This is repeated until
the lines have a width of order \(1/\lambda\). The main steps are:

- one step between two time slices is not worse than independent noise on the links (`Limit.one_step` in
  [`WilsonSmear`](../lean/math/WilsonSmear.lean));
- such noise changes a line of any level by at most a constant times \(\sqrt\lambda\) (`noise_fine` in
  [`WilsonNoiseLevel`](../lean/math/WilsonNoiseLevel.lean));
- \(s\) steps cost only \(\sqrt s\) times as much as one step, by reflection positivity
  (`Limit.climb_fine` in [`WilsonOneSide`](../lean/math/WilsonOneSide.lean));
- so the loops made of lines of length \(\ell\) are close to 1 as long as \(\lambda\ell\) is small. The proof is
  an induction over the levels (`Limit.levels_fine` in [`WilsonEveryFine`](../lean/math/WilsonEveryFine.lean));
- a string of length \(c/\lambda\) made of such lines hardly changes in the time \(c/\lambda\), and this
  bounds \(\sigma\) (`Limit.fat_string` in [`WilsonFatString`](../lean/math/WilsonFatString.lean)).

The constant does not depend on \(N\), because a matrix function \(F\) of the links is measured only in the
norms \((\mathbb E\frac1N\operatorname{Tr}(F^*F)^{p/2})^{1/p}\). In these norms the noise on one link has the size
\(C\sqrt{p\lambda}\) for every \(N\). For the third step one then needs exponential moments of a sum of matrices that do
not commute. The proof uses the method of the multivariate Golden–Thompson inequality
(`golden` in [`TraceGolden`](../lean/math/TraceGolden.lean) and `Mirror.edge` in
[`TraceEdge`](../lean/math/TraceEdge.lean)).

The sharp bounds hold for every group with orthonormal skew-Hermitian matrices \(X_k\) in its Lie algebra for
which \(\sum_kX_k^*X_k\) is a positive scalar (`Generators` in
[`WilsonGenerators`](../lean/math/WilsonGenerators.lean)). The matrices for U(N) and SU(N) are in
[`UnitaryGenerators`](../lean/math/UnitaryGenerators.lean). The proof moves the time-like links near one side of
the loop, one time step after the other, and integrates by parts:

- the two-sided bounds for loops (`Limit.two_sided` for \(d\ge4\) and `Limit.two_sided_plane` for \(d=3\) in
  [`WilsonTwoSided`](../lean/math/WilsonTwoSided.lean));
- the exponential decay in \(T\) for all loops and all \(\beta>0\) (`decay` in
  [`WilsonLoopDecay`](../lean/math/WilsonLoopDecay.lean));
- the bounds for the static potential ([`WilsonPotential`](../lean/math/WilsonPotential.lean));
- the largest possible boxes (`Limit.near_side` and `Limit.near_plane` in
  [`WilsonNear`](../lean/math/WilsonNear.lean)).

In Lean the weight is \(\exp(-\beta\sum_p(1-\operatorname{Re}\operatorname{tr}\rho(U_p)/N))\), so
\(\lambda=N^2/\beta\) there. The dimension is \(D+3\), where \(D\) is the instance argument
`Extra.D`. Its default value is 1, so statements without the variable `[Extra]` are about four
dimensions. `[Deep]` means \(D>0\). The checks are
[`CheckWilsonSharp`](../lean/checks/CheckWilsonSharp.lean) for \(\sigma\),
[`CheckWilsonUniform`](../lean/checks/CheckWilsonUniform.lean) for the bound without the logarithm, and
[`CheckWilsonPerimeter`](../lean/checks/CheckWilsonPerimeter.lean) for the loops, with the statements for SU(n)
and an explicit dimension. [`CheckWilsonTwoSided`](../lean/checks/CheckWilsonTwoSided.lean) has the sharp
bounds for SU(n) and U(n). Two earlier and weaker bounds for \(\sigma\) are still in the library, in
`WilsonPerimeter` (\(\lambda^2\) and \(\lambda^2\log^2(1/\lambda)\)) and in
[`WilsonWeakTension`](../lean/math/WilsonWeakTension.lean).

There is no lower bound for \(\sigma\), and nothing about a continuum limit. For SU(N) the order
\(\lambda^2\) is expected in three dimensions, uniformly in \(N\), so there the bound \(C\lambda^2\) has the right order. In four
dimensions the true string tension of SU(N) is expected to be exponentially small.

We found no earlier proof of the bounds. Borgs and Seiler (Comm. Math. Phys. 91, 1983) prove
deconfinement for up to a constant times \(1/\lambda\) time layers, with the same factor
\((1+2\lambda)^{L}-1\) for a straight line. Their inequalities between string tensions bound
\(\sigma\) only from below. Simon and Yaffe (Phys. Lett. B 115, 1982) proved upper bounds for loops by a
perimeter law. For U(1) in three dimensions with the Villain action, Ito (Nucl.
Phys. B 205, 1982) has a much smaller upper bound. For U(1) in four dimensions \(\sigma=0\) at weak
coupling (Guth 1980, Fröhlich and Spencer 1982).

## The string tension depends only on the centre

Let \(d\ge3\) and \(\beta>0\), with any compact gauge group \(G\) and a faithful unitary representation in the
action. Let \(P\) be any limit of cubic periodic lattices of even side. For a unitary representation \(S\) of
\(G\) let \(\sigma_S\) be the string tension of the Wilson loops in \(S\).

- If the centre of \(G\) acts in \(S\) and in \(S'\) by the same scalars, then \(\sigma_S=\sigma_{S'}\)
  (`Limit.centre_tension`). If it acts trivially, then \(\sigma_S=0\).
- If \(P\) also clusters in the mean along one axis, then
  \(\sigma_{S\otimes S'}\le\sigma_S+\sigma_{S'}\) (`Limit.split_tension`). This holds if the translation along that
  axis is ergodic (`clusters_ergodic`), and in four dimensions if \(\beta\le1/1152\)
  (`Limit.clusters_strong`).

For SU(n) the first statement says that the string tension \(\sigma_k\) depends only on the \(n\)-ality \(k\). The
second one gives \(\sigma_{k+l}\le\sigma_k+\sigma_l\), so \(\sigma_k\le\min(k,n-k)\,\sigma_1\). If \(n\) is prime,
then either all \(\sigma_k\) with \(k\not\equiv0\) are positive or all are zero.

With the bounds for \(\sigma_1\) at weak coupling this bounds the string tensions of all irreducible
representations at once. For SU(2) and SU(3) each of them is \(0\) or \(\sigma_1\) (`special_two_values`). So in
every limit \(P\) with \(\lambda=n^2/\beta\le1/4\) each is at most \(C_d\lambda^{d-1}\) for \(d\ge4\)
(`small_dim`) and at most \(C\lambda^2\) for \(d=3\) (`all_quadratic`), however large the representation is. For
\(n\ge4\) there is a factor \(\lfloor n/2\rfloor\), and \(P\) has to cluster in the mean (`all_dim`,
`all_quadratic`).

There is also a bound for every charge in every limit \(P\), without the assumption that \(P\) clusters. Let the
centre act in \(S\) as in \(\rho^{\otimes m}\), and let \(4m^2\lambda\le1\). Then \(\sigma_S\) is at most
\(C_d(m^2\lambda)^{d-1}\) for \(d\ge4\) (`Limit.power_dim`) and at most
\(5\cdot10^{11}(m^2\lambda)^2\log(1/(m^2\lambda))\) for \(d=3\) (`Limit.power_plane`). For SU(n) one can take
\(m=\min(k,n-k)\), where \(k\) is the \(n\)-ality. So for \(\beta\ge n^4\) one bound holds for all irreducible
representations: in four dimensions \(\sigma_S\le1.1\cdot10^{20}\,(n^4/\beta)^3\) (`every_cube`). The proof repeats
the box argument for the string tension with loops in \(\rho^{\otimes m}\). The weight of a link is the product
of \(m\) equal weights with \(\beta/m\), so each of the \(m\) factors gets its own independent noise.

The full written proofs are in the draft [centre-charge.tex](centre-charge/centre-charge.tex), with the
earlier work. The first statement was expected, because gluons can screen everything about a charge except the
action of the centre. For a trivial action of the centre stronger results are known (Nissim 2026, and for
adjoint loops already Evertz, Jansen, Kastrup, Fredenhagen and Marcu 1987). For a non-trivial action, and for
the second statement, we found no earlier proof.

**Nothing here shows that a string tension is positive**, and nothing is said about a continuum limit.

The modules are in the namespace `Theory.WilsonScreening`. The last ones are
[`WilsonCentreTension`](../lean/math/WilsonCentreTension.lean),
[`WilsonSplit`](../lean/math/WilsonSplit.lean), [`WilsonNality`](../lean/math/WilsonNality.lean) and
[`WilsonWeakCharge`](../lean/math/WilsonWeakCharge.lean). The bound without clustering is in the namespace
`Theory.WilsonCopies`, and its last module is
[`WilsonPowerTension`](../lean/math/WilsonPowerTension.lean).
[`WilsonAdjoint`](../lean/math/WilsonAdjoint.lean) shows that the static potential of an adjoint charge is
bounded at every \(\beta>0\). The checks are [`CheckWilsonCentre`](../lean/checks/CheckWilsonCentre.lean),
[`CheckWilsonNality`](../lean/checks/CheckWilsonNality.lean),
[`CheckWilsonWeakCharge`](../lean/checks/CheckWilsonWeakCharge.lean),
[`CheckWilsonPowerTension`](../lean/checks/CheckWilsonPowerTension.lean) and
[`CheckWilsonScreening`](../lean/checks/CheckWilsonScreening.lean).

## The mass gap at strong coupling

[`WilsonInfinite`](../lean/math/WilsonInfinite.lean) shows that for
\(0\le\beta\le1/1152\) there is only one limit:

- the mean of every continuous observable converges (`state_tendsto`);
- the limit is the only probability measure on configurations of
  \(\mathbb Z^4\) that satisfies the single-link conditional equations of the
  Wilson weight (`state_gibbs`, `gibbs_unique`);
- two local observables separated by \(n\) time steps have connected
  correlation at most \(C\,q^n\) for every \(q\le1\) with \(q>0\) and
  \(q\ge576\,\beta\), where \(C\) depends on the observables (`cluster_rate`).

The conditional equations are stated in integrated form: averaging any
continuous observable over one link with its local weight does not change its
mean.

It follows that \(\|T\psi\|\le576\,\beta\,\|\psi\|\) whenever
\(\psi\perp\Omega\) (`Realizes.strong_rate` in
[`WilsonVacuum`](../lean/math/WilsonVacuum.lean)). The factor is at most
\(1/2\), so the mass is at least \(\log2\). For \(0<\beta\le1/1152\) both
bounds together give

\[
 \log(1/\beta)-\log576\;\le\;\text{mass}\;\le\;
 4\log(1/\beta)+140\,\beta+\log(49152\,N^{10}).
\]

The mass therefore grows like \(\log(1/\beta)\) as \(\beta\to0\). The two
coefficients differ. For SU(2) the strong-coupling series for the lightest
glueball starts with \(-4\log u\), where \(u=\beta/4+\cdots\)
([Langelage, Münster and Philipsen](https://arxiv.org/abs/0805.1163), eq. 29).
That agrees with the coefficient 4 of the upper bound.

The constant \(C\) above depends on the observable, but the bound on \(T\)
does not. That step is general and is proved in
[`ReflectionGap`](../lean/math/ReflectionGap.lean): if
\(f(n)^2\le a f(2n)\) and \(f\) is bounded, then \(f(n)\le a\). Apply it to
\(q^{-2n}\|T^n\psi\|^2\) with \(a=\|\psi\|^2\), first for observables and then
for all \(\psi\perp\Omega\) by continuity.

No positive lower bound on the mass is proved for \(\beta>1/1152\).

## The area law

For a rectangle with sides \(r\) and \(T\) in any coordinate plane of
\(\mathbb Z^4\), and \(0\le\beta\le1/1152\),

\[
 |W(r,T)|\le 8n^3\,(32\,n^2\,2^{-r})^T .
\]

This is `special_area_law` in
[`WilsonStrongCoupling`](../lean/math/WilsonStrongCoupling.lean). The decay
rate per unit area is \(\log 2\). The factor \((32n^2)^T\) grows with the side
\(T\) only, so the bound is useful once \(2^r>32n^2\). For SU(3) that means
\(r\ge9\).

The proof cuts the lattice into slabs orthogonal to the direction of \(T\).

1. Freeze every link that does not point in that direction. Links pointing in
   that direction in different slabs are then independent, at any real
   \(\beta\). The loop is bounded by a product of \(T\) correlations, each of
   two links at distance \(r\) in one slab
   ([`loop_reduction`](../lean/math/WilsonAreaLaw.lean)).
2. The centre of SU(n) contains \(e^{2\pi i/n}\). Multiplying all links of one
   slab by it preserves the weight, so the mean of a single link is zero.
3. For \(\beta\le1/1152\) the frozen slab has exponential clustering with a
   constant independent of the frozen links, which bounds each correlation by
   \(8\cdot2^{-r}\).

On a periodic lattice the same bound holds for \(2r\le L\) and \(T\le L\), with
no dependence on \(L\). The earlier `WilsonLinks.area_law` was a
\(\beta\to0\) statement with a constant that depended on the box.

Step 1 has no restriction on \(\beta\). An area law at larger \(\beta\) would
follow from decay of the two-link correlation in one slab, uniformly in the
frozen links. That uniformity is a strong requirement and is not proved.

## The public Wilson law

[`CheckLatticeMass`](../lean/checks/CheckLatticeMass.lean) restates the results
for `wilsonLaw` and the public gauge groups, with time along the public time
axis:

- at every real \(\beta\), limits and transfer operators exist
  (`exists_infinite`, `exists_transfer`), and the lattice mass is the mass of
  the gauge-invariant states (`gauge_mass`);
- at every \(\beta\ge0\) one step in time is a positive operator
  (`positive_step`), and one time step of gauge-invariant local observables
  decides the lattice mass (`one_step`);
- at every \(\beta>0\) the time step is injective on the physical states
  (`step_kernel`). They have exactly one Hamiltonian (`has_hamiltonian`), and
  its lowest energy above the vacuum is the lattice mass (`lowest_energy`).
  This holds for every public gauge group, because these are groups of
  matrices;
- the lattice mass is finite for every gauge group with more than one element
  and every \(\beta>0\), with the bound above (`finite_mass`);
- for \(0<\beta\le1/1152\) the two-sided bound holds (`mass_between`) and the
  limit is unique (`unique_infinite`);
- in the same range the area law holds on periodic lattices for every gauge
  group with a central element \(z\) such that \(1-z\) is invertible
  (`area_law`). SU(n) with \(n\ge2\) is built as a public gauge group
  (`special`) and satisfies this (`special_area_law`).

Every simple group in the public sense has more than one element
(`simple_nontrivial`).

In every Wilson family that meets the public regularity condition, \(\beta\)
eventually exceeds \(1/1152\) as the spacing goes to zero. The upper bound still
applies there, but it grows with \(\beta\), so it gives no information about
the mass in physical units.

## Checks

[`CheckWilsonStrongCoupling`](../lean/checks/CheckWilsonStrongCoupling.lean),
[`CheckWilsonMassBound`](../lean/checks/CheckWilsonMassBound.lean),
[`CheckWilsonPositive`](../lean/checks/CheckWilsonPositive.lean),
[`CheckWilsonHamiltonian`](../lean/checks/CheckWilsonHamiltonian.lean),
[`CheckWilsonCritical`](../lean/checks/CheckWilsonCritical.lean) and
`CheckLatticeMass` spell out the definitions and list the axioms of the
theorems. All use only `propext`, `Classical.choice` and `Quot.sound`. The last
one needs the public definitions and is run by
[`check_wilson_frontier.py`](../lean/checks/check_wilson_frontier.py).
