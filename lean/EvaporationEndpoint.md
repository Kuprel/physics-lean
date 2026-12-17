# Does the outgoing radiation preserve the input?

[Full collapse problem](EvaporationProblem.md) · [Endpoint condition](UnsolvedTargets.lean) · [Endpoint checks](CheckEvaporationEndpoint.lean) · [Finite packet example](ShellEvaporation.md)

**Open.** No microscopic evolution of a collapsing star is constructed
here. The results below test proposed maps and show which inferences from
the energy budget would be invalid. A solution must derive the radiation,
its correlations and the fate of any inaccessible degrees of freedom from
the same gravitational dynamics. The [2026 review of black-hole thermodynamics](https://www.nature.com/articles/s42254-026-00942-9)
lists the information paradox among the open problems.

## Two evolutions with identical energy statistics

In the [two-state example](CheckEvaporationRecords.lean), a visible
qubit is accompanied by an inaccessible label. For input $|i\rangle$,
with $i=0,1$, compare the two joint isometries

$$
 |i\rangle\longmapsto |i\rangle_K|e_0\rangle_E,\qquad
 |i\rangle\longmapsto |i\rangle_K|e_i\rangle_E.
$$

Here $K$ denotes the radiation and $E$ the inaccessible system.
The labels $e_0,e_1$ are orthogonal. Both cost $1/(n+2)$ units of energy.
The incoming energy is one and the outgoing qubit carries the balance.
Both models conserve energy at every $n$ and give the same visible state
for either basis input. The energy in $E$ tends to zero. By construction
neither model designates any outcome as a remnant.

For $(|0\rangle+|1\rangle)/\sqrt 2$ and $(|0\rangle-|1\rangle)/\sqrt 2$
the first map preserves the sign. The second gives the same visible
mixture $I/2$ for both inputs. Tracing out the orthogonal labels removes
the off-diagonal matrix element. The effect persists in the limit.
Lean proves both outcomes against the same scattering predicate.

An external reference makes the distinction measurable by a single number
in this example. Prepare $(|0\rangle|0\rangle+|1\rangle|1\rangle)/\sqrt2$
and keep the second qubit outside. The purity is $\mathrm{Tr}(\rho^2)$.

| State tested | Same hidden label | Input recorded |
| --- | ---: | ---: |
| Radiation from either basis input | 1 | 1 |
| Radiation and reference from the Bell input | 1 | $1/2$ |

The [checked calculation](CheckEvaporationRecords.lean) also bounds how
well a single hidden state can describe the second model. For every
unit vector $u$ of the hidden system, at least one basis input puts
probability at least $1/2$ outside the line spanned by $u$. The squared
overlaps of $u$ with $e_0$ and $e_1$ sum to at most one.

This example deliberately allows an inaccessible system. It does not
establish that such a system exists in gravity. Radiation at arbitrarily
low energy in the original region belongs in the measured output.
An argument that treats it as inaccessible changes the question.

### Can every pure input give pure radiation and still lose information?

Yes. In the [erasure example](CheckEvaporationErasure.lean), let $v$ be
any fixed unit vector in the radiation space. Give the hidden system a
copy of the finite-dimensional input space with zero assigned energy.
The joint evolution and the reduced map are

$$
 |\psi\rangle\longmapsto |v\rangle_K|\psi\rangle_E,\qquad
 \Phi(|\psi\rangle\langle\chi|)
   =\langle\chi|\psi\rangle\,|v\rangle\langle v|.
$$

The joint evolution preserves inner products. The radiation has unit
trace and purity one for every unit input. All the information about
the input is in $E$. For two orthogonal unit inputs entangled with a
reference qubit with equal amplitudes, the radiation and reference end
in $|v\rangle\langle v|\otimes I_2/2$, of purity $1/2$. Lean verifies
these limits for any Hilbert basis of the radiation space.

Choosing $v$ to match the radiation of one particular collapse state
makes every radiation measurement on that state agree with the proposed
answer. The model assumes an inaccessible zero-energy memory and assigns
no labels to the remnant set. Whether gravity allows such a memory is
part of the physical problem.

## What the spectrum tells us about mass loss

For one massless scalar, [HawkingFlux.Channel.hawking](FromAxioms/HawkingFlux.lean#L178)
gives a late-time occupation for a specified partial wave on a fixed
Schwarzschild exterior. [ScalarLuminosity.luminosity](FromAxioms/ScalarLuminosity.lean#L101)
counts outgoing packets per unit time and sums the angular modes for
a stationary spectrum. They have different hypotheses. Using the first
result in the second requires the scattering and convergence assumptions
to hold across the spectrum.

Suppose the transmission probability in each partial wave is a function
$\Gamma_\ell(x)$ of $x=GM\omega$ alone. Assume convergence of the energy
integrals and the angular sum. In units $c=k_B=1$ the substitution
$x=GM\omega$ gives

$$
\begin{aligned}
P(M)
 &= \sum_{\ell\ge0}\frac{2\ell+1}{2\pi}
    \int_0^\infty\frac{\hbar\omega\,\Gamma_\ell(GM\omega)}
                           {e^{8\pi GM\omega}-1}\,d\omega
  = \frac{\hbar\kappa}{G^2 M^2},\\
\kappa
 &= \sum_{\ell\ge0}\frac{2\ell+1}{2\pi}
    \int_0^\infty\frac{x\,\Gamma_\ell(x)}{e^{8\pi x}-1}\,dx .
\end{aligned}
$$

Both $\omega$ and $d\omega$ supply a factor $1/(GM)$. The greybody factors
remain in $\kappa$. For context, [Page's massless emission calculation](https://doi.org/10.1103/PhysRevD.13.198)
evaluates emission rates for specific particle species.

Set $A=\hbar\kappa/G^2$. On an interval $[a,b]$ of slow evaporation, assume
the energy balance $M'=-P(M)(1+\delta)$ with $|\delta|\le\epsilon$.
Since $(M^3)'=-3A(1+\delta)$, the mean value theorem gives

$$
 \left|M(b)^3-M(a)^3+3A(b-a)\right|\le 3|A|\epsilon(b-a).
$$

[The Lean calculation](FromAxioms/EvaporationFlux.lean) starts with the
displayed spectral form and proves the scaling and the error estimate.
It leaves the transmission functions and the bound on time-dependent
backreaction to the physical model. The estimate only applies on intervals
where those assumptions hold. It gives no verdict on the endpoint.

## Reconstructing one isometry

Let $H$ be the nonzero collapse sector and $K$ the outgoing Hilbert space
of the original asymptotic region, including soft modes. Let $U_t,W_t$ be
their time translations with consistent energy origins. Write

$$
 F(\psi,\chi;x,y)=\langle x|\Phi(|\psi\rangle\langle\chi|)|y\rangle .
$$

The [Lean criterion](FromAxioms/EvaporationEndpoint.lean) uses three basic
properties of the map. For fixed $\chi,y$ there is a linear operator $A$
such that $F(\psi,\chi;x,y)=\langle x|A\psi\rangle$. Swapping the two
inputs and the two test vectors gives the complex conjugate. Diagonal
entries $F(\psi,\psi;x,x)$ are nonnegative. These properties alone allow
loss of information.

In addition to showing that no remnant survives, prove the following three
identities for all vectors and times. Here $(b_i)$ is a Hilbert basis of $K$.

1. **Trace.** $\sum_i F(\psi,\chi;b_i,b_i)=\langle\chi|\psi\rangle$.
2. **Coherence.**
   $F(\psi,\chi;x,y)F(a,a;z,z)=F(\psi,a;x,z)F(a,\chi;z,y)$.
3. **Energy.** $F(U_t\psi,\chi;W_t x,y)=F(\psi,\chi;x,y)$.

Trace and positivity give some $c=F(a,a;z,z)>0$. Set
$\langle x|V\psi\rangle=F(\psi,a;x,z)/\sqrt c$ using the linear column.
The second identity factors every entry through this same $V$.
Summing over the basis gives $V^\dagger V=I$. The third identity gives
$VU_t=W_tV$. Acting on only one side detects an energy offset that would
cancel if both sides were shifted. Conversely, any such isometry gives all
three identities by substitution. The remnant probability is checked
independently.

## Why a two-level reference suffices

For any input pair $\psi,\chi$ that are not both zero, prepare

$$
 |\Omega\rangle=\frac{|\psi\rangle|0\rangle+|\chi\rangle|1\rangle}
 {\sqrt{\|\psi\|^2+\|\chi\|^2}} .
$$

The 01 reference block of the output is
$\Phi(|\psi\rangle\langle\chi|)/(\|\psi\|^2+\|\chi\|^2)$. Requiring the
same $V$ to work for every such probe fixes all off-diagonal terms,
including those between inputs with identical conserved charges.

[Lean treats joint mixed states](FromAxioms/EvaporationReference.lean)
as countable ensembles of unnormalized vectors $p_n$ with components
$p_{ni}\in H$ in a finite reference basis and
$\sum_n\sum_i\|p_{ni}\|^2=1$. This representation includes a pure state
by taking a single nonzero vector. For a mixed state one can absorb the
square roots of the mixture probabilities into the vectors. Lean works
directly with this representation.

Each output block has matrix elements

$$
 \sum_n F(p_{ni},p_{nj};x,y)
   =\sum_n\langle x|Vp_{ni}\rangle\langle Vp_{nj}|y\rangle .
$$

Both series converge absolutely. The magnitude of each summand is bounded
by $\|x\|\|y\|\sum_k\|p_{nk}\|^2$. Thus the same isometry works for
every finite reference and every normalized ensemble. The two-level
probe proves the converse. In Lean, `qubit_suffices` requires this test for
**every** normalized pair with the same $V$. One chosen pair would only
check one off-diagonal input.

## What can go wrong when the cutoff is removed?

Fix a Hilbert basis $(e_n)$ of an infinite outgoing space. At regulator
$n$, send a one-dimensional input $z$ to $z e_n$. Use trivial time
translations and zero remnant probability. Every regulated map is an
isometry, yet for fixed $x,y$ the matrix element
$\langle x|e_n\rangle\langle e_n|y\rangle$ tends to zero. The limiting
kernel has trace zero. Summing first always gives trace one. This is a
counterexample to interchanging those operations, independent of the
black-hole dynamics.

The [limit theorem](FromAxioms/EvaporationLimit.lean) uses common input and
output spaces and a specified order of limits. Suppose all regulated
matrix elements $F_\lambda$ and remnant probabilities converge.
For sufficiently late regulators assume the three basic properties
above. For fixed $\psi,\chi,y$ require a finite bound

$$
 |F_\lambda(\psi,\chi;x,y)|\le C_{\psi,\chi,y}\|x\|
$$

for all $x$ and all sufficiently late regulators. The
[proof for the limiting map](CheckEvaporationEndpoint.lean) passes the
algebraic identities and positivity to the limit. The bound gives a
continuous functional of $x$ after conjugation. Riesz representation
recovers the output vector, which depends linearly on $\psi$. Thus the
limiting kernel itself has the three required properties.

Under these hypotheses the scattering statement holds **if and only if**
all four conditions below hold.

* Remnant probabilities tend to zero for every unit input.
* For every $\psi,\chi$ and $\epsilon>0$ there is a finite set $S_0$ of
  basis modes. For any finite $S\supseteq S_0$, eventually in the chosen
  limit,
  $|\sum_{i\in S} F_\lambda(\psi,\chi;b_i,b_i)-\langle\chi|\psi\rangle|<\epsilon$.
  How far to take the limit may depend on $S$.
* The difference between the two sides of the coherence identity for
  $F_\lambda$ tends to zero for every fixed choice of vectors.
* The difference between the two sides of the energy identity tends to
  zero for all times and test vectors.

The trace condition follows by passing to the limit on each fixed finite
set with tolerance $\epsilon/2$. The reverse implication uses convergence
on the same finite sets. The other identities involve only finite products
and differences.

One sufficient estimate for the trace condition is available when each
regulated map preserves trace. Choose a nonnegative weight $w_i$ whose
sublevel sets are finite. For each pair $\psi,\chi$, bound

$$
 \sum_{i\in S}w_i |F_\lambda(\psi,\chi;b_i,b_i)|\le C_{\psi,\chi}
$$

uniformly over finite $S$ and sufficiently late regulators. Outside the
finite set with $w_i<B$, the absolute tail is at most $C_{\psi,\chi}/B$.
An energy bound can serve this purpose only if it controls the escaping
modes. A space with infinitely many modes below a fixed energy needs
additional control for this argument.

## When can the hidden system stay occupied?

Suppose the theory supplies a [decomposition into orthogonal hidden states](FromAxioms/EvaporationRecords.lean)
at each regulator. Write $B\psi$ for the radiation amplitude with an empty
hidden sector, and $A_j\psi$ for the amplitudes with nonempty labels $j$.
The number of labels can grow with the regulator. The joint norm is
conserved, so $\|B\psi\|^2+\sum_j\|A_j\psi\|^2=\|\psi\|^2$.
Any designated remnants are among the nonempty labels.

Include $B$ among the $A_j$ as the empty label. For a unit hidden vector
$u$ define

$$
 P_u\psi=\sum_j\overline{u_j} A_j\psi,\qquad
 d_u(\psi)=\|\psi\|^2-\|P_u\psi\|^2.
$$

On a unit input $d_u$ is the probability of finding the hidden system
outside the line spanned by $u$. The [common state theorem](FromAxioms/EvaporationDecoupling.lean)
asks for **one** $u_\lambda$ at each regulator such that
$d_{u_\lambda}(\psi)\to0$ for every fixed $\psi$. It allows the line to
change with the regulator. The convergence is pointwise in the input.

Assume the radiation matrix elements converge. Then
`scattering_iff_common` in the [endpoint checks](CheckEvaporationEndpoint.lean)
shows that the desired scattering property is equivalent to the common
state condition together with the trace test, the energy identity and
zero remnant probability. In particular, a common hidden state can contain
excitations. A common state containing a remnant would fail the separate
remnant test.

For sufficiency, the error in a regulated matrix element obeys

$$
\left|F_\lambda(\psi,\chi;x,y)-
 \langle x|P_u\psi\rangle\langle P_u\chi|y\rangle\right|
 \le \|x\|\|y\|\|\chi\|\sqrt{d_u(\psi)} .
$$

The bound is independent of the number of hidden labels. The projected
products satisfy the coherence identity at every cutoff, so the limiting
kernel does too. For necessity, suppose the limiting map is given by $V$.
Fix any one unit input $a$ and normalize the hidden vector with components
$\langle Va|A_j a\rangle$. Its norm tends to one. The terms
$\operatorname{Re} F_\lambda(\psi,a;V\psi,Va)$ tend to $\|\psi\|^2$.
Expanding a squared distance then gives the stronger statement

$$
 \sum_j\|A_j\psi-u_{\lambda,j}V\psi\|^2\longrightarrow0
 \qquad\text{for every fixed }\psi .
$$

## Testing purity without knowing the isometry

Use the same joint model and assume convergence of every fixed matrix
element to $F$. Fix **one** nonzero input $a$ and vary $\psi$ over the
entire input space. Prepare the normalized two-level probe above with
$\chi=a$. Keep the reference. Let $v_0=\psi$, $v_1=a$ and
$N=\|\psi\|^2+\|a\|^2$. For a finite window $S$ in the radiation basis,
compute

$$
 Q_S(\psi,a)=\frac{1}{N^2}\sum_{r,t=0}^1\sum_{i,j\in S}
    |F(v_r,v_t;b_i,b_j)|^2.
$$

This is the purity of the joint output compressed to $S$. The only
normalization is by the input weight. **Take the physical limit for fixed
matrix elements first, then enlarge $S$.** Reversing this order would let
the escaping example above pass.

The [Lean theorem](CheckEvaporationEndpoint.lean) `scattering_iff_pure`
shows that the scattering property is equivalent to three requirements
in this model.

* $Q_S(\psi,a)\to1$ for every $\psi$ as the finite windows exhaust the basis.
* The one-sided energy identity holds for all times and vectors.
* The remnant probability vanishes for every unit input.

No candidate $V$ or additional trace hypothesis is needed for this test.
In particular, the purity for a single input or a single Bell pair is
insufficient in general.

The [proof](FromAxioms/EvaporationPurity.lean) uses the Gram matrix of
hidden vectors. Write $p_i(v)=F(v,v;b_i,b_i)$. Cauchy–Schwarz gives

$$
 0\le p_i(\psi)p_j(a)-|F(\psi,a;b_i,b_j)|^2
 \le N^2(1-Q_S(\psi,a))\qquad(i,j\in S).
$$

Indeed the squared trace of the compressed output bounds its purity and
is at most one. All the individual differences are nonnegative. As the
purity tends to one, the diagonal trace for each input tends to its input
weight. Polarization recovers every off-diagonal trace. Each displayed
difference also vanishes. Choose a mode $j$ with $p_j(a)>0$. The resulting
identity

$$
 \sum_i |F(\psi,a;b_i,b_j)|^2=p_j(a)\|\psi\|^2
$$

forces a common hidden state. At each regulator normalize the hidden
vector with entries $\langle b_j|A_k a\rangle$ over hidden labels $k$.
For a fixed finite set of modes, Bessel's inequality bounds the regulated
sum on the left by the probability of mode $j$ on $a$ times
$\|P_{u_\lambda}\psi\|^2$. Passing to the limit on that finite set and
then enlarging it forces $d_{u_\lambda}(\psi)\to0$. Conversely, an
isometry factors all four blocks and gives purity one in the limit.

The remaining physics includes deriving this limit of joint purities
from collapse. The joint decomposition, its norm conservation and the
choice of accessible modes must themselves be justified by that theory.

## What a bound on hidden energy can prove

Return to the notation in which $j$ ranges over nonempty labels only.
For an input $\psi$, define the nonempty probability $p$, its mean energy
$D$ and the part $s(\delta)$ carried by labels with cost $E_j<\delta$.
For $E_j\ge 0$ and any $\delta>0$,

$$
 p=\sum_j\|A_j\psi\|^2
 \le \underbrace{\sum_{E_j<\delta}\|A_j\psi\|^2}_{s(\delta)}
   +\frac{1}{\delta}\underbrace{\sum_j E_j\|A_j\psi\|^2}_{D}.
$$

If $D\to0$, then $p\to0$ exactly when the following condition holds.
For every input and every $\epsilon>0$, choose a fixed $\delta>0$
such that $s(\delta)<\epsilon$ for all sufficiently late regulators.
A uniform positive lower bound on the costs suffices. Both examples above
violate this condition because the labels become arbitrarily cheap.
The first example still preserves the input, so this sufficient condition
is stronger than the desired conclusion.

The [conditional theorem](FromAxioms/EvaporationTests.lean) also requires
convergent radiation matrix elements and remnant probabilities, the finite
mode trace test above, and $B U_t=W_t B$ at sufficiently late regulators.
Under those assumptions, $p\to0$ rules out a remnant. It bounds the
difference between the full kernel and the empty-sector contribution by
$\|x\|\|y\|(p(\psi)+p(\chi))$. Consequently the coherence and energy
identities pass to the limit, giving one isometry on the full input sector.
Deriving the decomposition and these bounds from gravity remains open.

## Running the checks

From the repository root run `bash lean/check-evaporation.sh`.
[Build and audit details](EvaporationProblem.md#running-the-checks)
