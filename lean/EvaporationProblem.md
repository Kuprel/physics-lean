# What a solution of the evaporation problem must establish

[Question in todo.txt](../todo.txt) · [Lean targets](UnsolvedTargets.lean) · [Definitions and reductions](FromAxioms/EvaporationStatement.lean) · [Proof audit](CheckEvaporationProblem.lean)

**Draft formalization.** The map currently uses `evaporationScattering`. The full audit still needs `EvaporationReadability.lean` and the proposed collapse targets in `UnsolvedTargets.lean`. See the [roadmap](EvaporationRoadmap.md) for the checked results and remaining work.

**Open.** The two model-specific goals take a microscopic model and its instruments as
input. Neither takes a radiation channel, a surviving mass or a proposed
answer as input. The missing result is a construction of an independently
motivated microscopic theory and a derivation of the required facts about it.

| Claim for a fixed `S` | Exact obligation |
| --- | --- |
| `evaporationFromCollapse S` | Establish incoming distinguishability, the physical comparisons and convergence. Prove recovery by one energy-preserving isometry with zero remnant probability. |
| `evaporationCounterexample S` | Establish the same input, physical and limit tests. Exhibit a failure of at least one recovery requirement. |
| Neither claim | Possible if the inputs include an invisible label, the proposed theory never forms a black hole, the low-energy comparison fails or observations have no probability-preserving limit. |

A counterexample can fail through a remnant or an energy mismatch alone.
Calling every such failure destruction of quantum information would go too far.
The [finite packet result](ShellEvaporation.md) and the
[abstract endpoint criterion](EvaporationEndpoint.md) remain separate targets.

### What is quantified over

The closed question `evaporationRealizable` asks if there is a single
qualifying experiment. The stronger `evaporationForced` asks whether **at least one**
experiment qualifies and **every** qualifying experiment recovers the
state. The quantifier includes the spaces, Hamiltonians and instruments.
`evaporationCountermodel` asks for a single qualifying experiment with
a negative verdict. These two questions deliberately leave room for
failure of the model class itself.

| Qualifying experiments | `evaporationForced` | `evaporationCountermodel` |
| --- | --- | --- |
| None | False | False |
| At least one, all recover | True | False |
| At least one fails recovery | False | True |

The [`EvaporationStatement.forced_tests` equivalence](FromAxioms/EvaporationStatement.lean)
requires a witness for the positive tests and excludes every witness for
the negative tests. One successful example by itself settles only the
model-specific question. The stronger question concerns exactly the
specialization below. Whether that specialization describes nature is a
separate physical issue.

In Lean, `EvaporationProblem.Qualified` includes the physical comparisons,
probability tests and total detector balance. `EvaporationStatement.Ready`
also requires [apparatus calibration](FromAxioms/EvaporationApparatus.lean)
and [energy control](#preventing-energy-loss-at-infinity). There are
two intermediate formulations. `EvaporationProblem` leaves input
distinctions unchecked. `EvaporationQuestion` tests these distinctions
with general field polynomials. The [two-copy constructions](#why-test-the-incoming-state)
explain what can go wrong with those weaker tests.

## The physical specialization

The question in the list leaves the microscopic theory open. This version
chooses a spherically symmetric semiclassical geometry, a neutral minimally
coupled real massless scalar and the two parity sectors of gravitational
radiation in four dimensions. Units have $c=k_B=1$. $G$ and $\hbar$ are
strictly positive. These choices give concrete equations to prove. They
restrict which models this version can describe.

Fix a [setup](FromAxioms/EvaporationCollapse.lean) before choosing the
comparison evidence. It includes the Hilbert spaces, positive self-adjoint
Hamiltonians, incoming identification, preparation, charge operators,
radiation and local probes, and detectors for residual energy and localized
objects. The following obligations all use this same setup.

### 1. Specify the experiment and the collapse sector

The trial indexed by $k$ can use **any unit vector** in a subspace $H_k$.
The closed span of all **time translates** of these subspaces must be
the full input space $H$. Each $H_k$ contains
an orthogonal pair of equal mean energy. The entire prepared sector is
annihilated by the electric charge and three angular momentum generators.
A tolerance $\epsilon_k$ tends to zero and
$\epsilon_k M_{\mathrm{in}}\ge\sqrt{\hbar/G}$.
`Admissible.arbitrarily_large` checks that this really requires
arbitrarily large initial masses. The final channel test includes coherent
superpositions across the subspaces.

[Microscopic evolution](FromAxioms/EvaporationDynamics.lean) uses a
self-adjoint frequency generator $A=H_{\rm phys}/\hbar$ with its domain.
[Stone's theorem](FromAxioms/StoneConverse.lean) supplies the unique flow
$U(t)$ with derivative $-iA$ at zero. The total space at cutoff $n$ is
a finite orthogonal sum of copies of the **same** outgoing Hilbert space $K$,
indexed by an empty record and labels in $J_n$. Its dimension need not be
finite. No bound independent of $n$ is imposed on the number of labels.

An [incoming wave operator test](FromAxioms/EvaporationIncoming.lean)
ties the preparation $P_n$ to the incident free clock $U_{\rm in}$ and
a fixed identification $I_n$. For each input require

$$
 \lim_{s\to\infty}\lim_{n\to\infty}
 \|P_n\psi-U_n(s) I_n U_{\rm in}(-s)\psi\|=0.
$$

The inner limits must exist. Two preparations passing this test for the
same incident data give evolved vectors whose difference tends to zero
even if the future observation time depends on the cutoff. The outgoing
factor must initially be in a fixed vacuum in the continuum for fresh
preparations in the closed span of the $H_k$. The prepared
total energies must converge to the incident energy on the entire domain
of the incoming Hamiltonian. This includes superpositions from different
mass ranges. At each finite time the detector sum must approach the energy
of the actual microscopic history. Conservation of the latter follows
from self-adjoint evolution.

The source calibration below has a measurable consequence. For each
pair of distinct rays in $H$, an observer in the original asymptotic
region can distinguish the incident states.
More precisely, for unit representatives $\psi,\chi$ there is a
pair-dependent margin $\delta>0$. For every sufficiently large look-back
time $s$ there is a finite polynomial $A_s$ in the specified scalar,
metric and stress probes and their adjoints. It uses positions of
radius greater than $s/2$. Spacetime smearings have compact support
within $s/2$ of time $-s$. The polynomial is fixed before varying $n$.
Writing $v_{n,s}(\psi)=I_n U_{\rm in}(-s)\psi$, require for all
sufficiently large $n$

$$
 \|A_{s,n}\|\le 1,\qquad
 \left|\langle v_{n,s}(\psi),A_{s,n}v_{n,s}(\psi)\rangle
       -\langle v_{n,s}(\chi),A_{s,n}v_{n,s}(\chi)\rangle\right|
 \ge \delta .
$$

The [`visible_iff` theorem](FromAxioms/EvaporationProblem.lean)
allows exactly the same test with $v_{n,s}(\psi)=U_n(-s)P_n\psi$.
The expectation error for a contraction on two unit vectors is at
most twice their distance. The incoming wave comparison therefore
transfers a positive distinguishing margin in either direction.
These observations use no future radiation data.

It matters which states start with an empty detector. The incoming
comparison implies
$\|P_n U_{\rm in}(t)\psi-U_n(t)P_n\psi\|\to0$ at every fixed $t$.
A vacuum condition on all of $H$ would therefore keep the radiation
detector in the vacuum forever. Under recovery
[`Valid.leaves_preparations`](FromAxioms/EvaporationProblem.lean)
shows that every positive-energy trial has some time translate outside
the subspace of fresh preparations.

These requirements exclude a fixed finite input model. The incoming
generator must be unbounded, hence the input space is infinite-dimensional.
The number of available record labels must also tend to infinity. To see
why, take any finite orthonormal family of fresh preparations. Each must project almost
entirely into the initial vacuum sector. Bessel's inequality bounds the sum
of those probabilities by the dimension of that sector, $1+|J_n|$.
This argument constrains the initial capacity and leaves the late record
occupancy open.

### How an incident scalar field can distinguish the inputs

In the scalar specialization the [required calibration](FromAxioms/EvaporationSource.lean)
uses single scalar-field displacements. The laboratory has a free
source Hilbert space $X$, independent of the future radiation space
$K$. On a complex one-particle space, let $W(f)$ be Weyl displacements
with a cyclic Gaussian vacuum $\Omega$. Their vacuum expectations are
$\exp(-\|f\|^2/2)$. Cyclicity means the span of $W(f)\Omega$ is dense.
The [Weyl construction](FromAxioms/WeylConstruction.lean) produces such
operators from a total family with the normalized Gaussian Gram matrix.

For every fresh trial supply a vector in $X$. Time translations of
that vector give labels $\ell_i$ for the translated trials $g_i$.
For each $f$ use a single distant field smearing at each look-back
distance, with the empty experiment at $f=0$. Require its matrix
elements between the two incident preparations $g_i,g_j$ to tend to
$\langle\ell_i,W(f)\ell_j\rangle$ for every pair of labels. These are
past observations with the cutoff removed first. The calibration is a
physical obligation on the source.

The empty experiment gives equality of Gram matrices. The
[isometry extension](FromAxioms/CyclicIsometry.lean) then identifies
the whole incident space with a subspace of $X$. The identification
preserves time translations and energy. Uniform continuity bounds
extend the measured matrix elements from translated trials to all
inputs.

Why does this suffice? Lean [proves](FromAxioms/EvaporationWeyl.lean)
that two pure states with identical displacement expectations differ
by one phase. For the key step, rescale $W(f)\Omega$ to exponential
vectors $e(f)$ with Gram matrix $\exp\langle f,g\rangle$. For any
operator $A$ commuting with every displacement,

$$
 \langle A^\dagger\Omega,e(zf)\rangle
    =\overline{\langle A\Omega,e(-zf)\rangle}.
$$

The left side is holomorphic in $z$ and the right side is
antiholomorphic. The proof of holomorphy uses locally uniform limits
of overlaps with finite sums of exponential vectors. Constancy and
density imply that $A\Omega$ is proportional to $\Omega$, and hence
that $A$ is scalar. Applying this to the projection onto any nonzero
state's closed displacement orbit makes that orbit cyclic too. Equal
expectations now give equal orbit Gram matrices. The resulting
isometry commutes with the displacements, so it too is scalar.

Thus `Laboratory.Matches.visible` proves incident distinguishability.
Calibrations with the same pulses and one-particle clock agree up to the
unique vacuum-preserving unitary identification and a single overall phase.
[`Sourced`](FromAxioms/EvaporationApparatus.lean) requires a laboratory
passing this comparison. The chosen space of preparations is an incident
scalar sector even though the outgoing radiation includes gravity.

### Why test the incoming state?

Consider first the formulation without any incoming distinction. Start
with **any** `Qualified` experiment. Form two orthogonal copies of the
input and total spaces, distinguished by a two-state label that never
changes. The original radiation space and its clock stay fixed. The
two copies of an old record have the same energy and the same
localized-object reading. Both versions of the empty record cost zero.

At each cutoff, [the doubled dynamics](FromAxioms/EvaporationTag.lean)
act by the original generator on each component. The proof includes its
unbounded domain. Trials $2k$ and $2k+1$ use the two copies of the $k$th
subspace. The endpoint still tests their coherent superpositions.
The [comparison proof](FromAxioms/EvaporationSpectator.lean) preserves
the geometry, the field equations, the amplitude estimates before
squaring, the measured spectra, the energy ledger and both stages
of probability tracking. `EvaporationTag.energy_tight` also transfers
control of energy tails. In the original setup, test the two components
of every requested input together at half the tolerance.

For a unit trial $\psi$, write $\psi_0=(\psi,0)$ and
$\psi_1=(0,\psi)$. With the extra label traced out, every regulated
sample satisfies

$$
 \Phi'_z(|\psi_b\rangle\langle\psi_b|)=\Phi_z(|\psi\rangle\langle\psi|),
 \qquad
 \Phi'_z(|\psi_0\rangle\langle\psi_1|)=0.
$$

The new channel erases the relative phase. For the normalized Bell
input of these two states and a reference qubit, the output purity
is at most $1/2$ in every finite observation window, with no
renormalization. If the original model recovers the state, the new
one still has vanishing remnant probability, passes the one-sided
clock test and radiates all the initial mass of every trial.

Consequently `EvaporationTag.countermodel_iff` says the **weaker** class
has a countermodel exactly when that class has any model at all.
`EvaporationTag.not_forced` refutes its nonvacuous universal claim.
Neither theorem constructs a starting model.

The doubled probes give identical incident expectations on $\psi_0$
and $\psi_1$ for every polynomial. `EvaporationTag.excluded` therefore
rules this construction out of **both** sides of the main question.
The new condition is about information physically present at the input.
It leaves open whether that information later becomes inaccessible.

### 2. Recover a geometry and quantum matter

A [smooth chart](FromAxioms/EvaporationDynamics.lean) specifies where
low-curvature comparisons make sense. It has Lorentz signature, a time
function and spatial rotation symmetry in that region. The metric
approaches Minkowski space at order $1/r$ on spatial, incoming and outgoing
cuts. Before and at time zero there is no tested trapped sphere. Later a
whole sphere must have two independent future null normals with negative
expansions. This local test leaves the global fate of the horizon open.

A finite incident pulse at past null infinity supplies the incoming mass.
There is no subsequent incident stress flux. At each $u\ge0$ the far-zone
area and null-coordinate conditions fix a spherical Bondi gauge. In
$t=u+r$ coordinates the mass is read from
$\lim_{r\to\infty} r(g_{00}+1)=2GM(u)$. This coefficient is unique.
See [Mädler and Winicour on Bondi–Sachs coordinates](https://arxiv.org/abs/1609.01731).

The [field tests](FromAxioms/EvaporationDynamics.lean) use metric and stress
expectations in the actual evolved states. At each cutoff the metric
operators themselves must be symmetric in their spacetime indices.
The curvature is computed by
the Levi-Civita connection. The stress must be conserved and its discrepancy
from the Einstein equation must obey a stated bound in the chosen chart.
The contracted Bianchi identity is a theorem. The semiclassical Einstein
equation for the proposed measurements is an obligation.

For the scalar, retarded and advanced solutions of the metric wave
equation fix the symplectic form. Regulated Weyl operators must obey
translation covariance and approximate the Weyl product and the field
equation on states generated by finite strings of low-energy tests.
The tests include a measurable nonzero commutator, regularity, the one-point
function, and the change of stress under coherent displacements. Spacelike
commutation up to $2\epsilon_k$ follows from causal support and the product
error. See [Hollands and Wald](https://arxiv.org/abs/1401.2026) and
[Fewster and Verch](https://arxiv.org/abs/1504.00586) for the continuum
framework that motivates these tests.

### 3. Derive radiation and mass loss on a controlled interval

[The radiation port](FromAxioms/EvaporationRadiation.lean) is calibrated
on exponential vectors built from compact positive-frequency packets and
every zero-energy sector. Their span must be dense and a core for both
the total and band energy operators. A unit-intensity packet exists in
every allowed angular mode and every nonempty open frequency interval
above zero, including $(0,\delta)$ for every $\delta>0$. No common
infrared threshold is built into the measured space.

For each trial the slow interval must have duration at least a fixed
positive fraction of $G^2 M_{\rm in}^3/\hbar$. Its entire mass range must
remain macroscopic. The exterior is compared to the instantaneous
Schwarzschild metric. The flux is measured three ways.

1. [Band energies](FromAxioms/EvaporationRadiation.lean) are computed from the
   evolved vectors. Their time derivatives, differentiated in the upper
   frequency, recover the occupation density. Increasing bandwidth and
   then angular cutoff must exhaust the total power.
2. A [mode counter](FromAxioms/EvaporationRadiation.lean) acts on $K$.
   Pull its response back with the total Hamiltonian. At each magnetic
   index its squared norm must give the same density as the band reading.
   Before squaring, compare the vector to the two creation terms obtained
   by tracing a regular packet back to an affine cut. The amplitude error
   and a bound on the sum of vector norms must give an integrable error
   envelope after multiplication.
3. The large-radius limit of $4\pi r^2 T_{00}$ must reproduce the derivative
   of total emitted energy. The effective stress includes gravitational
   radiation. At every finite $u\ge0$ the outgoing and Bondi energies
   must sum to $M_{\rm in}$. Together with the microscopic detector
   balance this implies that the residual energy converges to $M(u)$.

The [stationary reference](FromAxioms/EvaporationSpectrum.lean) uses
the scalar, Regge–Wheeler and Zerilli potentials with $x=GM\omega$.
Normalized incoming flux and the two scattering boundary conditions
determine unique transmission and reflection amplitudes whenever solutions
exist. The Wronskian gives $0\le\Gamma_{s\ell}\le1$. For the potentials
see [Boonserm and Visser](https://arxiv.org/abs/0806.2209) and
[the Regge–Wheeler–Zerilli equations](https://arxiv.org/pdf/2112.13069#page=11).

The [incoming vacuum and commutator tests](FromAxioms/EvaporationSpectrum.lean)
give the one-particle Gram matrix. The Klein–Gordon projections, the
[regular packet limit](FromAxioms/HawkingFlux.lean) and the amplitude
comparison imply the following bound with $A$ the common error envelope.

$$
 \left|N_{s\ell}(u,\omega)-
 \frac{\Gamma_{s\ell}(GM(u)\omega)}{\exp(\hbar\omega/T_H)-1}\right|
 \le \epsilon_k A_{s\ell}(GM(u)\omega),\qquad
 T_H=\frac{\hbar}{8\pi GM(u)}.
$$

In particular the thermal factor is absent from the definition of the
measured occupation. **Proving the amplitude comparison for the microscopic
evolution is still required.** The stationary reference has its own
late-packet limit. It never identifies that limit with the endpoint of the
evaporating object. For the physical adiabatic issue see
[Barceló and collaborators](https://arxiv.org/abs/1011.5911).

With finite positive reference power, the dimensionless coefficient is

$$
 \kappa=\sum_{\ell=0}^\infty\frac{2\ell+1}{2\pi}
 \int_0^\infty\frac{x\sum_s\Gamma_{s\ell}(x)}{e^{8\pi x}-1}\,dx .
$$

The [integral estimates](FromAxioms/EvaporationSpectrum.lean) and
[macroscopic laws](FromAxioms/EvaporationCollapse.lean) give $\dot M<0$ and

$$
 \left|\dot M+\frac{\hbar\kappa}{G^2 M^2}\right|
 \le \epsilon_k\frac{\hbar\kappa}{G^2 M^2},\qquad
 |G\dot M|\le 2\kappa\epsilon_k^2.
$$

They also bound the error in the cubic mass law between the two ends of
the interval. If the duration is at least $\eta G^2 M_{\rm in}^3/\hbar$,
`emitted_fraction` gives the quantitative lower bound
$$
 E_{\rm out}(u_2)-E_{\rm out}(u_1)
 \ge (1-\epsilon_k)\kappa\eta M_{\rm in}.
$$
Thus even a very small instantaneous flux must radiate a nonzero fraction
of the mass on the stipulated interval. None of these differential estimates
is used at Planck mass.

### 4. Remove the cutoff and take late time

At a sample $z=(n,t)$ the [readout](FromAxioms/EvaporationOperators.lean)
has components
$B_{zj}\psi=U_{\rm out}(-t)(U_n(t)P_n\psi)_j$.
The free outgoing clock is removed before comparing samples.
The joint isometry implies $\sum_j\|B_{zj}\psi\|^2=\|\psi\|^2$. Tracing
out every label gives the finite-cutoff channel

$$
 \Phi_z(\rho)=\sum_j B_{zj}\rho B_{zj}^\dagger .
$$

A designated subset of labels represents localized objects. Its
probability and the energy of **all** inaccessible labels are independently
calibrated against microscopic measurements. The empty label is included in
the partial trace. A nonempty label may have zero energy.

The canonical prescription takes $n\to\infty$ at each fixed $t\ge0$,
then $t\to\infty$. At both stages [tracking](FromAxioms/EvaporationOrder.lean)
requires Cauchy matrix elements and remnant probabilities, and a test on
finite sets of output modes that prevents loss of probability at infinity.
No postselection or renormalization is allowed. Reversing the order or
using a joint limit requires [agreement with the finite-time continuum
data](FromAxioms/EvaporationVerdict.lean) and convergence of the
total detector energy on the generator domain. In the reversed order,
the energy sums at each fixed cutoff must themselves have late limits.
The [delayed flag example](CheckEvaporationOrder.lean) exhibits opposite
verdicts under the two iterated limits even though both retain probability.

[Density operators](FromAxioms/EvaporationDensity.lean) are positive bounded
operators of trace one. They may have infinite rank. The [channel](FromAxioms/EvaporationChannel.lean)
is a single linear map obtained from weak limits on their domain of
existence. Its [restriction and all finite amplifications](FromAxioms/EvaporationChannel.lean)
preserve trace on the complex span of states and preserve positivity.
For a fixed joint input and reference the convergence of expectations is
uniform over each norm-bounded ball of observables. There is no claim of
uniform convergence over the entire input space. [Reference basis
changes](FromAxioms/EvaporationChannel.lean) commute with the channel.
Passing the probability tests in one complete radiation basis suffices
for every such basis. All admissible choices of evidence yield the same
output for each joint state.

### What a localized remnant reading means

The [apparatus tests](FromAxioms/EvaporationApparatus.lean) constrain
the localized-object detector $L_n$ before the late evolution is tested.
There are two independent requirements.

* For any $\epsilon>0$ choose a finite radius $R$ and one finite
  polynomial $A$ in the specified fields and their adjoints. Its probes
  lie within spatial distance $R$ of the center and within time $R$
  of the reading. Require $\|A_n-L_n\|\le\epsilon$ in operator norm for
  all sufficiently large cutoffs. The same polynomial works for all
  states at that accuracy. $R$ can depend on the accuracy.
* During the distant approach, $\|L_n I_n U_{\rm in}(-s)\psi\|$ must
  tend to zero as the cutoff is removed and then $s\to\infty$.
  [The proof of `quiet_iff`](FromAxioms/EvaporationApparatus.lean)
  allows the actual preparation evolved backwards in this test.

These are assumptions on the model of localization. The second excludes
a detector that is permanently on. Neither condition imposes a positive
lower bound on object energy. For the late observations, `clear_iff`
proves that zero flag probability on a unit trial is equivalent to
finding such an approximant at every tolerance whose late response
norm on the trial is eventually at most that tolerance. The
[public test](CheckEvaporationProblem.lean) uses this version.

### Preventing energy loss at infinity

A rare event can carry finite mean energy. In the checked
[example `Rare.record`](FromAxioms/EvaporationAccounting.lean) one
label occurs with probability $1/(n+1)$ and has energy $n+1$. Its
probability tends to zero and the visible channel is exactly the identity
for every $n$. The mean label energy of a unit input is always one.
Replacing every cost above any fixed $R$ by $R$ gives a reading tending
to zero. This is a test of the limiting argument alone.

[`EnergyTight`](FromAxioms/EvaporationAccounting.lean) tests both the
continuum at each finite time and the cutoff-first late-time limit.
It uses the following observations on the incoming generator domain.

* Cap each inaccessible cost $c_j$ at a fixed $R\ge0$. Require the
  readings $C_R(z,\psi)=\sum_j\min(c_j,R)\|B_{zj}\psi\|^2$ to be Cauchy.
* For the radiation use finite sums $b(\rho)=\sum_i b_i
  \operatorname{Re}\langle x_i|\rho|y_i\rangle$, with $b_i$ real.
  They must be lower bounds on energy, tested on every vector in the
  domain of the outgoing generator. The zero test is allowed.
* For any finite set of inputs and $\epsilon>0$, find **one** $R$ and
  **one** such $b$ giving, eventually for every input on that list,

$$
 E_{\rm hid}(z,\psi)+E_{\rm out}(z,\psi)
 \le C_R(z,\psi)+b\big(\Phi_z(|\psi\rangle\langle\psi|)\big)+\epsilon.
$$

Here the left side is the actual detector sum. Both lower tests are
fixed before varying the sample. Neither can exceed its own share.
On a unit vector in the generator domain a two-term radiation test
[attains the exact energy](#why-recovery-forces-the-bondi-mass-to-vanish).

Lean proves that the uncapped readings converge separately. Their
limits are the suprema of the limiting bounded readings, which exist
as finite real numbers. For radiation this gives the energy of the
output density operator even if that operator is mixed. At every
finite time and at the endpoint the two limits add to the incident
energy. For a trial the inaccessible part equals the Bondi mass at
each finite time. In particular `EnergyTight.bondi` proves the
existence of a late Bondi mass **for either verdict**. The extra tests
make no assumption about its value.

The public targets always require this control for the physical
cutoff-first prescription. A different certified prescription gives the
same state and verdict. To identify its separate unbounded readings
with the two suprema, `Controlled.ledger` requires control on that
prescription as well.

## What decides the answer

Write $F_z(\psi,\chi;x,y)=\langle x|\Phi_z(|\psi\rangle\langle\chi|)|y\rangle$.
The proof of [`EvaporationStatement.positive_tests`](FromAxioms/EvaporationStatement.lean)
reduces the positive side to apparatus calibration, the physical
comparison, energy control, the finite-time tests, Cauchy convergence of $F_z$
and three requirements.

- The probability of a localized remnant vanishes for every unit input.
- Fix **one** nonzero anchor $a$. For every $\psi$, the joint output of
  $\psi\otimes|0\rangle+a\otimes|1\rangle$ must reach the maximal
  unnormalized purity $(\|\psi\|^2+\|a\|^2)^2$. Compute the physical
  limit in finite radiation windows before increasing the windows.
  This also implies retention of the final trace.
- The [generator test](FromAxioms/EvaporationIncoming.lean) requires
  $F_z(\psi,\chi;A_{\rm out}x,y)-F_z(A_{\rm in}\psi,\chi;x,y)\to0$
  on the two generator domains with arbitrary $\chi,y$.

Together these yield one isometry $V:H\to K$ unique up to **one global
phase**. It intertwines the two free flows, including the action of the
unbounded energy operators on their domains. For every finite reference
and every joint density operator,

$$
 (\Phi\otimes{\rm id}_R)(\rho)
   =(V\otimes I_R)\rho(V^\dagger\otimes I_R).
$$

Surjectivity onto all possible outgoing states is not part of this
question. Also, the [hidden state must decouple](FromAxioms/EvaporationDecoupling.lean)
from the input. It need not approach any fixed vector across different
cutoffs.

### A single clock measurement after the purity test

The [time-shift argument](FromAxioms/EvaporationIncoming.lean) gives
a smaller alternative to the generator test. Write $F$ for the limiting
kernel and fix the same nonzero anchor $a$ as in the qubit test. Choose
one radiation vector $x$ with $q=F(a,a;x,x)\ne0$. Use this same detector
for the whole measurement
$$
 c(t)=F(U_{\rm in}(t)a,a;U_{\rm out}(t)x,x).
$$

The incoming comparison implies covariance under shifting both arms.
It cannot detect an overall energy offset. Once the purity test gives
vanishing minors, a minor with pivot $(U_{\rm in}(t)a,U_{\rm out}(t)x)$
gives $c(t+s)q=c(s)c(t)$. The single additional condition $c'(0)=0$
then implies $c'(t)=0$ everywhere and $c(t)=q$. Two further applications
of the minor identity give the full one-sided clock relation.
[`EvaporationQuestion.one_clock`](FromAxioms/EvaporationQuestion.lean) makes this an equivalence
for any nonzero anchor under the shared tests. The derivative is taken **after** both physical
limits. There is no interchange with differentiation.

### One late Bondi mass instead of the clock

There is also a version with **no clock measurement**.
[`EvaporationQuestion.one_mass`](FromAxioms/EvaporationQuestion.lean)
lets us fix one nonzero qubit anchor and one collapse trial, independently
of each other. After the common input, physical and convergence tests,
prove all three of the following.

1. Every unit input has vanishing localized-remnant probability.
2. The anchored reference-qubit test attains maximal purity for every
   second arm.
3. The chosen trial's Bondi mass tends to zero.

These conditions are necessary and sufficient for a positive answer.
The third condition alone gives no information about phase coherence.

Here is why one mass is enough. Purity gives an isometry $V$ at the
level of the limiting kernel. Write $U,W$ for the incoming and outgoing
flows. Covariance gives one scalar $c(t)$ satisfying

$$
 W(t)V\psi=c(t)VU(t)\psi
 \quad\text{for all }\psi,\qquad
 c(t)=\frac{\langle VU(t)a,W(t)y\rangle}{\langle Va,y\rangle}.
$$

Here $a$ can be any unit vector in the incoming generator domain.
Density supplies a $y$ in the outgoing domain with nonzero denominator.
The quotient is differentiable at zero even before we know that $Va$
belongs to the outgoing domain. Differentiating the vector identity puts
$V\psi$ in that domain for every $\psi$ in the incoming domain. By
self-adjointness the shift is real. In frequency units,

$$
 A_{\rm out}V\psi=VA_{\rm in}\psi-\delta V\psi .
$$

[`EvaporationOffset.common_mass`](FromAxioms/EvaporationQuestion.lean)
identifies $\hbar\delta$ with the inaccessible energy of **every**
unit input in the domain. Thus $\delta\ge0$ and every trial has that
same late Bondi mass. One zero value forces $\delta=0$ and hence the
exact time-translation identity on the whole input space.

This also yields a diagnostic of genuine loss of coherence within this
model. If any two trials have different late masses, then for **every**
chosen nonzero anchor some fixed second input has a positive purity
deficit at all sufficiently late samples, uniformly over all finite
observation windows. This follows from
[`EvaporationOffset.mass_difference`](FromAxioms/EvaporationQuestion.lean).
It does not require a prior test for a remnant.

### One detector and only fresh trials

The [interference criterion](FromAxioms/EvaporationInterference.lean)
uses a smaller set of endpoint measurements. Choose **any** fresh
trial $a$ and one basis detector $y=b_j$ with
$p=\operatorname{Re} F(a,a;y,y)>0$. Such a detector exists for each
trial when the final trace is retained. It need not have probability
one. Fix both choices throughout.

After the common physical, energy and probability checks, recovery
is equivalent to three tests.

1. The late Bondi mass of $a$ vanishes.
2. The probability of a localized remnant on $a$ tends to zero.
3. For **each fresh trial** $w$ and **each fixed basis mode** $b_i$,
   the following nonnegative determinant tends to zero.

$$
 d_z(w,i) =
 \operatorname{Re}F_z(w,w;b_i,b_i)\operatorname{Re}F_z(a,a;y,y)
 - |F_z(w,a;b_i,y)|^2 .
$$

These are entries of a two-arm interference measurement. They include
the relative phase information between different trial spaces.
Neither additional time translates nor arbitrary superpositions of
trial vectors are needed as inputs to these three tests. The underlying
Hamiltonian, energy and probability assumptions still apply on their
full stated domains.

The [negative theorem](FromAxioms/EvaporationInterference.lean)
uses the same $a$ and $y$. If recovery fails, either one of the
first two readings stays above a positive threshold, or there are
a **fixed** $w,i$ and $\delta>0$ with $d_z(w,i)\ge\delta$ at all
sufficiently late samples in the cutoff-first sense. The converse
holds too.

There is a version that proves retention of the late trace as part
of the argument. Keep the finite-time tests and Cauchy convergence of
the kernel. For some $j$ with $p>0$, replace the third condition by

$$
 \lim_{s\uparrow\text{all modes}}\lim_{t\to\infty}\lim_{n\to\infty}
 \sum_{i\in s}|F_{(n,t)}(w,a;b_i,b_j)|^2 = p
 \qquad\text{for every fresh } w.
$$

The outer limit is over finite subsets ordered by inclusion.
No condition on the late flag probability of any other input is
needed. With trace retention, the sum rule follows from the individual
determinants by summing the diagonal probabilities of $w$.

#### Why the trial test extends to the whole input

First represent $F(w,a;z,y)$ by $\langle z,A w\rangle$.
Parseval gives $\|A w\|^2=p$ on the tested trials. In particular
$x=Aa/\sqrt p$ is a unit vector. The determinant inequality applied
to $x,y$ gives $F(a,a;x,x)=1$. The
[corresponding column](FromAxioms/EvaporationAnchor.lean)
$F(\psi,a;z,x)=\langle z,V\psi\rangle$ is a contraction with $Va=x$.
At any input $\psi$ where $\|V\psi\|=\|\psi\|$, the entire row factors as

$$
 F(\psi,\chi;r,s)=\langle r,V\psi\rangle\langle V\chi,s\rangle .
$$

The row at $a$ makes $A=\langle x,y\rangle V$, so every tested trial
saturates the contraction. The same norm estimate controls remnant
probabilities by the one for $a$ and a term tending to zero.

It remains to propagate saturation under time translation. The
[derivative argument](FromAxioms/EvaporationFresh.lean) works even for
unbounded generators $A_{\rm in}$ and $A_{\rm out}$. Covariance and
the row at $a$ put $x$ in the outgoing generator domain. Vanishing
Bondi mass and energy control give equality of the two mean energies.
Differentiation then gives $u=A_{\rm out}x=V A_{\rm in}a$.
To use the row at $A_{\rm in}a$ one must still prove that it saturates
the contraction.

Subtract the bounded radiation energy test built from $x,u$ below from
the incident energy on $a+t\psi$. This difference is nonnegative for
all real $t$ and vanishes at zero. Its linear term therefore vanishes.
After cancellation this says

$$
 \operatorname{Re}\langle A_{\rm in}a,\psi\rangle
 =\operatorname{Re}\langle u,V\psi\rangle .
$$

Density extends this identity to $\psi=A_{\rm in}a$ without assuming
that $a$ lies in the domain of $A_{\rm in}^2$. Thus the derivative
vector saturates the contraction. The two row identities now give
the one-sided clock equation by differentiation. The norm-preserving
vectors form the closed subspace $\ker(I-V^\dagger V)$. It contains
all time translates of fresh trials and hence the whole collapse sector.

### Fixed discrepancies

After the same incoming, energy and physical tests, the
[negative test](FromAxioms/EvaporationVerdict.lean) requires tracking
at both stages and a **fixed** discrepancy bounded away from zero on
the physical tail. There must be a nonvanishing remnant probability, a
nonzero two-by-two minor of the radiation kernel, or a failure of the
one-sided clock relation. A detector selected afresh at every cutoff
need not witness any of these.

The [alternative negative test](FromAxioms/EvaporationQuestion.lean)
`EvaporationQuestion.obstruction` requires one persistent signal from a
remnant, a reference-qubit purity deficit or positive late Bondi mass
in the chosen trial. These possibilities can overlap.

If the clock and remnant tests pass, [the purity deficit
theorem](FromAxioms/EvaporationVerdict.lean) gives a stronger diagnostic.
Choose any nonzero anchor. A negative answer is then equivalent to the
existence of one fixed second input and a positive purity gap that holds
at every sufficiently late sample for **all** finite windows at once.
This works because the squared trace minus the purity in a window is a
sum of nonnegative Gram determinants. Enlarging the window can only
increase that difference.

### Why recovery forces the Bondi mass to vanish

[`EvaporationMass.mass_zero`](FromAxioms/EvaporationProblem.lean) does not
assume that the mass has a late limit. Fix a unit trial $\psi$, put
$x=V\psi$ and $u=A_{\rm out}x$. In the quadratic form of
$A_{\rm out}\ge0$, subtract the projection onto $x$ from every outgoing
component. The remaining energy is nonnegative. Hence a lower bound on
the measured radiation energy is the bounded, rank-at-most-two test

$$
 \hbar\left[2\,\mathrm{Re}\langle u|\rho_z|x\rangle
   -\langle x|u\rangle\langle x|\rho_z|x\rangle\right],
 \qquad \rho_z=\Phi_z(|\psi\rangle\langle\psi|).
$$

Under recovery this tends to the **entire** initial energy. The energy
ledger and nonnegative residual costs force both the residual energy and
the transverse energy to tend to zero. At fixed retarded time the residual
energy converges to the independently measured Bondi mass. This proves
$M(u)\to0$ at late time. A single trial violating that limit suffices for
a negative answer once the physical and convergence obligations hold.
The converse fails at the channel level, as the
[zero-cost and soft-record examples](EvaporationEndpoint.md) illustrate.

## Scope and remaining work

The formalization fixes a tensor-factor description at each cutoff, a
visible representation with coherent pulses and zero-energy degeneracies,
a common regular chart and particular low-energy error tests. A proposal
must justify these identifications physically. In gravity the identification
of independent subsystems is itself substantive. See the discussion of
asymptotic observables in [Marolf](https://arxiv.org/abs/0808.2842) and
[Raju](https://arxiv.org/abs/2012.05770).

The chart tests do not classify global spacetime extensions. The scalar
conditions test a particular effective field sector. They do not construct
a renormalized quantum field theory on every background. The assumptions
about the detector cannot establish that an arbitrary real experiment
observes every physically relevant soft or localized degree of freedom.
The code supplies no ultraviolet completion, no proof of existence for
the whole comparison family, and no general verdict for nature.

## Running the checks

From the repository root run

~~~sh
bash lean/check-evaporation.sh
~~~

[The script](check-evaporation.sh) builds the imported modules, compiles
the current `UnsolvedTargets.lean` in a temporary directory and runs the
channel, collapse, order, endpoint, flux, record, erasure and finite packet
checks. Set `LEAN_NUM_THREADS` to use more than one build thread.
On a memory-constrained machine, `bash lean/check-evaporation.sh --batch`
runs the same check declarations in separate Lean sections with shared
imports. The default also verifies each check file's own import list.

The problem audit checks the declarations in every imported evaporation
module, the open targets and their bridges. It rejects logical axioms
beyond `propext`, `Classical.choice` and `Quot.sound`. Passing this audit
certifies the stated reductions and consequences. It leaves the physical
existence and recovery questions open.
