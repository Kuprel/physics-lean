# Can transition probabilities define a spacetime?

**Yes within a specified family.** Three labelled probability histories
pass an explicit consistency test exactly when they come from a unique
smooth plane-wave metric in a fixed chart. The chart fixes the form of
the metric. The test needs no prior values of its wave profile.

**The same experiments cannot identify a general metric.** On a family
of anti-de Sitter spacetimes, even the complete tables of quantum
transitions for transverse motion along light rays leave the curvature
radius undetermined. A single calibrated timelike history resolves this
particular ambiguity.

## What the probabilities mean

A transition probability is the squared absolute inner product of unit
vectors. One tempting approach is to treat the loss of overlap with a
nearby state as a squared spacetime interval. For any unit-state path,

$$
\lim_{h\to0}\frac{1-|\langle\psi(0),\psi(h)\rangle|^2}{h^2}\ \geq\ 0
$$

whenever the limit exists. [Cauchy–Schwarz proves this in Lean](../lean/math/OverlapSignature.lean#L30)
even if each direction uses its own path. A Lorentzian interval takes
both signs. This excludes the direct distance construction. More
structured experiments can carry information about dynamics.

In the [Gaussian experiment](PacketGeometry.md), specify a real parameter
$u$, a launch value $s$, unit momentum scale, the same normalized initial
Gaussian and three labelled momentum shifts $v=(1,0),(0,1),(1,1)$.
Compare the evolved state with its shifted copy. These are
[ordinary quantum transitions](../lean/math/ProbabilityWidths.lean) in
$L^2(\mathbb R^2)$,

$$
p_v(u)=|\langle\psi_u,W(0,v)\psi_u\rangle|^2.
$$

Each equals the corresponding Fourier power of the position density.
The input consists of three exact functions, with no amplitudes or
phases. The model uses the unitary implementation of the transverse
Jacobi equation. The labels, shifts and evolution law are part of
the experiment. The numbers alone do not specify those choices.

## A test that starts with the data

For three proposed functions $p_1,p_2,p_3$ on $\mathbb R$, check positivity
before taking logarithms. Put $d_i=-\log(p_i)/\pi$ and form

$$
Q=\begin{pmatrix}
d_1 & (d_3-d_1-d_2)/2\\
(d_3-d_1-d_2)/2 & d_2
\end{pmatrix}.
$$

The remaining conditions are that $Q$ is smooth and positive definite
everywhere, $Q(s)=I$ and $Q'(s)=0$. Positive definiteness already forces
all three probabilities below one.

The [realization theorem](../lean/math/ProbabilityWidths.lean#L114) proves these
conditions necessary and sufficient for a unique smooth symmetric tidal history.
The [geometric theorem](../lean/math/ProbabilityPlane.lean#L125) gives existence
and uniqueness of the resulting metric in the family

$$
g=2\,du\,dv+dx^2+dy^2-\bigl(X^T K(u)X\bigr)\,du^2,
\qquad X=(x,y)^T .
$$

Here $v$ in the line element is the second null coordinate.
The coordinate form, dimension and Euclidean transverse plane are
specified in advance. Every entry of the unknown symmetric matrix
$K(u)$ comes from the probabilities.

### Construction and verification

Solve the linear equation $QS+SQ=Q'$ at each parameter value. Then set

$$
K=Q^{-2}-S'-S^2 .
$$

Positivity of $Q$ makes the linear operator invertible on all matrices.
Its inverse varies smoothly and the solution $S$ is symmetric.
To see why this formula actually reproduces the input, define the other
covariance blocks $R=SQ$ and $P=Q^{-1}+SQS$. Direct differentiation gives

$$
\begin{aligned}
Q' &= R+R^T,\\
R' &= P-KQ,\\
P' &= -KR^T-RK .
\end{aligned}
$$

The launch conditions give $(Q,R,P)=(I,0,I)$. Uniqueness of this linear
system forces the quantum packet to have exactly the prescribed width
and hence all three input probabilities. [This step](../lean/math/WidthSynthesis.lean#L146)
works in every positive finite transverse dimension, even if the
principal axes rotate. The earlier [inverse calculation](../lean/math/JacobiCovariance.lean)
guarantees uniqueness.

Lean also checks [the curvature on the central axis](../lean/math/ProbabilityPlane.lean#L60),
[the null geodesic and its parallel frame](../lean/math/ProbabilityPlane.lean#L95)
and Lorentz signature throughout the chart. This completes the round trip
from numerical histories to a metric and back to the same histories.

### Two examples with the same launch

Set $s=0$ and take $p_1=p_2=e^{-\pi f(u)}$ and $p_3=e^{-2\pi f(u)}$.
Then $Q=fI$. Both examples start with the same probabilities and
vanishing first derivatives.

| Width factor $f(u)$ | Solution $S$ | Recovered $K$ | Geometry in this chart |
|---|---|---|---|
| $1$ | $0$ | $I$ | Curved wave |
| $1+u^2$ | $\frac{u}{1+u^2} I$ | $0$ | Flat spacetime |

The constant signal is the surprising case. Free quantum spreading
would increase the width. Focusing by the curved wave exactly compensates
for that spreading. The [constant-signal theorem](../lean/math/PacketFocus.lean)
also verifies the converse for the normalized oscillator.

### Which histories have an Einstein–Maxwell source?

For the [exact waves in the library](../lean/math/EinsteinMaxwell.lean), there
is one more [necessary and sufficient condition](../lean/math/ProbabilitySource.lean#L77).
At the prescribed coupling $\kappa$ there must be smooth real functions
$a,b$ with

$$
\operatorname{tr} K(u)=\kappa\bigl(a(u)^2+b(u)^2\bigr).
$$

At positive coupling a strictly positive trace suffices. Identically
zero trace gives a vacuum realization. The sum-of-squares condition also
covers profiles with zeros, without assuming that taking a pointwise
square root preserves smoothness. The metric is unique in the chart.
The electromagnetic polarization can remain [ambiguous](../lean/math/WaveTomography.lean#L154).

## What every light-ray experiment in this model misses

Take the four-dimensional [anti-de Sitter chart](../lean/math/AntiDeSitter.lean)
with positive radius $L$. Its scalar curvature is $-12/L^2$.
For any vector $k$ and transverse unit vector $e$ orthogonal to it,
constant curvature gives

$$
R(e,k,e,k)=-\frac{1}{L^2}g(k,k).
$$

For a light ray $g(k,k)=0$. The entire transverse matrix vanishes,
including cross terms. In fact two radii admit the
[same local launches](../lean/math/NullPacketScale.lean) at the **same chart
point and tangent**. Rescaling the auxiliary frame preserves the initial
tangent. The parallel-transport equations preserve the required inner
products. There is a common nonzero launch at every event.

Consequently the [sets of transition tables agree](../lean/math/NullPacketScale.lean#L191)
for **all** normalized input and output states of the transverse Jacobi
probe. Local geometry supplies the tidal history near launch. The proof
allows every continuous extension beyond that neighborhood on both sides,
so no choice of extension carries the radius into the comparison.
[No decoder](../lean/math/NullPacketScale.lean#L202) of these data can recover
scalar curvature throughout this family.

### One clock resolves this ambiguity

For a unit timelike trajectory $g(k,k)=-1$ and the same contraction is
$1/L^2$. Lean constructs a [local proper-time geodesic with a parallel
unit normal](../lean/math/TimelikePacketScale.lean#L37). Use a one-dimensional
Gaussian probe of that normal motion at one fixed shift. From its
transition probability $p(\tau)$ set $w=-\log(p)/\pi$. In the chosen
normalization

$$
w''(0)=2-2/L^2,\qquad
\mathrm{Scal}=12\left(\frac{w''(0)}2-1\right).
$$

| Radius | Null tidal matrix | Timelike $w''(0)$ | Scalar curvature |
|---|---|---|---|
| $1$ | $0$ | $0$ | $-12$ |
| $2$ | $0$ | $3/2$ | $-3$ |

Two histories agreeing on any launch neighborhood have
[the same positive radius](../lean/math/TimelikePacketScale.lean#L92). The extra
input is a calibrated proper-time parameter and a unit normal.
The [relational reconstruction](RelationalTime.md) removes the time labels
by adding two displaced input settings at each event. One nondegenerate
triple then fixes the positive radius. Two scalar records per event also
recover the common affine parameter and the observed metric in plane
waves with fixed, unmixed transverse axes.
The [coupled model](CoupledGeometry.md) handles mixing without
timestamps, using ten comparisons per event.

## Scope and precedents

The results concern continuous ideal data and a chosen probe law.
They leave open the emergence of the event set, the choice of probe
and physical units, local stability under noise, backreaction, and a quantum
state of the metric itself. The negative result is specific to the
null Jacobi experiments. It leaves other quantum experiments open.

The relation between a plane-wave profile and null deviation is developed by
[Blau et al.](https://arxiv.org/abs/hep-th/0312029), and the flat Penrose
limit of anti-de Sitter space appears in [Blau, Figueroa-O’Farrill and
Papadopoulos](https://arxiv.org/abs/hep-th/0202111).
[Simsek and Mintert](https://arxiv.org/abs/2010.15068) study inverse
design of multidimensional Gaussian motion. [Perche and
Martín-Martínez](https://arxiv.org/abs/2111.12724) recover metric information
through detector measurements of field correlations. The results here
formalize a different, specified probability experiment. Publication
priority for the exact consistency and identifiability statements has
not been established.

## Verification

Run from the Lean project directory.

```sh
lake build math.EinsteinPacketTest math.WaveSampling math.ProbabilitySource \
  math.TimelikePacketScale math.OverlapSignature
lake env lean checks/CheckTidalProbes.lean
```
