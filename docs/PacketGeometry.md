# What a Gaussian packet reveals about spacetime

**Three spatial frequencies suffice to reconstruct the entire metric of the
[exact Einstein–Maxwell plane waves](../lean/math/EinsteinMaxwell.lean) in this library.**
The input is the time history of three real numbers extracted from the position
density of the same initial Gaussian. Any two fixed frequencies can miss a
change in the metric forever. Even all frequencies can miss a change during
an open gap in time.

There is also a local result for general smooth four-dimensional metrics.
The initial acceleration of a packet's width measures null Ricci curvature.
Applied to nine light directions at each event, this gives an equivalent
form of Einstein's equation with a conserved symmetric source.

The [converse construction and its limits](ProbabilityGeometry.md)
start with three proposed transition probabilities and test whether a
metric exists. They also show what a calibrated clock can recover when
all the null probes agree.

## The mathematical experiment

Fix an affine parameter, a parallel transverse frame and a launch parameter
$s$. In the wave family these are the [central light ray and its two
axes](../lean/math/WaveAxis.lean). The classical transverse equation is
$x''=-K(t)x$, with $K$ the projected curvature. Use unit momentum scale.
The [Jacobi flow](../lean/math/JacobiBlocks.lean) has blocks

$$
M(t,s)=\begin{pmatrix} A&B\\ C&D\end{pmatrix},
\qquad C=A',\quad D=B',\quad M(s,s)=I.
$$

The [unitary implementation](../lean/math/WeylPropagator.lean) acts on
$L^2(\mathbb R^m)$. Prepare the normalized Gaussian whose Weyl characteristic
function is $\exp(-\pi\|z\|^2/2)$. At a frequency $v$, use the squared
modulus of the Fourier transform of the position density, with the
$2\pi$ Fourier convention. [`Tidal.power_formula`](../lean/math/GaussianTides.lean#L95)
proves for every implementing propagator that

$$
r_v(t)=\left|\widehat{|\psi_t|^2}(v)\right|^2
      =\exp(-\pi v^T Q(t)v),\qquad Q=AA^T+BB^T.
$$

Here $Q$ is a normalized width matrix, with $Q(s)=I$. The data are exact
functionals of a probability distribution. An individual particle detection
does not supply a probability distribution. The same initial preparation
can be used in separate runs. No phase of $\psi_t$ is required.

## Why three, and when three work

Write $d_v=-\log(r_v)/\pi$. On a two-dimensional screen,

$$
Q_{11}=d_{(1,0)},\qquad Q_{22}=d_{(0,1)},\qquad
Q_{12}=\tfrac12(d_{(1,1)}-d_{(1,0)}-d_{(0,1)}).
$$

The two axial readings give the sizes in each direction. The diagonal
reading reveals the cross term, including its sign.

The [exact sampling theorem](../lean/math/WaveSampling.lean#L39) fixes a positive
coupling and uses the same frequency set $D$ at every time in $T$.
The readings on $T\times D$ identify every metric in this wave family in
the stated coordinates **if and only if** both conditions hold.

1. $T$ is dense in the parameter domain $\mathbb R$. The global theorem
   uses the reversible evolution on both sides of $s$.
2. The only symmetric matrix $H$ with $v^THv=0$ for all $v\in D$ is zero.

For a local reconstruction, equality of the readings in a neighborhood
of an instant already forces equality of $K$ [at that instant](../lean/math/GaussianTides.lean#L130).
The [optimal count](../lean/math/TidalProbeCount.lean#L61) for arbitrary continuous
symmetric tidal histories on an $m$-dimensional screen is $m(m+1)/2$.
This counts fixed spatial frequencies for this particular experiment.

### The inverse calculation

Set $R=CA^T+DB^T$ and $P=CC^T+DD^T$. The Wronskian identities make
$MM^T$ positive definite and symplectic. In particular $Q>0$, even if
$\det A=0$. The [reconstruction proof](../lean/math/JacobiCovariance.lean#L168)
recovers $R$, then $P$, then $K$ by solving

$$
QR+RQ=Q'Q,\qquad QP=I+(R^T)^2,\qquad QK+KQ=2P-Q''.
$$

The two Sylvester equations have unique solutions because the coefficients
in an eigenbasis of $Q$ are sums of positive eigenvalues.
The [Lean proof](../lean/math/JacobiCovariance.lean#L139) uses positivity of a trace
instead of choosing an eigenbasis. Inverting the possibly singular $A$
is unnecessary.

For the [exact metric](../lean/math/WaveTomography.lean#L98), the gravitational
profiles are $(K_{22}-K_{11})/4$ and $-K_{12}/2$. The trace gives
$\kappa(a^2+b^2)$ for the electric profiles $a,b$. These three functions
fix the metric everywhere because its transverse dependence is quadratic.
[Different field strengths](../lean/math/WaveTomography.lean#L154) can give the
same metric and the same data. The electromagnetic polarization remains
undetermined.

### Why the lower bounds are genuine

* **Missing frequency information.** For $0<L<I$ let
  $Q=I+(t-s)^2L$ and $K=Q^{-1}(I-L)Q^{-1}$. The [moment
  equations](../lean/math/QuadraticWidths.lean) give exactly this $Q$.
  If $H$ is invisible, take $L=I/2$ and $L=I/2+\epsilon H$ with a small
  nonzero $\epsilon$. Both forces are smooth and positive definite.
  They already differ at launch while every sampled frequency agrees at
  all times. [Both arise from exact waves](../lean/math/WaveTomography.lean#L142)
  with the same prescribed positive coupling.
* **Missing times.** In a gap, away from $s$, change a scalar radius $b$
  from 1 by a small smooth bump. The [force](../lean/math/PacketPulse.lean)
  $K=(b^{-4}-b''/b)I$ stays positive and gives $Q=b^2I$. Outside the
  bump the force and width agree with the original ones. Hence
  [every frequency can agree](../lean/math/WaveSampling.lean#L26) at every
  observed time even for different metrics.
* **A classical focus.** For $K=I$ and $s=0$, the parallel separation
  matrix is $A=\cos(t)I$. At $t=\pi/2$ it vanishes, yet $Q=I$ throughout.
  In fact, [constant histories at the three frequencies](../lean/math/PacketFocus.lean)
  characterize this unit oscillator. They do not imply flat space.

## A local form of Einstein's equation

In a smooth four-dimensional chart choose a Lorentz frame at each event.
[`launch`](../lean/math/NullPacketGeometry.lean#L65) constructs the local ray,
parallel frame and a continuous extension of the projected tidal matrix.
The extension only supplies the domain required by the unitary propagator.
Every valid choice gives the same response at launch.

For a null tangent $k$ set $s=0$ and
$W(t)=d_{(1,0)}(t)+d_{(0,1)}(t)$. Since $Q''(0)=2I-2K(0)$,

$$
\boxed{\quad 2-\tfrac12 W''(0)=\operatorname{tr}K(0)=\operatorname{Ric}(k,k).\quad}
$$

The 2 removes free transverse spreading. This test needs only the trace,
so the diagonal frequency is unnecessary. Let $\mathcal P$ mean that
$2-\tfrac12 W_k''(0)=\kappa T(k,k)$ for each of the
[nine null directions](../lean/math/EinsteinNull.lean) at every event, using a
fresh launch for each test. For nonzero $\kappa$ and symmetric source $T$,
the [packet test theorem](../lean/math/EinsteinPacketTest.lean#L79) proves

$$
\bigl[\mathcal P \;\land\; \nabla\!\cdot T=0\bigr]
\iff \exists!\,\Lambda\in\mathbb R,\quad G+\Lambda g=\kappa T.
$$

The null comparisons fix the trace-free relation. Conservation and the
[contracted Bianchi identity](../lean/math/EinsteinTraceFree.lean) leave one
constant for the whole chart. Its numerical value is not predicted by
these tests.

## Scope and prior work

The candidate contribution is the sharp joint sampling criterion with
counterexamples realized by exact metrics, together with the formal
connection to the local field equation. Gaussian propagation through
caustics is developed by [Uzun](https://arxiv.org/abs/2409.04659).
Related methods for designing oscillator potentials appear in
[Chen et al.](https://arxiv.org/abs/0910.0709) and
[Simsek and Mintert](https://arxiv.org/abs/2010.15068). Priority for
the precise results here remains unverified.

The metric is classical and sets the probe dynamics. The local equivalence
requires an independently supplied source, the specified transport law
and exact distribution data. No quantum state of the metric, backreaction
of the probe, or noise stability theorem is derived. In particular, the
second derivative in the reconstruction makes noise sensitivity a separate
question. The physical identification of such a probe would require
additional evidence.

## Verification

Run from `lean/`.

```sh
lake build math.EinsteinPacketTest math.WaveSampling math.ProbabilitySource \
  math.TimelikePacketScale math.OverlapSignature
lake env lean checks/CheckTidalProbes.lean
```

The [focused audit](../lean/checks/CheckTidalProbes.lean) checks every imported
project declaration for unexpected axioms and rejects imports from the
physical foundation.
