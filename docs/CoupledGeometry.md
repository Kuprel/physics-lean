# Coupled motion from untimed quantum comparisons

[Research roadmap](RelationalRoadmap.md) · [Scalar case](RelationalTime.md) · [Lean audit](../lean/checks/CheckRelationalTime.lean)

A single family of ideal quantum experiments on a four-dimensional plane
wave determines three things together. They are the affine parameter on
its central null geodesic, the metric throughout the observed slices and
the transition probabilities of other states between observed events.
The transverse forces may mix the axes as they evolve.

The [joint theorem](../lean/math/CoupledPlane.lean#L81) is conditional on the
plane-wave chart, the probe model and sufficient coverage. It gives a
consistency test for a proposed collection of measurements. It does not
derive the dimension, the Lorentzian signature or the choice of quantum
dynamics from unstructured numbers.

## The ten comparisons

At each event use the same normalized Gaussian, with a fixed unit of
position and momentum. Pick one of the two basis vectors $e_i$ and apply
a momentum displacement to the evolved reference. Compare it with each
of five evolved inputs, consisting of the unshifted Gaussian, two unit
position shifts and two unit momentum shifts. Repeat with the other
output axis. Each entry is a squared overlap between unit states.

Write $c=-\log(p)/\pi$ for the cost of a positive probability. Each output
axis supplies a baseline $c_i$ and two pairs of input costs. Compute

$$
A_{ij}=\frac{1+c_i-c^p_{ij}}{2},
\qquad B_{ij}=\frac{c^q_{ij}-c_i-1}{2}.
$$

The [readout proof](../lean/math/CoupledReadout.lean#L116) works in any positive
transverse dimension $m$, with $m(2m+1)$ entries. It identifies $A$ and
$B$ as the responses to initial position and velocity. A check on the
absolute probabilities remains. Each baseline must equal the sum of
the squares of its rows of $A$ and $B$ in cost units. Re-encoding all
entries also checks positivity and duplicate event consistency.

## Time and force without a matrix inverse

Use a measured diagonal entry $x=B_{rr}$ as a coordinate on a regular
branch around preparation. This branch requires a positive derivative
of that entry with respect to any candidate parameter. Each continuous
symmetric force [has such a branch](../lean/math/CoupledClock.lean#L222).
An event carries no timestamp or prior ordering. For consistent reports
$A$ and $B$ are single-valued functions of $x$.

Form the matrix

$$
W(x)=A(x)\frac{dB^T}{dx}-B(x)\frac{dA^T}{dx}.
$$

The canonical [Wronskian identity](../lean/math/CoupledClock.lean#L21) gives
$A\dot B^T-B\dot A^T=I$. Consequently the measured
[sweep matrix](../lean/math/CoupledClock.lean#L171) must be a positive scalar
multiple of the identity. All diagonal entries agree. One gives

$$
u(e)=\int_0^{x(e)}W_{rr}(s)\,ds.
$$

Dots now denote derivatives in this inferred parameter. Compute

$$
K=\ddot B\dot A^T-\ddot A\dot B^T.
$$

To see the [force identity](../lean/math/CoupledDynamics.lean#L71), insert
$\ddot A=-KA$ and $\ddot B=-KB$ into the right side. It reduces to
$K(A\dot B^T-B\dot A^T)=K$. No inverse of $A$ or $B$ occurs, so a
singularity in either block by itself does not break the construction.
A zero of the chosen coordinate speed can still end the branch.

### How a proposed dataset can fail

The [full test](../lean/math/CoupledDynamics.lean#L175) checks the following
conditions using the reconstructed quantities.

1. The derived times fill an open interval containing zero. The
   selected coordinate has positive speed. The reports at each time
   agree and re-encode exactly.
2. At zero, $(A,B,\dot A,\dot B)=(I,0,0,I)$.
3. The derivatives exist and both blocks solve the same Jacobi equation
   with the computed $K$ throughout the interval.
4. The computed $K$ has a continuous symmetric extension to the real
   line. The metric theorem requires a smooth extension.

These conditions are necessary and sufficient. In particular, the
[local uniqueness proof](../lean/math/CoupledDynamics.lean#L140) prevents a
choice of continuation outside the interval from changing the measured
solutions. A finite set of isolated observations of an unknown varying
force generally does not supply the derivatives or integrals in this test.

## What becomes predictable

For $X=(X_1,X_2)^T$ the observed metric is

$$
g=2\,du\,dv+dX_1^2+dX_2^2-X^T K(u)X\,du^2 .
$$

The [axis theorem](../lean/math/CoupledPlane.lean#L51) recovers the same matrix
from the actual curvature of the constructed metric. The coordinate
$u$ is affine, with origin and unit fixed by preparation and the
canonical normalization. It is not an observer's proper time.

The four measured blocks give the entire linear transport from launch,

$$
M(u)=\begin{pmatrix} A&B\\ \dot A&\dot B\end{pmatrix}.
$$

Transport from event $a$ to event $b$ is $M(u_b)M(u_a)^{-1}$. The full
matrix is invertible even when a position block is singular. In the
specified irreducible Weyl representation, implementations differ by a
phase. The [prediction theorem](../lean/math/CoupledPredictions.lean#L53) therefore
fixes every $|\langle v,U_{a,b}w\rangle|^2$ for arbitrary normalized
probe states $v,w$. These probabilities need not have appeared in the
input comparisons. This is a mathematical prediction for the observed
interval. No experimental validation or extrapolation is implied.

## Source information and a sharp limit

For a specified coupling $\kappa$, an [Einstein–Maxwell realization](../lean/math/CoupledPlane.lean#L106)
exists exactly when the dynamical test passes with a smooth symmetric
extension satisfying

$$
\operatorname{tr}K=\kappa(a^2+b^2)
$$

for smooth real profiles $a,b$. This tests a classical source in the
fixed wave family. For positive coupling a negative measured trace
rules the model out. The result does not equate the probe's quantum
stress tensor to the gravitational source.

The transformation
$(\kappa,a,b)\mapsto(\lambda,\sqrt{\kappa/\lambda}\,a,\sqrt{\kappa/\lambda}\,b)$
for $\lambda>0$ preserves the same metric and the full probability
predictions when $\kappa>0$. Thus these experiments alone cannot infer
the coupling. An independent positive intensity $w=a^2+b^2$ at one event
[gives $\kappa=\operatorname{tr}K/w$](../lean/math/CoupledSource.lean#L53).
The [vacuum example](../lean/math/CoupledSource.lean#L67) uses a changing
polarization for which no constant rotation removes the mixed term.

## From one branch to many

Each local experiment can restart the preparation. Use a common frame,
units and orientation, and supply the identities of events shared by
different experiments. Along a route through overlapping experiments
add within-experiment time differences. On a connected cover the
[loop test](../lean/math/ClockAtlas.lean#L87) is exact. A common clock exists
if and only if every closed route has zero sum. Fixing one event as
zero makes it unique.

For instance, local differences $2$ from $a$ to $b$ and $3$ from $b$
to $c$ require a difference of $5$ from $a$ to $c$. A report of $4$
would give a nonzero sum around the triangle. No change of origins
could repair it. The [force test](../lean/math/ClockAtlas.lean#L159) additionally
requires that all inferred forces at the integrated times admit one
common continuous symmetric extension.

[Complete covers exist](../lean/math/GlobalClock.lean#L76) for every continuous
symmetric law. The existence construction uses a separate local launch
at every real parameter value. If the integrated times cover the entire
line, a [global uniqueness theorem](../lean/math/GlobalClock.lean#L123) fixes
the full smooth plane-wave metric and transition probabilities even
between events in different experiments. This uses additional information
from the overlaps. It does not remove the ambiguity of one isolated
periodic reading or supply a finite-precision clock of unlimited range.
