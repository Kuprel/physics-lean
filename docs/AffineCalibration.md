# Removing translation after quantization

At half charge the [moving-hole model](HoleMotion.md) misses the
order-two far-field power by $1/(8N^2)+o(N^{-2})$. This calculation
recovers that coefficient under a further physical assumption. It
also shows why an all-orders comparison is insufficient for U23.

## What is assumed

Use the same binary two-circle family, position disk, holomorphic
polarization and state normalization as before. Change how the
**vacuum scale of the quadratic observable** is obtained. Keep the
dipole degree of freedom until after quantization.

In the phase-plane description, use the Poisson bracket of the
linear and quadratic generators. The calibration of the dipole is
fixed by the [reduced boundary form](DropletEdge.md). The
phase-space approach is motivated by
[Mandal, sections 4–5](https://arxiv.org/pdf/hep-th/0502104#page=16)
and [Maoz and Rychkov, section 3](https://arxiv.org/pdf/hep-th/0508059#page=18).
The following exact quantization conditions are model inputs.

* Represent the three indicated brackets exactly on an invariant
  domain, with the raising and lowering operators adjoint there.
* Use a normalized vacuum killed by both lowering operators. Assign
  to the **unsubtracted** rotation generator the energy of the
  filled disk on that vacuum, retaining the zero-point term.
* Use this vacuum to calibrate the centered quadratic observable
  on the moving hole. The vacuum calculation and the position disk
  are separate reduced systems.

Lean does not derive these choices from ten-dimensional dynamics.
In particular the proof gives no quantization rule for higher moments.

## How the coefficient is fixed

Write $D=Nz$, $B=D^2$, $H=D\bar D$. The bracket in commutator
units is $i/(2N^2)$ times the plane Jacobian. The
[derivative calculation](../lean/math/DropletAffinePlane.lean) gives

$$
[D,\bar D]=1,\quad [D,\bar B]=2\bar D,\quad [B,\bar B]=4H.
$$

Here the right sides denote the functions to be quantized. The
normalized disk integral of $H$ is $N^2/2$. In the operator model
write $A,C$ for the dipole lowering and raising pair, $L,R$ for
the quadrupole pair and $E$ for rotation. On the vacuum $\Omega$,
the [bracket argument](../lean/math/DropletAffineMoments.lean) gives

$$
\lVert R\Omega\rVert^2=2N^2,\qquad
A R\Omega=2 C\Omega=A C^2\Omega,\qquad
\lVert C^2\Omega\rVert^2=2.
$$

Therefore $(R-C^2)\Omega$ lies in the kernel of $A$ and the removed
part $C^2\Omega$ is orthogonal to that entire kernel. This makes the
subtraction an orthogonal projection. Every realization gives the
same squared norm $2(N^2-1)$ for the centered excitation.

There is a [polynomial realization](../lean/math/DropletAffineFock.lean).
Take one dipole oscillator and the sum of the quadratic raising
operators over all oscillators. The symmetrically ordered rotation
has vacuum energy half the dimension. The
[existence and uniqueness of the scale](../lean/math/DropletAffineModel.lean)
use the fact that the disk energy condition holds in this family
exactly at dimension $N^2$. This is an existence example for the
algebra. It makes no claim to count the independent fields of gravity.

## Test against the matrix

The [quadratic observable](../lean/math/DropletAffineSignal.lean) is the
second moment divided by area, less the square of the mean position.
The classical dipole vanishes at every displacement. Only the
vacuum scale changes. With $Q_N$ the previous power, the new power is

$$
A_N=\frac{N^2}{N^2-1}Q_N,\qquad N\ge2.
$$

The [comparison](../lean/math/DropletAffineComparison.lean) introduces the
matrix power $M_N$ only after fixing this rule. For $k/N\to a$ with
$0<a\le1$, $k\le N$ and harmonic two,

$$
N^2(A_N-Q_N)\longrightarrow (1-a)^2/2,\qquad
N^r(M_N-A_N)\longrightarrow 0\quad\text{for every fixed integer }r\ge0.
$$

At half charge the recovered coefficient is $1/8$. The two residual
effects are the excluded tail outside the position disk and the last
terms in the centered matrix projection. For every even $k$ with
$2\le k\le N$, the [tail signs](../lean/math/DropletAffineStrict.lean)
force $A_N<M_N$. The two facts hold on the **same sequence**
$N=4j$, $k=2j$ for every positive integer $j$.
At $N=k=4$ the [explicit bound](../lean/checks/CheckDropletAffine.lean)
is $A_4\le1/15<10/123=M_4$.

The [occupied-orbital model](CellCalibration.md) supplies a further
prescription for higher moments and passes the orders 4–6 test.
It reproduces this quadratic reading exactly. The
[finite-rank error](CellBoundary.md) persists at each fixed order.
