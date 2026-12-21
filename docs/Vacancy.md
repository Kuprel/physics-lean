# When a missing orbital replaces a circular hole

A droplet is the region occupied by particles on a plane of position
and momentum. In the semiclassical description of a particular
supersymmetric sector, the ground state fills a disk. For the
classical solutions of [Lin, Lunin and Maldacena, figure 1](https://arxiv.org/pdf/hep-th/0409174#page=2),
that black-and-white pattern specifies a spacetime. A hole changes
the geometry. The [free fermion description](https://arxiv.org/abs/hep-th/0403110)
suggests another way to represent it at finite rank.

Think of the particle states as numbered levels. The ground state
fills levels $0,\ldots,N-1$. For charge $k>0$ move the particle in
level $N-k$ up to level $N$. There are still $N$ particles. One level
is empty among $0,\ldots,N$. A state with a definite occupied level
has a radial probability profile. For a positive level it is spread
around a ring. A hole of definite charge need not have a sharply
defined position on the disk.

**The test.** Start at charge $k$ and emit a harmonic of order $q$.
How large is the signal in the far field, including its sign?
The [sharp circular hole](CellBoundary.md) misses at finite rank.
The projected orbital vacancy [agrees exactly](../lean/math/DropletVacancyComparison.lean)
with the traceless matrix oscillator for every $2\le q\le k\le N$.
The convention for the phase matters. Residual charge one has
no state and the reading is defined as zero there. Charge zero
is the vacuum and does give a transition.

## Predictions and controls

| Rank $N$ | Charge $k$ | Order $q$ | Squared amplitude |
|---|---|---|---|
| 4 | 4 | 2 | $10/123$ |
| 8 | 4 | 2 | $270/889$ |
| 8 | 6 | 2 | $10287/107401$ |
| 6 | 6 | 3 | $448/28565$ |

The [prediction file](../lean/checks/CheckVacancyPrediction.lean) computes
these values without the matrix transition. The
[comparison file](../lean/checks/CheckVacancyComparison.lean) imports both
calculations. At rank four the sharp hole gave
[at most $1/15$](../lean/checks/CheckDropletAffine.lean) even after calibration.
Changing its vacuum scale cannot fit [two different charge fractions](../lean/math/DropletCellGain.lean)
at large ranks. Allowing an arbitrary common positive position
measure also fails a [separate two-charge test](VacancyOrder.md).

## How the vacancy calculation works

1. **Occupy the other levels.** Write $m=N-k$. If $x_j$ are the
   coefficients of a one-particle polynomial, represent the
   [empty level](../lean/math/DropletVacancyAction.lean) by the functional
   $\phi_m(x)=(-1)^m m!x_m$. Evaluating on $x_j=(-z)^j/j!$ gives
   the wave $z^m$. The [determinant identity](../lean/math/DropletVacancy.lean)
   for a one-particle operator $A$ gives the occupied action
   $\phi\mapsto\operatorname{tr}(A)\phi-\phi\circ A$.
   Taking $A=\partial^j$ gives $-(-1)^j\phi_{m+j}$ for $j>0$.
   A level above $N$ gives zero. The order-zero action counts $N$
   particles.
2. **Measure the same harmonic.** Subtract the mean displacement
   from every occupied coordinate in the order-$q$ moment. The
   [binomial calculation](../lean/math/DropletVacancyMoment.lean) sends
   $\phi_m$ to $h_q\phi_{m+q}$, where
   $h_q=(N+1)(-1/N)^q-(-1-1/N)^q$. After dividing by the
   [vacuum unit](CellCalibration.md) $\sqrt{C_q}$, this is
   [multiplication by the previous geometric moment](../lean/math/DropletVacancyGeometry.lean)
   on the allowed waves in the chart $\sqrt{1+1/N}\,z$.
   The polynomial extends to the whole plane. Only nested circles
   describe a binary droplet.
3. **Remove the common motion.** Use normalized Gaussian area
   $e^{-|z|^2}d^2z/\pi$ on the plane. Its squared norm for $z^m$
   is $m!$. For a linear projection $P$ to the internal states,
   restore the common translation with a second Gaussian variable
   $w$ and the [finite exponential](../lean/math/DropletVacancyTranslation.lean)
   $$\sum_{r=0}^k\frac{(w/\sqrt N)^r}{r!}\,P\phi_{m+r}.$$
   Require the restored norm to equal the raw norm for every
   superposition. This assumption and the occupied-orbital
   vacuum rule are physical inputs to the model.

Write $H_k=\lVert P\phi_{N-k}\rVert^2$. Orthogonality of the powers
of $w$ gives a triangular system. Its [inverse](../lean/math/DropletVacancySeries.lean)
is finite.

$$
(N-k)!=\sum_{r=0}^k \frac{H_{k-r}}{N^r r!},
\qquad
H_k=\sum_{r=0}^k\frac{(-1/N)^r}{r!}(N-k+r)! .
$$

The [sign proof](../lean/math/DropletVacancyPositive.lean) gives $H_1=0$
and strict positivity at every other allowed charge. The vectors
$\sqrt{H_k}\,e_k$ on an orthonormal basis
[realize the rule for every superposition](../lean/math/DropletVacancyIsometry.lean).
The [field is well defined](../lean/math/DropletVacancyField.lean) after
the missing charge-one state is removed. Each admissible $P$ gives
the [same normalized transition](../lean/math/DropletVacancySignal.lean)

$$
A_{N,k,q}=\frac{h_q\sqrt{H_{k-q}}}{\sqrt{C_q}\sqrt{H_k}} .
$$

## What this tests

The observable is fixed once per harmonic. The states and their
normalization are fixed for every charge. The [comparison](../lean/math/DropletVacancyComparison.lean)
identifies $H_k/(N-k)!$ with the fraction of the matrix minor's
norm squared left by trace subtraction. The sign and the trace
normalization also agree. This explains the match for all allowed
charges and orders in this family.

The earlier matrix proof [uses an alternating-particle representation](../lean/math/D3ThreePoint.lean).
A [second calculation](VacancyWords.md) contracts the matrix entries
directly and evaluates arbitrary products of traces. Both approaches
use oscillator structure and a prescription for removing common motion.
The [finite-height test](FiniteHeight.md) uses the full intermediate
quantum state. Deriving the vacancy rules from quantum gravity and the
[interacting problem](U23Roadmap.md) remain open.
