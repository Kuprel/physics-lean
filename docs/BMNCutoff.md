# How fast may the number of string modes grow?

In the [reduced pair calculation](BMNModes.md), the first correction
to the energy agrees with the particle calculation at *every fixed*
cutoff. What if we increase the cutoff while increasing the charge?

Let $L=M+1$ be the number of retained pairs and $J$ the charge. Fix
$g=\lambda/J^2>0$ and a mode $n$. Write $\omega_n=\sqrt{1+gn^2}$.
Take any integer sequences with $L,J\to\infty$. The
[sharp condition](../lean/math/BMNCutoffCharge.lean) is

$$
\boxed{\text{There are energy levels }E\text{ with }
J(E-2\omega_n)\to -2gn^2
\quad\Longleftrightarrow\quad L^2/J\to 0.}
$$

The statement is about eigenvalues of the finite string Hamiltonians
$D_s+S/J$ on the full retained pair band. No differentiability of a
chosen eigenvalue is assumed. The criterion concerns the energy of
one fixed pair. It gives no uniform claim for the
[change of basis](../lean/math/BMNUnitaryMatch.lean) on a growing band.

## An example with opposite signs

Take $n=g=1$, $J=k^6$ and send the integer $k$ to infinity.
All three limiting energies are $2\sqrt2$. The first corrections are
[checked in Lean](../lean/math/BMNCutoffExample.lean).

| Number of pairs $L$ | $L^2/J$ | Limit of $J(E-2\sqrt2)$ |
|---|---|---|
| $k^2$ | $1/k^2\to0$ | $-2$ |
| $k^3$ | $1$ | $-17/4$ |
| $k^4$ | $k^2\to\infty$ | $+1/4$ |

The difference survives even though all three cutoffs grow more slowly
than the charge. This example tests the truncated Hamiltonian itself.
It is outside any claim of a uniformly accurate two-loop approximation
for all the retained modes.

## The general formula

Write $s_0=2$, $s_m=\sqrt2$ for $m>0$,
$\ell_m=1/(\omega_m s_m)$ and $h_m=(2\omega_m-1/\omega_m)/s_m$.
Let $q$ be the limit of $L^2/J$ and $\delta=\sqrt g/2$.
When the denominator is nonzero, Lean [constructs levels](../lean/math/BMNCutoffThreshold.lean)
approaching $2\omega_n$ and proves [the same rate](../lean/math/BMNCutoffLaw.lean)
for every such sequence,

$$
J(E-2\omega_n)\longrightarrow
\ell_n^2-\frac{h_n^2}{1-q\delta}
=-2gn^2-\frac{q\delta h_n^2}{1-q\delta}.
$$

For $q=\infty$ the limit is $\ell_n^2$. At $q\delta=1$ the finite
formula is singular. Any levels approaching $2\omega_n$ there must
have $J|E-2\omega_n|\to\infty$. This last implication alone does
not establish the existence of a level at critical scaling.

## Why the square of the number of pairs appears

The [factorization](../lean/math/BMNCutoffForm.lean)
$S=\ell\ell^T-hh^T$ is exact. For an energy $E$ close to $2\omega_n$
write $A,B,C$ for the sums of $\ell_m^2,\ell_m h_m,h_m^2$, respectively,
each divided termwise by $2\omega_m-E$, over $m<L$ except $m=n$.
All other mode amplitudes can be [reconstructed](../lean/math/BMNCutoffSums.lean)
from the selected amplitude and the two inner products with $\ell,h$.
Set $z=1/J$, $a=1+zA$, $b=zB$ and $c=1-zC$. The
[exact energy equation](../lean/math/BMNCutoffCriterion.lean) is

$$
(E-2\omega_n)(ac+b^2)
=z\left(c\ell_n^2+2b\ell_n h_n-ah_n^2\right).
$$

The necessity proof keeps the determinant $ac+b^2$ as a factor.
For nonzero determinant, a root yields an explicit nonzero eigenvector.
The [gap estimate](../lean/math/BMNCutoffGap.lean) controls every other
denominator while the energy varies. The [limits](../lean/math/BMNCutoffWeights.lean)
are $A\to A_\infty$ finite, $B/L\to0$ and $C/L^2\to\delta$.
In particular $h_m^2/(2\omega_m-E)$ grows linearly in $m$.

The [existence proof](../lean/math/BMNCutoffExistence.lean) brackets a
root using the signs at two trial energies. For necessity one can
[isolate](../lean/math/BMNCutoffSplit.lean) $zL^2$ directly, without
assuming a limit for it. That is why the sharp condition includes
oscillating cutoff schedules.

The high-mode dependence identifies a missing control in the
first-curvature approximation. Omitted orders of the Hamiltonian and
other string states can affect the joint limit. The
[Lean checks](../lean/checks/CheckBMNCutoff.lean) establish these
statements in one projected bosonic sector. Full [U23](U23Roadmap.md)
remains open.
