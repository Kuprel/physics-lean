# The third energy coefficient distinguishes the two scattering rules

Take a ring of $J$ background letters and two identical excitations.
Moving one excitation past the other can change its phase.
Through two loops, either [proposed scattering rule](BMNBethe.md)
reproduces the energy coefficients of the model. At three loops, the local
particle interactions distinguish them.

| Test | Rational rule | Rational rule with the full AFS phase |
|---|---|---|
| Four letters, coefficient of $t^3$ | **336**, agrees with the ring | 264 |
| Any $J\ge 2n>0$, coefficient of $g^3$ | **Agrees** | Too low by $A^3\cos^2\theta/(2(J+1))$ |
| First $1/J$ correction at fixed $g=n=1$ | $1-2\sqrt2$ | **$-2$**, agrees with string curvature |

Here $t=\lambda/(16\pi^2)$, $g=\lambda/J^2$, $\theta=n\pi/(J+1)$
and $A=(J/\pi)^2\sin^2\theta$. Each row compares a different
coefficient. The first two take weak coupling at fixed $J$. In
the third, $\lambda=gJ^2$ tends to infinity. The table tests the
use of a **constant** multiplier for the extra phase. The
[coupling-dependent calculation](BMNBES.md) passes both tests.

## What goes into the particle calculation

The planar interaction is an input. Lean starts from two published
operators and checks their consequences independently of the
scattering equation.

* [Beisert, Dippel and Staudacher, Table 1](https://arxiv.org/pdf/hep-th/0405001)
  give a symmetric permutation operator. Their expansion parameter
  $g_{\rm BDS}^2$ equals $2t$. Thus the three-loop coefficient is
  [eight times their $H_4$](../lean/math/BMNThreeDensity.lean).
  The general two-excitation coefficients in their Appendix A
  give an independent comparison with the formula below.
* [Sieg, equations 2.2, 2.5 and 6.14](https://arxiv.org/pdf/1008.3351)
  computes the interaction from superspace diagrams. Each chiral
  factor acts by an adjacent swap minus the identity. The
  [Lean input](../lean/math/BMNThreeChiral.lean) keeps the
  antisymmetric term found in that calculation. The diagram
  integrals and their regularization are outside the proof.

For the symmetric operator write $\{i_1,\ldots,i_k\}$ for a sequence
of adjacent swaps summed over cyclic starting sites. The empty
sequence sums the identity over those sites. The cubic coefficient is

$$
60\{\}-104\{1\}+4\{1,3\}
 +24(\{1,2\}+\{2,1\})-4(\{1,2,3\}+\{3,2,1\}).
$$

The [state](../lean/math/BMNThreeChain.lean) assigns a real amplitude
to each pair of sites, is invariant under translation and exchange,
and vanishes on coincident sites. Each energy shift $b$ satisfies
the local eigenvalue equation on every pair of distinct sites with
a nonzero state. The energy above the background charge is $2+b$.

## Where the coefficient comes from

Let $u_p$ be the amplitude at separation $p+1$, $0\le p\le J$.
Reflection gives $u_{J-p}=u_p$. Denote the matrix coefficients of
$t,t^2,t^3$ by $H_1,H_2,H_3$. Let $e_p$ be the sum of the unit
vectors at $p$ and $J-p$, counting both even when they coincide,
and write $w_p=e_0-e_p$. Summing the four-site permutations gives

$$
H_3=H_1^3/8+20w_1w_1^\top-2w_2w_2^\top.
$$

The two [contact terms](../lean/math/BMNThreeWalls.lean) include
the cases in which the four-site interaction reaches both marked
letters. At $J=2$ the last contact vanishes. The
[entire spectrum](../lean/math/BMNThreeExample.lean) of either
three-loop polynomial then consists of $0$ and $12t-48t^2+336t^3$
for all real $t$, including degeneracies.

For a general ring, start from $u_p=\cos((2p-J)\theta)$. Differentiate
the [standing wave](../lean/math/BMNThreeWaves.lean) twice and
solve the [contact equations](../lean/math/BMNThreeShifts.lean).
The [corrected wave](../lean/math/BMNThreeBalance.lean) has an
[exact residual](../lean/math/BMNThreeTrial.lean) of the form
$t^4(v_4+t v_5)$. The spectral theorem gives a
[computable interval](../lean/math/BMNThreeUnits.lean) containing
a true energy of the symmetric three-loop operator.

With $L=J+1$ and $c=\cos^2\theta$, the result in shared units is

$$
b=gA-g^2 A^2(1/4+c/L)
  +g^3 A^3\left[1/8+\frac{c(3/4+c/2)}L+
    \frac{c(5c/2-3/4)}{L^2}\right]+O_J(g^4).
$$

This holds for every mode $0\le 2n\le J$, $J\ge2$. The zero mode
has zero coefficients. The different first slopes distinguish
all $\lfloor J/2\rfloor+1$ branches. The [exhaustion proof](../lean/math/BMNThreeBranches.lean)
shows that even a discontinuous selection of actual levels with
the stated limiting slope has these same coefficients.

## Check using the direct superspace result

After [summing around the ring](../lean/math/BMNThreeTwist.lean),
Sieg's coefficient is $H_3+K$, where

$$
K=2(w_1w_2^\top-w_2w_1^\top)=
\tfrac12[H_1,w_1w_1^\top].
$$

This [commutator identity](../lean/math/BMNThreeSkew.lean)
explains why changing the coefficient of $K$ changes the
wave but leaves the cubic energy unchanged. Lean proves this
for the [family](../lean/math/BMNThreeModel.lean)

$$
tH_1+t^2H_2+t^3(H_3+rK)+t^4 R(t)
$$

with arbitrary fixed real $r$ and a continuous real matrix $R(t)$
preserving the reflection symmetry. The symmetric choice has $r=0$.
The direct calculation has $r=1$.

There is a subtlety. For $r\ne0$ the operator can be asymmetric,
so a small residual alone could mislead. At a simple unperturbed
level a [cofactor argument](../lean/math/BMNThreeCofactor.lean)
gives a sign change and hence a nearby real eigenvalue.
[Projecting onto all reflection-even modes](../lean/math/BMNThreeCoordinates.lean)
makes the argument apply to the physical space.
The [result](../lean/math/BMNThreeRobust.lean) covers every allowed
continuous remainder for each fixed $J$. It gives no uniform estimate
as $J$ grows and makes no assertion that the full gauge theory supplies
such a remainder. Different truncations may differ beyond third order.

## Which phase passes

For $d\in[0,1]$ multiply the extra phase of
[Arutyunov, Frolov and Staudacher](https://arxiv.org/pdf/hep-th/0406256)
by $d$. [Expanding the unique real root](../lean/math/BMNBetheCubic.lean)
gives a cubic coefficient smaller than the particle coefficient by

$$
d\,\frac{A^3\cos^2\theta}{2(J+1)}.
$$

For a positive mode the factor multiplying $d$ is strictly positive.
[Agreement through cubic order](../lean/math/BMNThreeSelection.lean)
means that some actual shift and the proposed shift differ by $o(g^3)$.
This is possible **exactly when $d=0$**. The
[direct superspace calculation](../lean/checks/CheckBMNThree.lean)
gives the same answer. At large $J$, the particle coefficient approaches
$n^6/8$ with first correction $n^6/(2J)$. For $d=1$ the scattering
coefficient has no $1/J$ term.

Independently, the [string curvature test](BMNBethe.md) at fixed
positive $g$ requires **$d=1$**. Letting the string cutoff grow at
a different rate cannot make a single constant pass both tests.
The comparison reproduces a known three-loop discrepancy in these
approximations. A separate [Lean calculation](BMNBES.md) starts
from the [BES dressing phase](https://arxiv.org/pdf/hep-th/0610251).
It preserves the cubic coefficient, changes the energy first at
fourth order and gives the string correction in the large-charge
limit. Finite-size effects and the full [U23 problem](U23Roadmap.md)
require further work.
