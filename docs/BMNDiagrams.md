# Predicting the four-loop coefficient from the particle diagrams

The [four-loop spectrum](BMNFour.md) agrees with the scattering
calculation at every allowed mode on five or more sites exactly when
$\beta=4\zeta(3)$. Could that be a fit? We can determine $\beta$
before looking at a string energy.

The particle calculation starts from two regulated diagrams. The
[limit that defines the prediction](../lean/math/BMNDiagramCoefficient.lean)
contains no zeta values and no scattering phase. Its value is

$$
\boxed{\beta=4\sum_{n=1}^\infty\frac1{n^3}=4\zeta(3).}
$$

The [comparison theorem](../lean/physics/BMNDiagramPrediction.lean)
uses that result to predict the energy. For example, on five sites
the fourth coefficient above the free energy is $-920-128\zeta(3)$
in powers of $\lambda/(16\pi^2)$. On [four sites](BMNWrapping.md)
we still need separate input for the interactions circling the ring.

## What Lean starts from

The physics prescription is from [Beisert, McLoughlin and Roiban](https://arxiv.org/pdf/0705.0321).
We use the two maximal exchanges in Table 1, the residue convention
in equation 3.9, the reduced diagrams in A.3–A.4 and the subtractions
in C.1. For dimensional regularization the calculation uses the
Gamma expression for a bubble, a finite system of integration-by-parts
identities, and a convergent Feynman parameter integral. These rules
define a mathematical model. Deriving the rules and the operator
structure from the gauge field theory remains open. In particular
the regulator is a real variable in formulas for integrals and
recurrences. Lean does not integrate over a space with a noninteger
number of coordinates.

The proof derives the needed expansions. It does not assume the
series in B.6, the residues in 3.10, or the answer in 3.12. A
[compiled dependency check](../lean/checks/CheckBMNDiagram.lean)
verifies that the definition of $\beta$ uses only the diagram
calculation among project declarations. Its evaluation also uses
the real reciprocal-power series shared with the scattering proof.

## Where the number comes from

Use $e>0$, $d=4-2e$ and external momentum squared one. Removing
the common loop measure, the [elementary bubble](../lean/math/BMNDiagramLine.lean)
is

$$
L(a,b)=
\frac{\Gamma(a+b-d/2)\Gamma(d/2-a)\Gamma(d/2-b)}
{\Gamma(a)\Gamma(b)\Gamma(d-a-b)}.
$$

Set $L_0=L(1,1)$ and $H(x,y)=L(1+xe,1+ye)/L_0$. We have
$eL_0\to 1$. Euler's limit formula and a [summable log expansion](../lean/math/BMNDiagramGamma.lean)
give, for $|v|\le 1/2$,

$$
\left|\log\Gamma(1+v)+\gamma v
-\frac{v^2}2\zeta(2)+\frac{v^3}3\zeta(3)\right|
\le 2v^4\zeta(4).
$$

In the [normalized ratio](../lean/math/BMNDiagramPowers.lean)
both $\gamma$ and $\zeta(2)$ cancel. With $s=1+x+y>0$,

$$
H(x,y)=\frac{1+(s-1)e+(s^2-1)e^2+
 ((s-1)(s+1)^2-2((1+x)(1+y)s-1)\zeta(3))e^3}{s}+o(e^3).
$$

The [shift rules](../lean/math/BMNDiagramShifts.lean)
supply bubbles with a doubled line. This suffices for the
[triangle reductions](../lean/math/BMNDiagramTriangle.lean)
and one of the two four-loop diagrams.

## Why one integral can stay unevaluated

Write $G_r$ for the two-loop propagator graph with indices
$(1,1,1,1+re,e)$ on lines $k,k-p,l,l-p,k-l$, divided by $L_0^2$.
Raising the central index by one gives $e^2M_r$. The
[eight linear identities](../lean/math/BMNDiagramReduction.lean)
relate these to products of bubbles. Their [solution](../lean/math/BMNDiagramSolution.lean)
is checked both ways. For each fixed $r$ and sufficiently small
positive $e$, auxiliary values exist exactly for the calculated
$G_r$.

The finite graph in $M_r$ uses the parameter prescription of
[Bogner and Weinzierl, equations 7–9](https://arxiv.org/pdf/1002.3458).
For coordinates $(i,j,m,b,a)$ the [quadratic form](../lean/math/BMNDiagramGraphPolynomial.lean)
gives

$$
U=(i+j)(m+b)+a(i+j+m+b),\quad
F=ij(m+b)+mb(i+j)+a(i+m)(j+b).
$$

Split the integral into five regions according to which coordinate
is largest. In each region fix that coordinate at one and integrate
the four remaining coordinates over $(0,1]^4$.
The integrand is

$$
b^{re}a^e U^{-1+(4+r)e}F^{-1-(3+r)e}.
$$

The [definition of the master integral](../lean/math/BMNDiagramFinite.lean)
multiplies the sum by
$\Gamma(1+(3+r)e)/(\Gamma(1+re)\Gamma(1+e)(eL_0)^2)$.
The four choices of an outer line are grouped by symmetry.
If $P$ is the product of the four free coordinates, then
$P^3\le(UF)^4$ on [each chart](../lean/math/BMNDiagramCharts.lean).
For $0\le r\le 1$, $0\le e\le1/24$, the sum of the five
integrands is at most $40 P^{-7/8}$. This is integrable.
[Dominated convergence](../lean/math/BMNDiagramConvergence.lean)
therefore gives a common limit $m$, even for $r$ varying in the
unit interval.

For every fixed $r\ge0$ with a finite limiting master $m_r$,
the [cubic coefficient](../lean/math/BMNDiagramMaster.lean)
of $G_r$ contains precisely $2m_r$. In particular

| Graph | Constant | Linear | Quadratic | Cubic |
|---|---:|---:|---:|---:|
| $G_0$ | $1/3$ | $1/3$ | $1/3$ | $-7/3-22\zeta(3)/3+2m_0$ |
| $G_1$ | $5/24$ | $5/12$ | $25/24$ | $5/12-53\zeta(3)/6+2m_1$ |

## Extracting the prediction

After [subtraction](../lean/math/BMNDiagramSubtraction.lean) the
terms below cubic order vanish in units of $L_0^4$. Multiplying
back by $2eL_0^4$ and taking the limit gives

| Exchange | Diagram limit | Coefficient in the operator |
|---|---|---|
| $A$ | $-4-20\zeta(3)+4m_0$ | $-12-2\beta-4\delta$ |
| $B$ | $10+12\zeta(3)+12m_0-16m_1$ | $18+4\delta$ |

Adding the two limits gives $6-8\zeta(3)+16(m_0-m_1)$. The
operator sum is $6-2\beta$. The common limit eliminates the last
unknown and fixes $\beta$. Changing one master limit would change
the answer. The check file verifies this sensitivity separately.

The basis parameter here is $\delta=-2+3\zeta(3)-m$. The
long-chain energy comparison allows any real $\delta$. The
four-letter calculation uses the subtraction scheme of
[Fiamberti et al., equation 3.8](https://arxiv.org/pdf/0806.2095)
with its own $\delta=-4$. The two conventions need not coincide.
