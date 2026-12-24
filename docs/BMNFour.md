# When does the four-loop particle energy match the scattering equation?

Take a cyclic chain of $J$ background letters and two identical
excitations. With at least five letters, **every nonzero two-particle
mode gives the same answer**. To agree with the [BES scattering
phase](BMNBES.md) through fourth order, the free coefficient $\beta$
in the particle interaction must equal $4\zeta(3)$. That value works
for every allowed mode and for every value of a second parameter
$\delta$. At [four letters](BMNWrapping.md) the calculation changes.

For example, on five letters the possible energies above the free
energy for the truncated operator are zero and

$$
8t-24t^2+136t^3-(920+32\beta)t^4,\qquad
t=\lambda/(16\pi^2).
$$

The [scattering prediction](../lean/physics/BMNFourExample.lean)
has fourth coefficient $-920-128\zeta(3)$. In particular, setting
$\beta=0$ fails, even if we allow an arbitrary choice of eigenvalue
at every coupling. [Lean checks](../lean/checks/CheckBMNFour.lean)
include this example and the four-letter exception.

## Which physics entered?

The interaction is planar and restricted to the two-letter scalar
sector. Through third order the input consists of the [local exchanges](BMNThree.md)
in the scheme with vanishing real three-loop basis parameter.
At fourth order the [five-site density](../lean/math/BMNFourDensity.lean)
is [Fiamberti et al., equation 3.6](https://arxiv.org/pdf/0806.2095).
Each chiral factor exchanges two sites and subtracts the identity.
We set three antisymmetric parameters to zero and leave
$\delta=\epsilon_{3a}$ and $\beta$ free. The form of this operator
already uses physical and integrability constraints. The independent
[Feynman diagram calculation by Beisert, McLoughlin and Roiban](https://arxiv.org/pdf/0705.0321)
gives $4\zeta(3)$ in their equations 3.11–3.12. Lean now [derives
that value from the regulated diagrams](BMNDiagrams.md).

On the other side the input consists of the rational scattering
equation, the dispersion relation and the double Fourier integral for
the phase. The calculation compares two specific mathematical models.
It gives no derivation of the full dilatation operator or of the phase
from the defining physical theories in [U23](U23Roadmap.md).

## Why only one parameter survives

The gap $i$ between the excitations runs from 0 to $J$. Translation
invariance and interchange symmetry leave a vector $u_i=u_{J-i}$.
Let $D_1$ be the one-loop matrix and $e_i$ the coordinate vectors.
Write $v_d=e_0+e_J-e_d-e_{J-d}$ and $V=(v_1,v_2,v_3)$.
The fourth-order contribution to the matrix is

$$
D_4=-\frac5{64}D_1^4+
 V\begin{pmatrix}
 -202-12\beta & 2\beta-2-4\delta & -20-4\delta\\
 2\beta-2-4\delta & 56+8\delta & 0\\
 -20-4\delta & 0 & -2
 \end{pmatrix}V^T .
$$

The [local reduction](../lean/math/BMNFourLocal.lean) considers
where both particles are relative to each block of five sites.
The [sum over the ring](../lean/math/BMNFourSweep.lean) includes
blocks crossing the origin. The [spectral equivalence](../lean/math/BMNFourRing.lean)
also covers short chains where contact vectors overlap or vanish.

Write $g=\lambda/J^2$, $F_J=J^2/(16\pi^2)$ and $t=F_Jg$. Let $2x$
be one momentum in the rational equation, $E_0$ its total energy,
$p=(E_0-2)/t$ and $a=16\sin^2 x$. The [endpoint identity](../lean/math/BMNFourShell.lean)
gives

$$
a=p+tp^2/4,\quad R=1+tp(8-a)/16,\quad h=p\cos(Jx)/4,\quad
-8R\sin((J+1)x)\sin x=tha .
$$

A standing wave $c_i(x)=\cos((2i-J)x)$ needs two corrections near
the endpoints. With $e=e_0+e_J$ take

$$
u=R c(x)+th e+t^2h(a-8)D_1e/16 .
$$

The [exact residual](../lean/math/BMNFourResidual.lean)
$(\sum_{k=1}^4t^kD_k)u-(E_0-2)u=t^4r$ has a continuous scaled
remainder along the rational branch. At
$\theta=n\pi/(J+1)$, $0<2n\le J$, its [limiting projection](../lean/math/BMNFourCancellation.lean)
is

$$
c(\theta)^T r(0)=-\beta\cos^2(J\theta)(16\sin^2\theta)^3/4,\qquad
\|c(\theta)\|^2=(J+1)/2 .
$$

The terms in $\delta$ cancel. The [adjugate argument](../lean/math/BMNFourCofactor.lean)
uses simplicity of this one-loop eigenvalue to convert the residual
into a statement about actual levels. It needs no differentiable
choice of eigenvectors.

## The comparison

Let $f$ be a particle energy above the free energy with leading
coefficient $A=(J/\pi)^2\sin^2\theta$ in $g$. For any solution of
the specified scattering equation with energy $E$, the
[discrepancy theorem](../lean/physics/BMNFourMatch.lean) gives

$$
\lim_{g\downarrow0}\frac{f(g)-(E-2)}{g^4}
=(4\zeta(3)-\beta) F_J\frac{A^3\cos^2\theta}{2(J+1)} .
$$

The factor multiplying the difference is strictly positive.
The theorem `FourLoop.passes_iff` also proves existence at the
matching value. It infers the leading mode from agreement, so that
switching levels cannot conceal the discrepancy. This is an
order-by-order test at fixed length. The [large-charge test](BMNBES.md)
uses the same phase in a different limit.
