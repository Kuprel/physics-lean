# Four letters and a virtual particle going around the ring

How much does the size of the ring matter? For the four-letter
Konishi example, omitting one finite-size term changes the predicted
fourth coefficient by **more than 127**. Lean calculates the missing
number two ways. It compares local exchanges on the ring with a
sum over all positive charges and all real momenta on the string
worldsheet.

| Contribution to the coefficient of $t^4$ | Value |
|---|---|
| Rational scattering equation | $-2820$ |
| [BES phase](BMNBES.md) | $-288\zeta(3)$ |
| Virtual particles going around the ring | $324+864\zeta(3)-1440\zeta(5)$ |
| Total on the string side | $-2496+576\zeta(3)-1440\zeta(5)$ |
| Nonconstant mode of the gauge operator | $-2496+576\zeta(3)-1440\zeta(5)$ |

Here $t=\lambda/(16\pi^2)$. The energy above the free value starts
with $12t-48t^2+336t^3$. The [comparison](../lean/physics/BMNWrapAgreement.lean)
and [checks](../lean/checks/CheckBMNFour.lean) reproduce a known
perturbative result. The calculations take published interaction
rules as input. No infinite-volume quantum field theory or full
worldsheet dynamics has been constructed here.

## Particle calculation

A four-loop interaction can occupy five sites. The [longer-chain
calculation](BMNFour.md) needs all five to be distinct. On four
sites we use the two lists of chiral exchanges in
[Fiamberti et al., equations 3.8–3.9 and 4.12](https://arxiv.org/pdf/0806.2095).
The first list has the range-five terms subtracted. The second
includes exchanges across the closing bond. The [definitions](../lean/math/BMNWrapGauge.lean)
keep the constants $z,w$, a basis parameter $\delta$, an antisymmetric
coefficient $\eta$, the dressing coefficient $\beta$ and a multiplier
$r$ of the second list free.

Up to a rotation the two marked letters are adjacent or opposite.
Summing over starting sites gives a [two-dimensional action](../lean/math/BMNWrapWord.lean).
One mode is constant. The other has values $1,-2$ and fourth coefficient

$$
-6\bigl(516+8\delta+12\beta-r(68+144z-240w)\bigr).
$$

The [full spectrum in this sector](../lean/math/BMNWrapSpectrum.lean)
is independent of $\eta$. Substitute the scheme $\delta=-4$ of
that paper, $\beta=4z$, $r=1$, $z=\zeta(3)$ and $w=\zeta(5)$.
These give the last row of the table. The second list alone yields
$408+864z-1440w$. To compare with the virtual-particle term, we
must subtract the asymptotic scattering prediction from the **whole**
gauge answer. This changes the rational part from 408 to 324.

## String calculation

The [four-letter rational equation](../lean/math/BMNFourShort.lean)
reduces to a polynomial recursion for the scaled energy. Its
fourth-order contribution combines with the phase to give the
first two rows. The extra input comes from
[Bajnok and Janik, equations 63 and 65–67](https://arxiv.org/pdf/0807.0399).
We use their leading propagation, scalar and matrix factors, with
the coupling powers taken out. The [complex product](../lean/math/BMNWrapWorldsheet.lean)
has zero imaginary part. For charge $Q\ge1$ and real momentum $x$
the signed coefficient is

$$
M_Q(x)=
\frac{-147456Q^2(3(x^2+Q^2)-4)^2}
{(x^2+Q^2)^4 P_{Q-1}(x)P_{Q+1}(x)},\qquad
P_r(x)=9x^4+6(3r^2-1)x^2+(3r^2+1)^2 .
$$

At $Q=1$ the two removable singularities at $x=\pm1/\sqrt3$
have measure zero. The [partial fraction proof](../lean/physics/BMNWrapSplit.lean)
handles this case separately. The [integrals](../lean/physics/BMNWrapIntegrals.lean)
use primitives of shifted quadratic factors and [their powers](../lean/math/BMNWrapIntegrals.lean).
For $L(q)=3q^2+3q+1$, put

$$
T(q)=\frac{1296q}{3q^2+1},\quad
S(q)=-\frac{1296}L+\frac{3240}{L^2}-\frac{1944}{L^3}+\frac{324}{L^4},
\qquad B(q)=2S(q)+T(q)-T(q+1)
$$

where $L=L(q)$. For each charge the [integrated answer](../lean/physics/BMNWrapTelescope.lean)
is

$$
I_Q=\int_{\mathbb R}M_Q(x)\frac{dx}{2\pi}
=B(Q-1)-B(Q)+\frac{864}{Q^3}-\frac{1440}{Q^5}.
$$

Now $B(0)=324$ and $B(Q)\to0$. The [absolutely convergent
sum](../lean/physics/BMNWrapSum.lean) is precisely the third row.
If a common multiplier is put on this virtual contribution, the
energy error is $o(t^4)$ **if and only if the multiplier is one**.
This test fixes one overall coefficient. It does not determine
the individual amplitudes from one energy measurement.

## A bound after finitely many charges

Write $s_N=\sum_{Q=1}^N I_Q$ and $u=N(N+1)$. With
$C_N=(252u^3-5392u^2/5+10672u/3-12864176/945)/u^7$,
[polynomial inequalities](../lean/math/BMNWrapBounds.lean) bound
each consecutive difference. The [tail theorem](../lean/physics/BMNWrapTail.lean)
gives, for every $N\ge1$,

$$
s_N-C_N-\frac{27820712}{405u^8}
<\sum_{Q=1}^\infty I_Q<s_N-C_N .
$$

With [twelve charges](../lean/physics/BMNWrapPrecision.lean) and that
tail estimate, the infinite sum lies strictly between
$-130.59880307656324$ and $-130.59880307656304$.
The interval uses rational arithmetic throughout. It measures
truncation of the charge sum at order $t^4$ and gives no bound on
higher powers of the coupling.
