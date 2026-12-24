# The spectral measure of the energy correlation

U24 asks how well the two walls retain a spatial difference of
the energy. The [ordinary detector tests](WilsonWallAmplification.md)
compare squared signals against the energy correlation above its
plateau. This note concerns that denominator.

Let M be any matched Wilson refinement. Write Y(t) = M.excess(t)
for t > 0. This is the time-time component of the energy correlation
after subtracting its long-time limit. It differs from the connected
trace in a selected vacuum sector used in [U26](WilsonTraceThreshold.md).
Keep the refinement fixed throughout.

## A positive measure without assuming a gap

`WilsonPublicCheck.Energy.reading_measure` in
[`CheckEnergyReadingLaw`](../lean/checks/CheckEnergyReadingLaw.lean)
gives a positive Borel measure ν on [0,∞) such that for every t > 0

$$
L(t) = \frac{2t}{45\pi}\int_0^\infty r^4 Y(\sqrt{t^2+r^2})\,dr
     = \int e^{-tx}\,d\nu(x).
$$

Both integrals are finite. The proof does not assume any lower
bound on the energy rate. The construction has four steps.

1. Put arbitrary real weights on finitely many spatial positions.
   Reflection positivity and translation invariance make all signed
   forward differences of the resulting quadratic form nonnegative.
   The `Bernstein` files pass from these inequalities to arbitrary
   finite tests whose exponential sum is nonnegative on [0,∞).
   A binomial average on a grid of mesh 1/n converges to each desired
   reading by its mean and variance.
2. Subtract the same form at time t+h, with h > 0. This removes the
   plateau and preserves the tests. Average the spatial positions
   with Gaussian weights, complete the square and use polar coordinates.
   The weight on the spatial radius r is proportional to r² exp(−ar²).
3. Write H(t,r) = Y(√(t²+r²)). Conservation and rotations give the
   angular response H + (3/5)r∂ᵣH + (1/15)r²∂ᵣ²H. Two integrations by
   parts change its weighted integral to
   (4a²/15) ∫₀^∞ r⁶ exp(−ar²) H(t,r) dr. Apply this at both times.
4. Set a = h, divide the difference of sixth moments by h and take
   h down to zero. The radial derivative bound gives an integrable
   majorant proportional to 1/(t²+r²). One last integration by parts
   gives 5t ∫₀^∞ r⁴ H(t,r) dr. Multiplying by a positive constant
   yields L. The representation theorem for positive Laplace tests
   supplies ν.

This argument constrains the size of the denominator. A proof of
U24 still needs a positive fraction retained by the actual walls.

## Inversion and the lowest mass

Put $(PF)(t)=\int_t^\infty rF(r)\,dr$ and $G=P^2Y/15$. The sixth
power bound on Y ensures that both integrals converge for t > 0.
Two integrations by parts give

$$
L(t)=\frac{t}{\pi}\int_{\mathbb R}G(\sqrt{t^2+s^2})\,ds.
$$

The line integral determines the decaying radial profile. The
[inversion proof](../lean/math/EnergyScalar.lean) recovers

$$
G(t)=\int_{[0,\infty)}\int_x^\infty
   \sqrt{E^2-x^2}\, e^{-tE}\,dE\,d\nu(x).
$$

This also proves [uniqueness of ν](../lean/physics/EnergyScalar.lean). The derivative $(PF)'(t)=-tF(t)$
recovers each previous profile on the positive axis.

Write m for M.energyRate. The existing Wilson slope result gives
$-Y'(t)/Y(t)\to m$. Applying l'Hôpital first to $tY/PY$ and then to
$t^2Y/P^2Y$ gives

$$
\frac{tY(t)}{(PY)(t)}\to m,\qquad
\frac{t^2Y(t)}{G(t)}\to 15m^2.
$$

The denominator derivatives are nonzero even when m vanishes.
For m > 0 the Wilson exponential bound on $t^3Y(t)$ now excludes
all masses less than m. Conversely, any lower bound on mass yields
the corresponding exponential bound on Y. Hence **the least point
of the support of ν is exactly m**. By
[`Charge.mass_interval`](../lean/checks/CheckGapSampling.lean), if ν vanishes
below a positive a, the Hamiltonian of M has no energy in (0,a/2).
The [charge argument](WilsonChargeBound.md) applies in the selected vacuum.
The theorem does not identify m with the first positive energy in a
particular vacuum sector.

## The long-time coefficient

Set $p(x)=\int_0^\infty\sqrt{2xu}\,e^{-u}\,du$ for $x\ge0$. The
scalar kernel at mass x factors by the substitution $u=t(E-x)$.
After multiplication by $e^{mt}t^{3/2}$ it decreases with t ≥ 1 for
every $x\ge m$. Thus the limit proved at integer times holds through
all real times. Combining with the second quotient above gives

$$
\lim_{t\to\infty} e^{mt} t^{7/2}Y(t)
=15m^2\,\nu(\{m\})\,p(m).
$$

This is [`Energy.residue`](../lean/checks/CheckEnergyThreshold.lean).
The limit can vanish. No existence of an atom or positive gap is
assumed or proved.

## What the choice of wall test asks for

Normalize by the full mass reading L(t). Even if ν has no atom at
the endpoint, [`Energy.full_scale`](../lean/checks/CheckEnergyScale.lean)
gives

$$
\lim_{t\to\infty} \frac{t^{7/2}Y(t)}{L(t)}=15m^2p(m).
$$

To see why, split the kernel integral near the first mass. On a short
interval starting at m the scaled coefficient is uniformly close to
p(m) at late times. Above any fixed a > m the error is bounded by
$e^{a(1-t)}G(1)$. A shorter interval ending at some b strictly between
m and a has positive measure. Its contribution to L(t) decays slowly
enough that the error divided by L(t) vanishes.

Let Q be the ordinary score $2(2g(W)-g(0)-g(2W))-\|a\|^2$ from the
[wall construction](WilsonWallAmplification.md), with $W=2k\lceil\sqrt t\rceil$.
Fix k ≥ 1 and δ > 0 independently of the box. Allow placement and
detector to vary. The following tests quantify over those constants
and use the original ordered sequence of times, periods and cutoffs.

| Score achieved arbitrarily late | Exact condition at fixed model and axis |
|---|---|
| $Q\ge\delta L(t)/t^{7/2}$ | U24 capture |
| $Q\ge\delta e^{-mt}/t^{7/2}$ | U24 capture and $\nu(\{m\})>0$ |

[`CheckWallReferenceMass`](../lean/checks/CheckWallReferenceMass.lean)
also proves the necessary inequality
$\delta\le3024 k^4m^4 p(m)\nu(\{m\})$ for the second row. This can
certify a finite atom from a sufficiently large wall signal. It
does not require isolation of that mass.

## Individual detector requirements

Use either $R(t)=L(t)$ or $R(t)=e^{-mt}$ throughout. For a detector
in the common patch let

$$
A=g(W)-g(0)-g((J+1)W)+g(JW).
$$

Here B > 0 bounds the row sums of the real Wilson correlation matrix
of its W shifts. [`CheckWallSeedEquivalence`](../lean/checks/CheckWallSeedEquivalence.lean)
proves that the corresponding row of the table is equivalent to

$$
A^2\ge\delta B R(t)/t^4
$$

for some fixed $k\ge1$, $J\in\{2,3\}$ and $\delta>0$. The same
ordered quantifiers apply. B may vary with the box in this test.

Alternatively choose $W^2$ observables in the patch, each with W
shifts, and use a uniform row bound B for the whole array. It suffices
that every observable satisfy $A\ge\alpha\sqrt{R(t)/t^5}$ with one
fixed α > 0 and one fixed J ≥ 2. With the pure exponential this is a
signal of order $t^{-5/2}e^{-mt/2}$. In that case
[`CheckWallArraySpectrum`](../lean/checks/CheckWallArraySpectrum.lean)
gives the necessary inequality

$$
\alpha^2/B \le 378 J^2 k m^4 p(m)\nu(\{m\}).
$$

The remaining construction must control both the signal and the
row sums for actual Wilson wall observables.

## The original correlation at every positive time

The measure also gives the energy directly. Define

$$
K_n(t,x)=\int_x^\infty (E^2-x^2)^{n+1/2}e^{-tE}\,dE,
\qquad K=K_2 .
$$

[`CheckEnergyShellLaw`](../lean/checks/CheckEnergyShellLaw.lean)
proves $Y(t)=\int K(t,x)\,d\nu(x)$ and
$-Y'(t)=(t/7)\int K_3(t,x)\,d\nu(x)$. Finiteness holds for both
integrals at every positive time. To pass from G to Y, use
$\partial_t K_n=-t K_{n+1}/(2n+3)$ twice. This identity follows by
integration by parts in E. The integrand at the lower endpoint
vanishes, including at x = 0. A smaller positive time absorbs the
extra energy powers in both integrals.

Let $D=\partial_t^2+(7/t)\partial_t$. Another integration by parts
shows that $DY$ and $D^2Y$ have the same representation with extra
factors $x^2$ and $x^4$. In particular, for the existing Wilson
effective mass $b(s)$,

$$
b(s)^2=\frac{\int x^2 K(s,x)\,d\nu(x)}{Y(s)}.
$$

[`CheckEnergyBounds`](../lean/checks/CheckEnergyBounds.lean) gives,
for $0<s\le t$,

$$
\frac{K(t,b(s))}{K(s,b(s))}\le \frac{Y(t)}{Y(s)}
\le \frac{K(t,m)}{K(s,m)}.
$$

Indeed, $m\le b(u)\le b(s)$ throughout $u\ge s$. For two radial
profiles ordered by local mass throughout this interval, the
Wronskian multiplied by $u^7$ has a derivative of fixed sign.
The decay bounds at infinity fix the sign of the Wronskian itself,
which orders the logarithmic slopes. The single-mass profiles have
constant local mass and give the two comparisons.

For any $0\le a\le m$ the quotient $Y(t)/K(t,a)$ decreases to
$\nu(\{a\})$. Every strictly heavier shell contributes zero to the
limit. Its quotient at time one gives the integrable bound for late
times. At zero mass $K(t,0)=120/t^6$, so
$t^6Y(t)\to120\nu(\{0\})$. Vanishing of this limit still allows a
continuous spectrum extending to zero.

## How much weight lies at high mass?

Write $d=\dim\mathfrak g$. The short-distance normalization fixes
$A=3d/\pi^4$ through $t^8Y(t)\to A$ as $t\downarrow0$.
[`CheckEnergyGrowth`](../lean/checks/CheckEnergyGrowth.lean) gives the two limits

$$
\lim_{t\downarrow0}t^2L(t)=\frac{A}{720},\qquad
\lim_{R\to\infty}\frac{\nu([0,R])}{R^2}
 =\frac{d}{480\pi^4}.
$$

For the first, scale $r=tu$ in the formula for L. The sixth-power
bound on Y gives an integrable majorant proportional to $1/(1+u^2)$.
The remaining integral of $u^4/(1+u^2)^4$ on the positive axis is
$\pi/32$.

For the second, damp the mass reading by $\exp(-tx)$ and test it
against continuous functions of $\exp(-tx)$. The powers give L at
integer multiples of t. Polynomial approximation identifies the
limiting reading with density $(A/720)y\exp(-y)$ for $y=tx$.
Two continuous functions bound the sharp cutoff from either side,
including the endpoint. They cancel the damping on the interval
where they are fully on. Shrinking the transition interval at $y=1$
leaves the factor $\int_0^1 y\,dy=1/2$.

For each fixed $c>1$, the ratio $\nu((R,cR])/R^2$ tends to
$(c^2-1)d/(480\pi^4)$. Every such interval meets the support for
all sufficiently large R. This conclusion permits gaps of smaller
relative size and gives no positive lower bound on the first mass.

## What survives multiplication by a power of time?

One can read the positive mass atoms from the correlation at zero
spatial displacement. Define $Z(t)=t^{7/2}Y(t)$ and $c(x)=15x^2p(x)$.
[`CheckEnergyReduced`](../lean/checks/CheckEnergyReduced.lean) proves that
$Z(t)=\int e^{-tx}\,d\omega(x)$, with a unique positive measure
$\omega$. Its support is $[m,\infty)$. In particular its support has
no gaps, even when the original invariant-mass measure $\nu$ does.

For every Borel set B of zero Lebesgue measure,

$$
\omega(B)=\int_B c(x)\,d\nu(x).
$$

In particular, $\omega(\{x\})=c(x)\nu(\{x\})$ for every x.
The coefficient is positive for x > 0 and vanishes at zero. Use
the limit of $t^6Y(t)$ above to test the zero-mass atom separately.
For an arbitrary Borel set B the exact condition is

$$
\omega(B)=0 \quad\Longleftrightarrow\quad
|B\cap(m,\infty)|=0\quad\text{and}\quad\nu(B\cap(0,\infty))=0 .
$$

Here $|\cdot|$ is Lebesgue measure. In particular, a positive-mass
atom can be recovered from the auxiliary measure, but testing it
for an empty interval above that atom would always fail.

### Why the continuous weight appears

At fixed mass x write $Z_x(t)=t^{7/2}K(t,x)$. The radial equation
becomes

$$
Z_x''(t)=\left(x^2+\frac{35}{4t^2}\right)Z_x(t).
$$

The massless comparison makes $-Z_x'$ positive. For every nonnegative
integer k, negative differentiation takes $Z_x/t^k$ and $-Z_x'/t^k$
to nonnegative linear combinations of functions in this same family.
The sign of each forward difference follows by induction on its
order. The [positive tests](../lean/math/DampedSystem.lean) give a
Laplace measure $\omega_x$ for $Z_x$. It has minimum support point x
and atom $c(x)$ there. For x > 0 it is the unit-mass law with
energies multiplied by x and weights by $x^{5/2}$. Use a separate
law at zero. This constructs a measurable family to integrate over ν.

Multiplication of a Laplace transform by $35/(4t^2)$ amounts to
convolution of its measure with the density $(35/4)u$ on u > 0.
Uniqueness of the measure already follows from all the positive
integer readings, by continuous tests of the damped exponential.
Consequently the equation above gives the measure identity

$$
(E^2-x^2)\,d\omega_x(E)
= d\left(\omega_x * \left(\frac{35}{4}u\,1_{u>0}\,du\right)\right)(E).
$$

The convolution is absolutely continuous, so away from x there is
no singular weight. For the full mixture the same argument gives
an inequality with m in place of x and the left side at least the
right. The excess is the transform measure from weighting each
original shell by $x^2-m^2$. The convolution charges every Borel set
of positive length above m. These two facts prove the stated formulas.

## A bound from two readings

For every $a\le m$, every $t>0$ and every integer $n\ge0$,
[`CheckEnergyCorrected`](../lean/checks/CheckEnergyCorrected.lean) proves

$$
(-1)^n\partial_t^n\left(e^{at}Z(t)\right)>0.
$$

The translated measure has nonzero weight in every upper tail.
Take $q(t)=-\partial_t\log Z(t)$. This is the mean of E under
$e^{-tE}\,d\omega(E)/Z(t)$. Its derivative is minus the variance,
which is strictly negative. In terms of the effective mass b,

$$
m < q(t)=-Y'(t)/Y(t)-7/(2t),\qquad
q'(t)=q(t)^2-b(t)^2-35/(4t^2)<0.
$$

At short distance $tq(t)\to9/2$. At long distance $q(t)\to m$.
For $0<s<t$ define $Q(s,t)=(\log Z(s)-\log Z(t))/(t-s)$. The
mean value theorem gives $m<q(t)<Q(s,t)<q(s)$. Thus Q decreases
strictly when either or both endpoints move later and neither moves
earlier. It tends to m as the first time tends to infinity, with
arbitrary positive spacing. This upper bound uses two readings
above the plateau. Its positivity at any finite pair of times is
compatible with zero limiting rate.
