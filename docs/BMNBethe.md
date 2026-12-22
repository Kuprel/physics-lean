# Which scattering rule gives the string energy?

Imagine moving one excitation all the way around a cyclic word.
Its phase must close after it scatters past the other excitation.
Two published proposals assign different phases to that encounter.
At each allowed charge both have a unique solution on the chosen real
branch. The extra phase **strictly lowers the energy** at every
positive coupling. The [two-loop calculation](BMN.md) cannot distinguish
the two proposals. The [third particle coefficient](BMNThree.md)
does. At fixed charge only the rational rule agrees through that order.
At large charge the string correction instead selects the full phase.

Let $J$ count the background letters, $n$ be the positive mode number,
$g=\lambda/J^2$ and $\omega=\sqrt{1+gn^2}$. Write the pair energy
above $J$ as $E=2\omega+b/J+o(1/J)$ for fixed $g,n$.

| Calculation | Coefficient $b$ | At $g=n=1$ |
|---|---|---|
| Rational scattering alone | $-4gn^2/\omega+2gn^2/\omega^2$ | $1-2\sqrt{2}\approx-1.8284$ |
| With the additional AFS phase | $-2gn^2$ | $-2$ |
| [First string curvature interaction](BMN.md) | $-2gn^2$ | $-2$ |

The [Lean checks](../lean/checks/CheckBMNBethe.lean) include these
values. The [difference](../lean/math/BMNBetheRate.lean) is
$2gn^2(1-1/\omega)^2$. Its ratio to $g^3$ tends to $n^6/2$ when
$g\downarrow0$ **after** taking the large-charge limit.

## Physical inputs

The first row uses the asymptotic two-body equation of
[Beisert, Dippel and Staudacher, section 2.6](https://arxiv.org/pdf/hep-th/0405001).
The second adds the phase proposed for strings by
[Arutyunov, Frolov and Staudacher, equations 2.1–2.8](https://arxiv.org/pdf/hep-th/0406256).
Their leading energy comparison is known. Here Lean starts with the
equations and charge products, proves existence and uniqueness, and
checks the limiting energy against the independently computed quartic
string interaction.

The AFS phase is a **string-motivated input**. Agreement tests the
consistency of these proposals. It cannot supply an independent
particle derivation of that phase. A fixed AFS phase at finite $J$
is a model for this test. Higher contributions to the dressing factor
and finite-size effects are outside the calculation. See
[Beisert, Eden and Staudacher](https://arxiv.org/pdf/hep-th/0610251)
and the [two limits of the full phase](BMNBES.md) for the
coupling-dependent calculation. All results here use the planar
description with the rank already taken large.

## Exact equations

Set $p=2x$ with $0<x<\pi/2$, $T=\lambda/(8\pi^2)$ and
$w=\sqrt{1+8T\sin^2 x}$. The opposite momenta $p,-p$ have total
energy $2w$. Let $d$ multiply the extra phase. The two proposals
take $d=0$ and $d=1$. Intermediate values let us test sensitivity.

$$
e^{2i(J+2)x}=
\frac{w\cot x+i}{w\cot x-i}\ e^{2idF(x,w)}.
$$

For $T>0$ and $j\ge1$ the [charge formula](../lean/math/BMNBetheCharges.lean)
is $q_{j+1}(x)=2\sin(jx)((w-1)/(2T\sin x))^j/j$.
The half-phase $F$ is the sum of

$$
(T/2)^{j+1}\left(q_{j+1}(x)q_{j+2}(-x)-q_{j+2}(x)q_{j+1}(-x)\right).
$$

The series [converges](../lean/math/BMNBetheSeries.lean) because
$|(w-1)/(w+1)|<1$. The [complex equations](../lean/math/BMNBethePair.lean)
hold for both momentum directions, with opposite phases and the
energy computed from the second charge.

Put $\alpha=\arctan(\tan x/w)$. The numbered branch is
$(J+2)x=n\pi+\alpha+dF$. Summing the adjacent harmonics using the
[Taylor series of the logarithm](../lean/math/BMNBetheLogSum.lean)
and [checking its argument](../lean/math/BMNBetheAngle.lean) gives

$$
F=2(x-\alpha)+2w\cot x\,\log\frac{\cos x}{\cos\alpha}.
$$

The logarithm here has positive real argument. For $w>1$ the full
expression is strictly negative. At zero coupling it vanishes by
continuous extension.

## No choice of a preferred root

For $J\ge2n$, $n\ge1$, $g\ge0$ and $0\le d\le1$, the
[finite equation](../lean/math/BMNBetheFinite.lean) has a root.
The [residual divided by $\cos x$](../lean/math/BMNBetheIncreasing.lean)
is strictly increasing throughout the interval. Thus the
[root is unique](../lean/math/BMNBetheUnique.lean), and both
momentum and energy decrease strictly with $d$ when $g>0$.

The [bounds](../lean/math/BMNBetheBounds.lean) are

$$
\frac{n\pi}{J+2\omega}\le x\le\frac{n\pi}{J+1}.
$$

In particular $Jx\to n\pi$ for every choice of solutions. At fixed
charge, put $\theta=n\pi/(J+1)$ and $A=(J/\pi)^2\sin^2\theta$.
The [weak expansion](../lean/math/BMNBetheContact.lean) through
$g^2$ agrees with a true eigenvalue of the original two-loop
permutation operator, including the adjacent-letter term,

$$
E-2=gA-g^2 A^2\left(\tfrac14+\frac{\cos^2\theta}{J+1}\right)+o(g^2).
$$

At fixed $g>0$, the [large-charge limit](../lean/math/BMNBetheSpectra.lean)
gives $b=-2gn^2+(1-d)2gn^2(1-1/\omega)^2$. This uses the full
square-root dispersion. The [two-loop polynomial alone](BMNFull.md)
has a different limit on its high modes.

The next coefficient, for $c=\cos^2\theta$, is
[proved from the same root](../lean/math/BMNBetheCubic.lean) to be

$$
A^3\left[\tfrac18+\frac{c(3/4+c/2-d/2)}{J+1}
 +\frac{c(5c/2-3/4)}{(J+1)^2}\right].
$$

For a four-letter ring this gives $(336-72d)t^3$, with
$t=\lambda/(16\pi^2)$. The [local swaps](../lean/math/BMNThreeFour.lean)
give $336t^3$. At any allowed positive mode, the
[cubic difference](../lean/math/BMNBetheOrders.lean) between $d=0$
and $d=1$, multiplied by $J$, tends to $n^6/2$. This agrees with the
opposite order of limits for the difference of the two scattering rules.

## Comparison with actual projected string levels

Allow any sequence of growing charges and growing numbers $L$ of
retained string pairs. For $0\le d\le1$, $n\ge1$ and $g>0$, the
[comparison theorem](../lean/math/BMNBetheMatch.lean) gives

$$
\begin{aligned}
&\text{There exist projected string eigenvalues }E_s
    \text{ with } J(E-E_s)\to0\\
&\hspace{30mm}\Longleftrightarrow\quad d=1\quad\text{and}\quad L^2/J\to0 .
\end{aligned}
$$

This combines the scattering calculation and the
[sharp cutoff test](BMNCutoff.md). Adjusting the number of modes
cannot compensate for an insufficient phase. The statement concerns
a family of two-body equations and one projected bosonic string
Hamiltonian. The [full correspondence](U23Roadmap.md) remains open.
