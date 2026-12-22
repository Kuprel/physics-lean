# What survives when the string can scatter?

Put one wave on a rotating string in each direction. The first
calculation compared the energy of this pair to two marked letters
on a ring. Now the wave number can change. If a pair starts at
$(n,-n)$, it can end at $(m,-m)$.

The reduced systems give the same first correction to the energy at
any fixed mode cutoff. The raw transition matrices differ. One
[unitary change of basis](../lean/math/BMNUnitaryMatch.lean) aligns the
first correction to the entire matrix, including transitions between
different modes. This gives a [bound on outcome probabilities](../lean/math/BMNDynamicsBorn.lean).
There is also an obstruction to taking the derivative of this map
with infinitely many modes.

## Which systems are compared?

Start with the [two-loop and curvature calculations](BMN.md), including
the physical inputs and the identification $g=\lambda/J^2$. Keep modes
$0,\ldots,M$ with $2M\le J$. The charge $J$ counts background letters.
Write $z=1/J$ and set $\omega_n=\sqrt{1+gn^2}$. Throughout the
comparison $g>0$. The following are distinct restrictions.

* **Particle side.** Use the planar one- and two-loop operator on a
  cyclic word with two identical marks. Compress to the first $M+1$
  normalized one-loop modes. Evolving the compressed matrix omits
  excursions to higher modes. The earlier [level estimate](../lean/math/BMNUnits.lean)
  for the full two-loop ring is a separate result.
* **String side.** Use one circular bosonic polarization at the center
  of AdS and the first two terms of the sphere Hamiltonian. Normal
  order the quartic interaction and project onto two bosons with zero
  total momentum. The mode $(0,0)$ consists of two identical zero
  modes. It is distinct from the vacuum.

These choices describe reduced Hamiltonians. A proof of full U23
would need independently constructed physical theories at finite rank
and a dictionary for all of the specified observables and sources.

## Computing the two matrices independently

The [finite packet](../lean/math/BMNModesFields.lean) has arbitrary
amplitudes and phases. A mode $i$ contributes a circle of radius
$a_i/\sqrt{\omega_i}$ and angle $i\sigma+\omega_i t+\phi_i$.
Substituting in the sphere constraints, Lean takes the derivative
of the spatially averaged energy at $z=0$. [Fourier integration](../lean/math/BMNModesSelection.lean)
retains the four-mode terms with $i+k=j+l$. Use the normalized
[symmetric tensor](../lean/math/BMNModesBasis.lean)

$$
|n\rangle=\frac{|n,-n\rangle+|-n,n\rangle}{s_n},
\qquad s_0=2,\qquad s_{n>0}=\sqrt2 .
$$

On a symmetric two-particle tensor $\psi$, removing modes $i,k$
gives $\sqrt2\,\psi(i,k)$. This is the [ordering convention](../lean/math/BMNModesQuantize.lean).
The resulting [matrix element](../lean/math/BMNModesAmplitude.lean) is

$$
S_{mn}=\frac{-2g(m^2+n^2+2gm^2n^2)}{\omega_m\omega_n s_m s_n}.
$$

The string Hamiltonian in the band is $H_s=D_s+zS$, where
$D_s=\operatorname{diag}(2\omega_n)$. All off-diagonal entries of
$S$ are negative. Its diagonal is $-2gn^2$.

On the ring write $\theta_n=\pi n/(J+1)$ and
$A_n=J^2\sin^2\theta_n/\pi^2$. The [normalized real modes](../lean/math/BMNUnitaryWave.lean)
are proportional to $\cos((2p+1)\theta_n)$, with positive value at
the first endpoint. At $m\ne n$ the [contact formula](../lean/math/BMNUnitaryContact.lean)
gives the exact compressed two-loop element

$$
(H_p)_{mn}=-\frac{g^2 A_m A_n\cos\theta_m\cos\theta_n}{J+1}.
$$

On the diagonal the same calculation recovers the two-loop polynomial
plus the unperturbed pair energy of two. In the [matrix limit](../lean/math/BMNUnitaryChain.lean),
$H_p=D_p+G/J+o(1/J)$ with

$$
(D_p)_{nn}=2+gn^2-g^2 n^4/4,\qquad
G_{nn}=-2gn^2,\qquad G_{mn}=-g^2m^2n^2\quad(m\ne n).
$$

## A change of basis and a probability bound

For example, at $g=1$ the raw coefficients for $0\to1$ are $G_{10}=0$
and $S_{10}=-1/2$. The [example](../lean/checks/CheckBMNModes.lean)
checks signs and zero-mode normalization. An energy comparison alone
would miss the difference.

The [real skew matrix](../lean/math/BMNUnitaryGenerator.lean) $X$ with
zero diagonal and entries

$$
X_{mn}=\frac{G_{mn}-S_{mn}}{2\omega_m-2\omega_n}\quad(m\ne n)
$$

solves $S+D_s X-X D_s=G$. The rotation $U(z)=\exp(zX)$ is exactly
orthogonal and its [complex extension](../lean/math/BMNDynamicsComplex.lean)
is unitary. Lean proves uniqueness of this generator among real skew
matrices satisfying the first-order alignment, for fixed phases and
$U(0)=I$. The rotation is constructed using both matrices.
The equality of their diagonal corrections is the independent test.
With distinct free energies a first-order rotation can compensate
any symmetric off-diagonal difference.

For fixed $M,g$ write $\Delta=D_s-D_p$ and
$r_J=\|U^\dagger H_s U-H_p-\Delta\|$ in the complex operator norm.
The [matrix comparison](../lean/math/BMNUnitaryMatch.lean) gives

$$
Jr_J\longrightarrow0,\qquad 0\le\Delta_{nn}\le g^3n^6/8 .
$$

In particular this does not predict a three-loop disagreement. The
particle operator stops at two loops. The bound need not be small
for $gM^2$ of order one or larger.

Prepare a unit vector $v$ on the ring and $Uv$ on the string. Evolve
them separately and compare in corresponding bases. Set
$x=U^\dagger e^{-itH_s}Uv$, $y=e^{-itH_p}v$ and use
$p_i=|x_i|^2$, $q_i=|y_i|^2$. No extra normalization is needed.
Both sums are one. The [real-time estimate](../lean/math/BMNDynamicsTime.lean)
and [total variation bound](../lean/math/BMNDynamicsBorn.lean) give

$$
\frac12\sum_i |p_i-q_i|\le\|x-y\|\le
|t|\left(\frac{g^3 M^6}{8}+r_J\right).
$$

This concerns measurements in the mapped bases of the compressed
systems. The identification of preparations and measurements
depends on $g$ and $J$. Its interpretation as a physical probe would
need an independent derivation.

## Why removing the cutoff needs care

At fixed $M$ every actual energy level approaching $2\omega_n$ obeys
the [same expansion](../lean/math/BMNModesBranches.lean) for $H_s$,

$$
E_n(z)=2\omega_n-2zgn^2+z^2 B_n(M)+o(z^2),\qquad
B_n(M)=\sum_{0\le m\le M,\ m\ne n}
\frac{S_{mn}^2}{2\omega_n-2\omega_m}.
$$

Lean also supplies an [explicit bound](../lean/math/BMNModesSecond.lean)
with cubic and quartic terms for a nearby eigenvalue. For fixed $g,n$
the first state correction has coefficients
$S_{mn}/(2\omega_n-2\omega_m)$ at $m\ne n$. They approach

$$
c_n=\frac{1+2gn^2}{\sqrt2\,s_n\,\omega_n}>0 .
$$

Consequently the [squared norm](../lean/math/BMNModesGrowth.lean)
divided by $M+1$ tends to $c_n^2$. The
[second-order scattering term](../lean/math/BMNModesIteration.lean)
obeys $B_n(M)/(M+1)^2\to-\sqrt g\,c_n^2$. At $g=n=1$ the limit is
$-9/8$. If other terms make the sum finite, they must contribute
$+\sqrt g\,c_n^2$ at that scale. The calculation omits direct
terms of order $z^2$ in the Hamiltonian and states outside this sector.
It gives no divergence claim for full type IIB theory.

The [map itself](../lean/math/BMNUnitaryTail.lean) faces a related
problem. In the zero column $X_{m0}$ tends to $c_0$. For $n>0$,
$X_{mn}/m\to-g^2n^2/(2\sqrt g)$. Even allowing arbitrary complex
diagonal phases, the linearized equations in these fixed bases admit
no square-summable column. In particular one cannot take the finite
rotation's derivative mode by mode and obtain a derivative on a
basis vector in the infinite Hilbert space. The high modes also
exceed the range in which the two-loop approximation is accurate.

The order of limits is essential. The level expansion takes $z\to0$
first at fixed $M$. Its coefficients then have the stated behavior
as $M$ grows. The [joint limit](BMNCutoff.md) determines exactly
when the same first energy correction survives as both grow.
