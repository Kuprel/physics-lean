# What the Wilson energy rate implies for physical states

Fix one perturbatively matched refinement. Write $Y(t)$ for the
Wilson energy pair minus its limiting plateau, and $m$ for its
exponential decay rate as in [the energy measure](WilsonEnergyMeasure.md).
The Wilson pair averages all vacuum sectors. The physical Hamiltonian
acts in the selected sector.

## From the average to the selected sector

Every state $T_{44}(f)\Omega$ has zero spectral weight in $(0,m)$
for every complex Schwartz test $f$. This conclusion allows a vacuum
component. It also allows $m=0$, in which case the interval is empty.
See [the energy-density exclusion](../lean/checks/CheckGapStressEnergy.lean).

To see how the sector is selected, take the energy pair $C_i$ on
the time axis in phase $i$. Consider the sequence

$$
D_i(n)= e^{m(n+1)}\big(C_i(n+1)-C_i(n+2)\big).
$$

At each finite smearing this is an integral of positive multiples of
geometric sequences. Thus it is nonnegative and convex in $n$. These
inequalities persist when the smearings shrink to points. Its average
over phases is bounded by $e^m Y(1)$. If any increment were positive
in a single phase, continuity and full support would make its positive
part have positive integral. Convexity would force at least linear
growth of the phase average. Hence each sequence is decreasing in
the weak sense, including the one for the selected phase.

For a real smearing $f$ the energy difference at two positive times
is a positive quadratic form. Its diagonal has the same value at
every point by translation invariance. Bounding the symmetric kernel
by that diagonal gives the same estimate on successive differences
with an extra factor $(\int |f|)^2$. Any positive energy weight
strictly below $m$ would make the scaled differences unbounded.
Linearity of the spectral projection extends the result to complex
tests. The key checks are [the phase argument](../lean/checks/CheckGapPhaseTransfer.lean)
and [the smeared inequality](../lean/checks/CheckGapStressTest.lean).

## A finite time average

Let $u(s)=e^{isH}u(0)$ have spectral weight only at $E>a>0$. For
$R\ge 0$ form the vector

$$
A=\int_0^{2\pi} e^{aR\cos x}\, u(R\sin x)\,dx .
$$

Every sampled time lies in $[-R,R]$. At a fixed energy $E$ shift
the contour by $iy$ with $E\sinh y=a\cosh y$. The vertical edges
cancel by periodicity and the shifted integrand has absolute value
one. Integrating the squared Fourier amplitude against the energy
measure gives $\|A\|\le 2\pi\|u(0)\|$.

Write $Z$ for the integral of the weight alone. For each $b<a$,
$Z\ge c_b e^{bR}$ with $c_b>0$ independent of $R$, by restricting
to a short interval near zero. If a scalar $z$ equals
$\langle u(s),v\rangle-\langle w,u(s)\rangle$ on the whole time
interval, averaging gives

$$
Z |z|\le 2\pi\|u(0)\|(\|v\|+\|w\|).
$$

The [contour shift](../lean/math/ChargeContour.lean),
[normalization](../lean/math/ChargeAverage.lean),
[vector norm](../lean/math/ChargeFilter.lean) and
[matrix estimate](../lean/math/ChargeEstimate.lean) are independent
of the Wilson model.

## Applying the charge to local observables

For a compactly smeared field word $A$ choose $d>0$ so every
test is supported where $|x_4|+|x_j|<d$ for each spatial index $j$.
The [generator identity](../lean/checks/CheckGapGenerator.lean)
specializes the public stress axiom to the identity Lorentz path
and unit time translation. The field label stays fixed. The test
changes by $-\partial_4 f$.

Fix a real smooth time test of integral one, supported within one
unit of the origin. Translate it to any $s$ with $|s|\le R$. In
each spatial coordinate use $h(x+n)-h(x-n)$ where $h$ is zero
on the negative half-line and one from one onwards. The product
equals one inside the ball of radius $n-1$. It is exactly the
sum of $(2n)^3$ translates of a fixed tile. For
$n\ge R+6d+4$ the stress integral, centered by its vacuum
expectation, is a symmetric operator $Q_s$ on the common domain.
The [local support](../lean/checks/CheckGapLocal.lean) ensures
that $i[Q_s,A]$ implements the time derivative on the word.
The [cost estimate](../lean/checks/CheckGapCost.lean) gives
$\|Q_0\Omega\|\le 2(2n)^3 C$ with a fixed finite $C$.

For the [word derivative](../lean/checks/CheckGapWord.lean), move
the first field to the left as an adjoint. Differentiate that one
field strongly on the fixed test vector, and use the weak derivative
of the shorter word on the right. The commutator product rule
finishes the induction. This uses the continuity of the fields
on the common domain with respect to Schwartz tests.

Consider the real-time autocorrelation
$G(z)=\langle A\Omega,U(z) A\Omega\rangle$.
When $|z_1|-|z_4|\ge n+R+3+d$, locality makes $Q_s$ commute with
$B=U(-z)AU(z)$ for every sampled time. Consequently the derivative
of $G$ in the time direction, divided by $i$, equals
\[
 \langle Q_s\Omega,B^*A\Omega\rangle-
 \langle A^*B\Omega,Q_s\Omega\rangle .
\]
The two mixed vectors have norms bounded uniformly in $z$.
For instance $\|A^*B\Omega\|^2=\langle B^*B\Omega,AA^*\Omega\rangle$
by commuting the separated fields. The vacuum subtraction removes
the zero-energy component of $Q_s\Omega$, so the preceding time
average applies.

Take $n=\lceil R+6d+4\rceil$. For any $0<b<m$, all sufficiently
large $R$ and all $z$ with $|z_1|-|z_4|\ge 2R+7d+8$, the
[time derivative](../lean/checks/CheckGapSpeed.lean) has norm
at most $e^{-bR}$. A slightly larger rate in the average absorbs
the cubic cost.

## Moving to a boosted frame

For $z=r(\cosh s,0,0,\sinh s)$ and fixed real time increment $t$,
the [uniform bound](../lean/checks/CheckGapDirectional.lean) gives
\[
 |G(z+t e_4)-G(z)|\le e^{-\gamma r}
 \qquad (0<\gamma<m/2)
\]
for all sufficiently large $r$, uniformly over any compact interval
of $s$. Near a given boost parameter use two distinct nearby frames.
The original time increment is a linear combination of the two
time directions. In each frame the spatial separation minus the
time displacement is at least $kr$ up to a fixed additive cost,
with $k<1$ as close to one as needed. The transformed words still
have compact test supports. Apply the mean value theorem to the
two increments, then use compactness to cover the interval of $s$.

## From the strip to all physical states

Let $\lambda$ be the joint energy and momentum measure of $A\Omega$.
For real $\tau$ and $r>0$ form

$$
F_r(w)=\int e^{ir(p_1\cosh w+E\sinh w)}(1-\cos(\tau E))\,d\lambda(p).
$$

The cone bound $E\ge |p_1|$ gives a continuous function on the
closed strip $0\le\operatorname{Im}w\le\pi$, holomorphic inside,
bounded by twice the total measure. On the real edge this is the
average of the two differences with shifts $\tau$ and $-\tau$.
The upper edge is its complex conjugate. See the
[boundary identity](../lean/checks/CheckGapSignal.lean) and the
[strip estimates](../lean/math/ChargeStrip.lean).

On $|\operatorname{Re}w|\le K$ multiply by

$$
\exp\!\left(\gamma r\big(1-w(w-i\pi)/K^2\big)\right).
$$

The real part of the expression in parentheses is at most one
on the horizontal edges and at most zero on the vertical edges.
The maximum modulus principle at $i\pi/2$ gives
$|F_r(i\pi/2)|=O(e^{-br})$ for every $b<m/2$, by choosing
$b<\gamma<m/2$ and then taking $K$ large enough that
$\gamma(1-\pi^2/(4K^2))>b$.

At that midpoint the integrand is $e^{-rE}(1-\cos(\tau E))$.
If there were positive weight in $(0,a)$ for $0<a<b$, setting
$\tau=\pi/a$ would give a lower bound $c e^{-ra}$ for some
$c>0$, which is impossible. Taking all such $a,b$ and using
density of the span of compact words proves

$$
\operatorname{spec}(H)\cap(0,m/2)=\varnothing.
$$

The [rectangle](../lean/physics/ChargeRectangle.lean),
[exclusion](../lean/physics/ChargeExclusion.lean) and
[transfer](../lean/checks/CheckGapTransfer.lean) proofs leave open
whether $m>0$. The [wall applications](../lean/checks/CheckGapWall.lean)
give the resulting spectral intervals for four forms of a positive
detector signal.

## What would suffice from the heavy theories

The [narrow probe criterion](../lean/checks/CheckGapSampling.lean)
allows testing just the selected vacuum. For a shrinking sequence
of normalized smooth real probes at the origin, call the smeared
$T_{44}$ readings $F_i(t)$. At fixed $\delta>0$ form

$$
e^{\delta(n+1)}(F_i(n+1)-F_i(n+2)).
$$

For arbitrarily large $i$, a bound on this expression for arbitrarily
large $n$ forces the sequence to be nonincreasing in $n$, by
convexity. Pass that inequality to the point limit at each fixed
$n$. The diagonal bound then covers every smeared energy-density
state. The converse holds for every $i$ by the spectral representation.

In the [adjoint application](../lean/checks/CheckGapHeavy.lean),
suppose U29 holds and the selected probe differences are limits of
the real differences of the heavy connected autocorrelations.
One fixed heavy observable for each $i$ must work for arbitrarily
late $n$. Its bound $C_i e^{-\delta t}$ supplies the constant
$2 C_i$ above. The common exponent thus excludes $(0,\delta/2)$
in the same pure theory. Any disconnected constants cancel.
This argument still requires the massive family, the uniform decay
in matter mass and the identification of the specified observables.

## Three consecutive readings in one vacuum

Consider just the **selected** vacuum and set
\[
 C(t)=\operatorname{Re}\langle T_{44}(0) T_{44}(t e_4)\rangle,\quad
 d_n=C(n+1)-C(n+2),\quad a_n=\log(d_n/d_{n+1}).
\]
The [selected-field proof](../lean/checks/CheckGapSelected.lean)
gives $d_n>0$ and $a_n$ nonincreasing. Write $s$ for its limit and
$\Delta$ for the infimum of positive physical energies. Then
\[
 \max\{m,\Delta\}\le s\le 2\Delta.
\]

For any $b$, the sequence $e^{b(n+1)}d_n$ is convex. If its
increments are nonpositive at arbitrarily large indices, they are
nonpositive everywhere. This is equivalent to absence of $(0,b)$
in every energy-density state, by shrinking the probes in one
direction and using the diagonal bound in the other. At $b=0$
the drops are nonincreasing. If any vanished they would vanish
eventually, and every $b$ would qualify. The charge theorem would
then contradict the existence of a positive energy. This proves the
strict sign. Convexity applied at $b=a_{n+1}$ gives $a_n\ge a_{n+1}$.
See [the ratio argument](../lean/math/ChargeRatios.lean).

Consequently [U18 is equivalent](../lean/checks/CheckGapThree.lean)
to finding one matched refinement per group and an integer $k>0$
such that, for arbitrarily large $n$,
\[
   k d_{n+1}\le (k-1)d_n .
\]
The integer can vary with the group. There is no need to estimate the
disconnected constant. The inequality at finitely many times gives
no positive lower bound on $s$.

## Phase dependence

For the **averaged** Wilson correlation the logarithmic ratio of
the drops decreases to exactly $m$. The [proof](../lean/checks/CheckGapMixture.lean)
uses the limits at both ends of the comparison. If the drops have
successive ratios at most $q=e^{-b}$, then
$C(n+2)-qC(n+1)$ increases to $(1-q)C(\infty)$. This gives the
same ratio bound on $C(n+1)-C(\infty)$, so $b\le m$.
The converse follows from the bound on the scaled drops.

A bound $b\le m$ is equivalent to the drop inequality at all
integer times in **every** phase. If there is just one phase,
$m=s$. By the [trace comparison](../lean/checks/CheckTraceWardEdge.lean)
a trace particle at the physical threshold forces $s=\Delta$.
Thus in the one-phase case it would require $m=s=\Delta$.

For an arbitrary phase space, let $H_i$ be the Hamiltonian in phase $i$.
There is an [exact test](../lean/checks/CheckSectorTransfer.lean)
for the positivity needed by the wall problem.

\[
  m>0 \quad\Longleftrightarrow\quad
  \exists a>0\quad\forall i\quad
          \operatorname{spec}H_i\cap(0,a)=\varnothing .
\]

In fact $a=m/2$ works when $m>0$. Every $a>m$ fails in at least
one phase. The gap may depend on the group and matched model.
Uniformity here is only over the phases of that model.

To prove this, [select any character](../lean/checks/CheckSectorChoice.lean)
and use the Hilbert space and analytic continuation supplied for it.
For a Hermitian field, the one-point function tested against every
real compactly supported smooth function is real. This identifies the
real mean needed to [recenter the stress trace](../lean/checks/CheckSectorFamily.lean)
when the character changes. The charge theorem now applies separately
in each phase. No division by the probability of an individual phase
is needed, and no assertion is made that the newly selected phase
itself meets every perturbative matching condition.

In fact each phase has its own finite rate $s_i$ for the energy
density, even when the phase has zero probability. The leading
short-distance singularity is the same in every phase and excludes
a constant correlation. The [rate formula](../lean/checks/CheckSectorRates.lean)
gives $m=\inf_i s_i$. Each $s_i$ is the decreasing limit of
continuous functions of the character, so the sets where $s_i<a$
are open. Such a set has positive probability whenever $a>m$.
This explains why a uniform gap requires more than pointwise
positivity of the individual rates.
