# An exact solution of the U32 system near empty anti-de Sitter space

U32 concerns the spherically symmetric Einstein equations with a real
massless scalar field in five-dimensional anti-de Sitter space, in the
compact radial coordinate $0\le x\le\pi/2$. The unknowns are the scalar
$\phi=\cos^4x\,\psi$, its rescaled velocity, and two metric functions
$A$ and $\delta$. Empty anti-de Sitter space is $\psi=0$, $A=1$,
$\delta=0$. The target `UnsolvedTargets.nonlinearAdSConcentration`
asks, for every order $k$ and every $\varepsilon>0$, for a smooth
solution whose data are $\varepsilon$-small in the derivatives up to
order $k$ and whose $A$ falls below $\varepsilon$ somewhere at a later
time. For $0<\varepsilon<1$ this is a form of the instability of
anti-de Sitter space conjectured by Bizoń and Rostworowski
([arXiv:1104.3702](https://arxiv.org/abs/1104.3702)). It is open.

For $\varepsilon>1$ the zero solution already meets the requirement.
For $\varepsilon=1$ it does not, because the vacuum has $A=1$
everywhere. Until now the library had no solution of this system other
than the vacuum. The
[theorem](../lean/math/AdSAnalyticEvolution.lean)
`exists_nontrivial_evolution` supplies one family:

> For every $k$ and every $\varepsilon>0$ there are a time $T>0$ and a
> solution on $[0,T]$ with $\varepsilon$-small data and $A(T,x)<1$ at
> some $0<x<\pi/2$.

Hence the statement of U32 holds for every $\varepsilon\ge1$
(`concentration_of_one_le`), and U32 is equivalent to its restriction
to $0<\varepsilon<1$ (`concentration_iff`). The open range is untouched.

## A variable in which both ends are ordinary points

In the coordinate $x$ the equations have $\sin x\cos x$ in the
denominators. With

$$y=\sin^2x,\qquad \phi=\cos^4x\,\Psi,\qquad
\text{velocity}=\cos^4x\,X,\qquad g=(1-y)\Psi_y-2\Psi,$$

$$e=(1-y)^3\big(4y\,g^2+(1-y)X^2\big),\qquad a=Ae^{-\delta},$$

the [system](../lean/math/AdSRegularSystem.lean) becomes

$$\Psi_t=aX,\qquad X_t=8ag+4y\,(ag)_y,\qquad \delta_y=-\tfrac12e,\qquad
y(1-y)A_y=(1+y)(1-A)-\tfrac12y(1-y)Ae,$$

with polynomial coefficients. The
[reduction](../lean/math/AdSRegularEvolution.lean) proves that a smooth
solution of this system on a box $|t|<\tau$, $|y|<r$ with $r>1$ gives a
solution of the target's equations for $0\le t\le T$ with
$T<\tau/2$, even in $x$, with $A=1$ at both ends and $\delta=0$ at
the centre. The target
asks for fields that are smooth on the whole plane, so the time
variable is first composed with a smooth map that is the identity near
$[0,T]$ and stays inside $(-\tau,\tau)$.

The constraints have explicit solutions. Put
$k=\tfrac12e^{-\delta}(1-y)\big(4yg^2+(1-y)X^2\big)$ and let $J_2$ be the
operator $y^n\mapsto y^n/(n+2)$. Then

$$\delta=-\tfrac12\int_0^ye,\qquad a=e^{-\delta}-(1-y)^2y\,J_2k,\qquad
A=a\,e^{\delta},\qquad 1-A=(1-y)^2\,y\,e^{\delta}J_2k .$$

## The solution as a power series

The data are the lowest linear mode with zero velocity: $\Psi=c$,
$X=0$ at $t=0$, for a real constant $c$. The linearized solution is
$\Psi=c\cos4t$.

The [formal solution](../lean/math/AdSSeriesSolution.lean) is a pair of
power series in $t$ and $y$. The coefficient of $t^{m+1}$ is $1/(m+1)$
times the coefficient of $t^m$ of the right-hand side, which involves
only lower powers of $t$. This is the recursion of Cauchy and
Kovalevskaya. The constraint formulas above are identities between
formal power series
([AdSSeriesSystem](../lean/math/AdSSeriesSystem.lean)), with $e^{\pm\delta}$
as formal exponentials. At the centre the series begins
$\Psi=c-8ct^2+\dots$, the start of $c\cos4t$.

## Convergence

Write a series as $\sum u_{mn}t^my^n$ and measure its coefficient of
$t^m$ by $\|u_m\|_\rho=\sum_n|u_{mn}|\rho^n$. Call the series tame with
constants $K$ and $B$ when

$$\|u_m\|_\rho\le\frac{B\,K^m}{(m+1)^2(4-\rho)^m}\qquad
\text{for all }m\text{ and }0<\rho<4 .$$

These are the weighted bounds of Nagumo, Nirenberg and Nishida
([DoubleSeriesTame](../lean/math/DoubleSeriesTame.lean)). Sums,
products, the two integral operators and the formal exponential keep
them, with explicit constants
([DoubleSeriesTameOps](../lean/math/DoubleSeriesTameOps.lean)). A
derivative in $y$ costs one factor $(m+1)/(4-\rho)$, and the factor
$1/(m+1)$ in the recursion pays for it
([DoubleSeriesTameStep](../lean/math/DoubleSeriesTameStep.lean)).

For $|c|\le1/400000$ an [induction](../lean/math/AdSConvergeStep.lean)
on the power of $t$ shows that $\Psi$, $\Psi_y$ and $X$ are tame with
$B=|c|$ and $K=60000$. The right-hand sides of the three evolution
equations are then bounded by $112|c|$, $64|c|$ and $14592|c|$ after the
loss of one derivative, and the step closes because
$4\cdot14592\le60000$. The metric series inherit bounds of order $c^2$
([AdSConvergeDerived](../lean/math/AdSConvergeDerived.lean)).
Taking $\rho=2$ gives
[convergence](../lean/math/AdSConvergeSolution.lean) for
$|t|<1/60000$ and $|y|<2$, together with

$$\big|[t^my^n]\,(1-A)\big|\le\frac1{400}\,30000^m\,2^{-n}.$$

The box reaches beyond the physical range $0\le y\le1$, so the centre
and the boundary of anti-de Sitter space are interior points. The
constants are far from optimal.

## From series to functions

Sums of convergent double power series can be added, multiplied and
differentiated term by term, and are smooth
([DoubleSeriesEvalCalculus](../lean/math/DoubleSeriesEvalCalculus.lean)).
So the sums satisfy the same polynomial identities as the series
([AdSAnalyticSolves](../lean/math/AdSAnalyticSolves.lean)). One step
is not algebraic: the sum of the formal exponential $e^{-\delta}$ must be
the exponential of the sum of $\delta$. Both solve the same linear
equation $2P_y=eP$ in $y$ with the same value at $y=0$, so they agree.

The bound on the coefficients of $1-A$ gives $A\ge99/100$ for
$0\le y\le1$, so $A>0$ and the data meet the target's requirement on
$A$. At $t=0$ the energy density is $e=16c^2y(1-y)^3$, and the
constraint says that $y(1-A)/(1-y)^2$ vanishes at $y=0$ and has
derivative $8c^2y^2(1-y)A$
([AdSRegularInitial](../lean/math/AdSRegularInitial.lean)). This is
positive for $0<y<1$ when $c\ne0$, so $A<1$ inside the interval. By
continuity in time the same holds at one point for a small $T>0$.

Every derivative of the data $\psi=c$ beyond the zeroth vanishes, and
the velocity is zero, so the data are $\varepsilon$-small in every
order $k$ once $|c|\le\varepsilon$.

## Scope

The result is local existence for one family of real-analytic
solutions with $|c|\le\min(\varepsilon,1/400000)$, on a short time
interval. The solutions stay within $1/100$ of the vacuum in $A$. The
conclusion $A(T,x)<1$ only says that they are not the vacuum.

Not proved: anything in the range $0<\varepsilon<1$; existence for
general smooth data; existence for long times; the resonant transfer of
energy to short wavelengths; formation of a horizon.

The [checks](../lean/checks/CheckAdSAnalyticEvolution.lean) restate the
three theorems outside every namespace, with the definitions of
`UnsolvedTargets` named from the root, and print the axiom
dependencies of the theorems and of the links they rest on.
