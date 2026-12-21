# Why the four Wilson loops in U27 are positive

Write \(W(r,t)\) for the mean normalized real trace of a rectangle
of \(r\) by \(t\) links. Fix a matched Wilson run in the public
interface and a spatial axis. For every \(0<\epsilon<1\), once the
mesh is sufficiently fine,

\[
 W(r,t)\ge W(1,1)^{rt}\ge (1-\epsilon)^{rt}>0
 \qquad(0\le r,t<L).
\]

Here \(L\) is the number of sites in each direction. One cutoff
threshold works for all physical periods in the run. This applies
in particular to the defining representation for SU(3). The result
is conditional only on having a matched run of the specified kind.

## The one-square estimate

Let \(E\) be the sum of the elementary face costs \(1-\chi\), where
\(\chi\) is the normalized real trace. Relative to product Haar
probability the density is \(e^{-\beta E}/Z\). Jensen's inequality
gives \(\beta\,\mathbb E_\beta E\le-\log Z\). Choose a neighborhood
of the identity of Haar probability \(p>0\) such that four links
in it have face cost at most \(\delta\). For \(M\) sites there are
\(4M\) links and \(6M\) faces. Restricting the integral for \(Z\)
to those links gives

\[
 \frac{\mathbb E_\beta E}{M}
 \le 6\delta-\frac{4\log p}{\beta}\qquad(\beta>0).
\]

All face costs are nonnegative. For any one orientation, translation
invariance bounds the expected face cost by this same expression.
Take \(\delta\) small first, then \(\beta\) large. Matching makes
\(\beta\) grow uniformly over the periods. This part also works for
unmatched boxes at sufficiently large positive coupling.

## Both reflection cuts

At fixed width \(r\), take a path that rises \(a\) links, goes
across \(r\) links and descends \(a\) links. Pair it with the
reflection of a path of height \(b\). Reflection through sites gives
a rectangle of height \(a+b\). A cut through links gives height
\(a+b+1\). The two comparisons are needed to control consecutive
integer sizes.

For the link cut on a torus of size \(L=2H\ge4\), the time links
starting on rows \(H-1\) and \(L-1\) can be set to the identity
inside gauge-invariant integrals. A gauge change absorbs the original
values into other links, whose product Haar law is unchanged. Keep
one half of a configuration \(U\) and the reflected half of an
independent \(V\). The density before division by \(Z\) factors as

\[
 B(U)B(V)\exp(\beta K(U,V)).
\]

Here \(K\) is the sum of crossing traces \(\chi(U_e V_e^{-1})\).
Each is a sum of products of matching real or imaginary matrix
entries with a positive common coefficient. Products of such kernels
retain this property. Expanding the exponential for \(\beta\ge0\)
gives a nonnegative quadratic form. The site cut uses the conditional
independence of the two sides given the wall links.

Summing the scalar inequalities over matrix entries and using two
path heights gives

\[
 W(r,t+1)^2\le W(r,t)W(r,t+2),\qquad t+2<L.
\]

Interchanging the axes gives the other direction. Start with
\(W(0,1)=1\) and \(W(1,1)>0\). Induction gives
\(W(r,1)\ge W(1,1)^r>0\). Repeat at fixed \(r\) using \(W(r,0)=1\).

## What this settles

The proof uses the Wilson law at each cutoff. For fixed physical
lengths \(R,T\) and sufficiently large periods, all four means in
the force ratio are positive at sufficiently fine cutoff. This also
holds for every cell in the next unit square. Since \(rt\) grows
like the square of the number of links per physical unit, the bound
can tend to zero. It supplies no positive physical string tension.
The ordered limits and the \(\pi/12\) prediction remain open.

The Lean entry points are `WilsonPublicCheck.Creutz.all_sizes`,
`full_square`, `four_corners` and `static_iff` in
[`CheckLoopPositive.lean`](../lean/checks/CheckLoopPositive.lean).
The import chain includes the path construction, both cuts and the
one-square estimate. The public interface supplies the matching
hypotheses. This proof does not construct a matched SU(3) run.

## Comparing one link with a larger change in size

[CheckLoopScaleWilson](../lean/checks/CheckLoopScaleWilson.lean) gives
a quantitative comparison. Set \(f=\log W\), \(x=dR\), \(y=dT\).
Pick positive integers \(h,r\) with the whole window
\([x-6h,x+6h]\times[y-6rh,y+6rh]\) at nonnegative lengths below
the period. Here \(r\) is the aspect ratio of the window.

For each opposite pair of corners \(P,Q\) of this window suppose

\[
  f(P)+f(Q)-2f(x,y)\le 2B,\qquad B\ge0.
\]

For \(0\le k\le h\), take the four points with horizontal coordinates
\(x-k,x+k+1\) and vertical coordinates \(y-rk,y+rk+1\).
Write \(C_k\) for the sum of the log values on the lower right
and upper left, minus the sum on the other two corners. Then

\[
  \left|\frac{d^2 C_k}{(2k+1)(2rk+1)}-d^2 C_0\right|
  \le 48 e^{28B}\frac{d^2}{rh^2}\frac{k}{h}.
\]

The second term on the left is exactly the microscopic force.
Both hypotheses and both readings are unchanged by adding any
affine function of the side lengths to \(f\). For the matched-run
application the cutoff must be fine enough for the positivity result.

### Where the estimate comes from

* Test the reflection form on three consecutive path heights with
  coefficients \((1,-2,1)\). This proves nonnegativity of fourth
  differences of the loop values, including after multiplication by
  an exponential of an affine function. Third differences are therefore
  monotone. A third difference with step \(h\) sums \(h^3\) unit third
  differences. The macroscopic differences to the left and right
  bound a unit difference in the interior.
* Choose the additive affine correction so the center log value is
  zero and opposite corners agree. Separate convexity gives an upper
  bound \(B\) and a lower bound \(-7B\) throughout the window.
* On a row, subtract the supporting line through the middle two sites
  of four consecutive sites. This leaves the third log difference
  unchanged. The two middle exponentials are one and the others
  are at least one. The logarithm contracts differences on that
  interval. The resulting third log difference has magnitude at most
  \(8e^{28B}/h^3\) in the inner window. On a column replace \(h\)
  by \(rh\).
* Increase \(k\) one unit at a time. First move each vertical
  endpoint out by \(r\) sites, then each horizontal endpoint by one.
  The change of a centered secant slope costs at most twice the new
  radius times the third-difference bound per site moved. Dividing
  by the other side length gives the linear error above.

In particular set \(k=\lfloor h/j\rfloor\). If the opposite-corner
bounds hold uniformly and \(d^2/(rh^2)\le A\), the error is at most
\(48e^{28B} A/j\). Convergence at each fixed sufficiently large
\(j\) implies convergence of the microscopic force by completeness.
The same estimate identifies its limit as the large-\(j\) limit of
the coarse readings. The estimate does not provide \(A,B\) or prove
that any fixed-scale reading converges.

## Order of the limits

[LoopProbeSizes](../lean/math/LoopProbeSizes.lean) checks the factors
for the two odd side lengths. When \(h\to\infty\) and
\(d^2/(rh^2)\to A\), convergence of the unscaled \(C_k\) to \(c_j\)
at fixed \(j>0\) gives the coarse value \(A c_j/(2/j)^2\).
No differentiability or convergence rate for these data is assumed.

[LoopOrdered](../lean/math/LoopOrdered.lean) applies the value test
three times. For each sufficiently late time, test the cutoff at each
sufficiently large period. Then test the nested period and cutoff
filter. Finally test the nested time, period and cutoff filter.
The proof uses the inner limits to obtain the outer ones. A single
diagonal sequence of boxes would give less information.

[CheckLoopStatic](../lean/checks/CheckLoopStatic.lean) specializes
this to the matched Wilson measure. To conclude U27 for SU(3) one
still needs a run of that group and the stated estimates. In one
sufficient form, the limiting coarse values at each radius must tend
to \(F(R)\) as \(j\to\infty\), and the slopes \(F(R)\) must support
a potential \(V(R)=\sigma R+b-\pi/(12R)+o(1/R)\) for large integers
\(R\) with \(\sigma>0\). The existing force theorem then gives the
two requested long-distance limits.

## Rational sizes suffice for both inner limits

[CheckLoopRational](../lean/checks/CheckLoopRational.lean) gives a
countable test that implies both inner limits of the microscopic
force for any positive integer radius and all sufficiently late
times. Let \(G_{v,n}(i,j)\) be the logarithm of the actual loop
mean after addition of a constant and one linear term in each link
length. The three coefficients may vary with period and cutoff.
They must be shared by all rectangles at that period and cutoff.
The four-corner difference cancels all three terms.

The hypothesis [RationalLimits](../lean/math/LoopCharts.lean) tests
\(i=\lfloor dx\rfloor,\ j=\lfloor dy\rfloor\) at positive rational
lengths. For every integer bound \(K\), at every sufficiently large
period the cutoff limits must exist throughout the rational square
\(0<x,y<K\). For each rational pair the iterated limit must also
exist as the period grows.

The log means are separately convex. Two rational points to the left
and two to the right bound every interior slope in one dimension.
[LoopInterpolate](../lean/math/LoopInterpolate.lean) applies these
bounds successively to the two dimensions. Hence the rational limits
give the same answer for every rounding to nearby lattice sizes,
even when the target lengths are irrational. This covers all the
larger rectangles in the comparison above. [LoopPhysical](../lean/math/LoopPhysical.lean)
keeps the order of limits and identifies the infinite-volume
function on the whole positive quadrant. Existence of the rational
limits for a matched Wilson family remains a physical input.

## Reading the force from the potential

Write \(G(x,t)\) for the resulting infinite-volume log mean. It is
[convex in each length separately](../lean/math/LoopConvexity.lean).
The implication [static_of_energy](../lean/checks/CheckLoopThermal.lean)
uses three further conditions.

* For every \(x>0\), let \(G(x,t)/t\to-V(x)\) as \(t\to\infty\).
* Let \(V\) have a derivative at the chosen positive integer \(R\).
* For \(q=\lfloor T/12\rfloor\), assume an eventual upper bound on
  \(G(R,T-6q)+G(R,T+6q)-2G(R,T)\). It can depend on \(R\).

Then the three ordered limits in U27 exist at \(R\) and give
\(V'(R)\). The proof works without a differentiability assumption
on the finite-time log means. By convexity each small spatial secant
of \(G(\cdot,t)/t\) lies between two fixed secants on either side.
Take the limit, then shrink the two fixed intervals. This also works
when the small interval varies with time. Thus for fixed \(a,b\)
with \(|b|\le6\),

\[
 G(R+a/q,T+bq)-G(R,T+bq)\ \longrightarrow\ -a(12+b)V'(R).
\]

The reference row cancels in the four-corner difference at displacements
\(a,b=\pm1/j\). The limit is \((2/j)^2 V'(R)\). For the larger
opposite corners at offsets of magnitude 6, the reference row
contributes just the bounded three-time expression above.
[LoopLateProbes](../lean/math/LoopLateProbes.lean) therefore applies
the force estimate with fixed area at each resolution. The error
tends to zero as \(j\) increases.

Finally \(-V\) is convex as a pointwise limit. Its tangents imply
the supporting inequalities for the potential at integer radii.
With the three hypotheses at all positive integer radii and the
positive-tension string expansion above, `force_of_energy` proves
both force limits. The expansion and the hypotheses about loop
values still have to come from the gauge measure.

## A choice of subtraction and a test at doubling times

[LoopReference](../lean/math/LoopReference.lean) fixes the three
subtractions using only the original mean loops. On each lattice
subtract the affine plane through the log means at \((d,d),(2d,d)\)
and \((d,2d)\). Whenever the rational test can be met by a common
affine adjustment, this choice meets it too. Early boxes in which
a reference length exceeds the period do not affect the limits.

For each positive rational radius \(x\), write \(g(t)=G(x,t)\). An
eventual upper bound on just the numbers
\[
  2g(t) + g(4t)-3g(2t),\qquad t=2^n,
\]
suffices to obtain the potential at **all** positive real radii
and the three-time bound at every positive integer. The measured
combination is unchanged by any constant or linear subtraction.
At each radius, enlarge the bound to a nonnegative \(C\) to include
the finitely many early terms. Let \(a_n=(g(2t)-g(t))/t\).
The measured combination is \(2t(a_{n+1}-a_n)\). Convexity gives
\(a_{n+1}\ge a_n\), while \(a_n+C/t\) decreases. Thus
\[
  -a_n-C/2^n \le V(x) \le -a_n.
\]
[LoopRateLimit](../lean/math/LoopRateLimit.lean) proves that the
supremum of these slopes is the full limit of \(g(t)/t\). Bounding
a row by two neighboring rational rows gives a finite supremum at
every intermediate radius. For a general late integer \(T\), use
\(2^n\le T/4<2^{n+1}\). The slopes near \(T\) lie within the same
bracket, so the earlier three-time defect is at most \(4C\).

[CheckLoopDyadicForce](../lean/checks/CheckLoopDyadicForce.lean)
applies this test to the matched Wilson law. The remaining tasks are
to prove the rational convergence and ratio bounds, differentiability
of this potential at the integers and its long-distance expansion
with positive tension. A finite list of rectangles cannot certify
those properties.

## A free string meets the target

The U27 predicate is not vacuous. A
[free Gaussian string](../lean/math/GaussianString.lean) satisfies it,
with the order of limits as stated. This model contains no gauge field,
and it says nothing about SU(3).

At lattice spacing \(1/d\), with \(d=k+1\), a string of \(r\) links
between fixed ends has two transverse components and normal modes of
frequency \(\omega_j=2\sin(\pi j/(2r))\), \(1\le j\le r-1\). Time is
continuous and runs over \(t\) lattice units. The world sheet is held
at zero on the boundary of the rectangle, so each mode contributes the
oscillator kernel at zero displacement. The amplitude is
\[
 W(r,t)=e^{-\sigma_0 rt}\prod_{j=1}^{r-1}
 \frac{\omega_j}{2\sinh(t\,\omega_j)},\qquad
 \sigma_0=\frac{\sigma}{d^2}-\frac4\pi .
\]
All excited states are kept. The counterterm \(-4/\pi\) cancels the
linear divergence of the zero-point energy, which is exactly
\(\sum_j\omega_j=\cot(\pi/(4r))-1\)
([GaussianStringCot](../lean/math/GaussianStringCot.lean)).

At a fixed time extent \(T\), removing the cutoff gives the force
\(\sigma+\pi/(12R^2)+\Theta(R,T)\). The excited-state part
\(\Theta(R,T)\) is strictly positive and has a finite continuum limit
([GaussianStringThermal](../lean/math/GaussianStringThermal.lean)).
The mean value theorem writes each mode's mixed difference through
one kernel. Jordan's inequality gives a bound of order
\(j\,e^{-(T/R)j}\), uniform in \(d\), and Tannery's theorem passes to
the limit. A second application of dominated convergence shows that
\(\Theta(R,T)\to0\) as \(T\to\infty\). For every real \(\sigma\) and
integer \(R\ge1\), the model's static force is therefore exactly
\(\sigma+\pi/(12R^2)\), and no other value satisfies the definition.
For \(\sigma>0\) this gives
`confiningStringForce (fun _ : Unit => gaussianLoops σ)`.
The coefficient \(\pi/12=\pi(D-2)/24\) with \(D-2=2\) is the
Lüscher term (Lüscher, Symanzik and Weisz 1980; Lüscher 1981).

The amplitudes do not depend on the volume index, so that limit is
trivial here. The
[checks](../lean/checks/CheckGaussianString.lean) restate the main
results and print the axiom dependencies.
