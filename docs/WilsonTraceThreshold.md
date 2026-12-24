# U26 in the selected vacuum

Let \(F(t)\) be the real part of the two-point function of the
vacuum-subtracted stress trace at Euclidean times \(-t/2,t/2\).
The physical Hamiltonian \(H\) is the generator in that same vacuum.
For **every matched Wilson refinement**, [CheckTraceAxis](../lean/checks/CheckTraceAxis.lean)
proves
\[
 F(t)\ge0\quad(t>0), \qquad \lim_{t\to\infty}F(t)=0.
\]
If \(\operatorname{spec}(H)\cap(0,m)=\varnothing\), then
\[
 0\le F(t)\le e^{-m(t-r)}F(r)\qquad (t\ge r>0).
\]
Taking \(m=0\) gives monotonicity. No invariant-mass formula is
needed for these facts.

## From the vacuum vector to two distinct Euclidean points

For a Schwartz function \(f\) let \(\nu_f\) be the physical energy
distribution of the vector created by the centered stress trace smeared
with \(f\). Centering and uniqueness of the ground state give
\(\nu_f((-\infty,0])=0\). [CheckTraceVector](../lean/checks/CheckTraceVector.lean)
identifies its characteristic function with the boundary expectation
after translating the right test by real time. The tested analytic
function and the Fourier–Laplace transform agree throughout the upper
half-plane by [HalfPlaneLaplace](../lean/math/HalfPlaneLaplace.lean).
In particular, the smeared reading at height \(t>0\) is
\[
  S_f(t)=\int e^{-tE}\,d\nu_f(E).
\]
[CheckTraceHeat](../lean/checks/CheckTraceHeat.lean) proves this formula.
The spectral bound follows immediately for these tests.

The common displacement of both tests cancels by unitarity and vacuum
invariance. [CheckTraceRecenter](../lean/checks/CheckTraceRecenter.lean)
extends that fact to common changes of the imaginary heights.
[CheckTraceCoordinates](../lean/checks/CheckTraceCoordinates.lean)
tracks the exact joint volume. Shrinking normalized test functions
then gives the centered pair in the public specification.

The decay limit needs extra care because the energy distributions
may grow in total mass as the probes shrink. Write \(f_n\) for
normalized bumps at the origin. The mixed pairings at time one tend
to \(F(1)\) as **both** indices go to infinity independently, by
[TraceSmearing](../lean/math/TraceSmearing.lean). Thus \(S_{f_n-f_N}(1)\)
is uniformly small for all sufficiently large \(n,N\). Positivity
and the parallelogram law give
\[
 S_{f_n}(t)\le 2 S_{f_N}(t)+2 S_{f_n-f_N}(1)\qquad (t\ge1).
\]
Send \(n\) to infinity first and hold \(N\) fixed while sending
\(t\) to infinity. [TraceCluster](../lean/math/TraceCluster.lean)
then gives clustering at a point with no assumed gap.

## Consequences for invariant mass

[CheckTraceMass](../lean/checks/CheckTraceMass.lean) constructs the
unique nonnegative measure \(\rho\) on \([0,\infty)\) representing
the trace at every positive separation via
\[
 F(t)=\int K_x(t)\,d\rho(x),\qquad
 K_x(t)=\int_x^\infty\sqrt{E^2-x^2}\,e^{-tE}\,dE.
\]
Finiteness for every \(t>0\) is part of [MassUV.Law](../lean/math/MassReader.lean).
The integer samples satisfy [MassProfile.Represents](../lean/math/MassPoint.lean).
For \(m>0\) with \(\operatorname{spec}(H)\cap(0,m)=\varnothing\),
[CheckTraceThreshold](../lean/checks/CheckTraceThreshold.lean) proves
\[
 \rho((-\infty,m))=0,\qquad
 \lim_{n\to\infty}\frac{F(n+1)}{K_m(n+1)}=\rho(\{m\}).
\]
Indeed for every \(w<m\), the factor \(e^{wt}t^{3/2}\) still leaves
exponential decay. The [lower-edge estimate](../lean/math/MassEnergyEdge.lean)
excludes mass below \(w\). Let \(w\) increase to \(m\) and apply the
[residue theorem](../lean/math/MassRatio.lean).

If \(\rho(\{m\})>0\), then \(m\in\operatorname{spec}(H)\).
Otherwise the closed spectrum would admit a strictly larger open gap,
contradicting the atom. This does not assert a normalizable energy
eigenvector at rest. U26 requires isolation in **invariant mass**,
and positive weight at the first energy still has to be established.

## A positive energy measure at a point

[CheckTraceRotations](../lean/checks/CheckTraceRotations.lean) contracts
the two tensor indices by orthogonality. The vacuum subtraction is
expanded using the identity insertion before rotating the tensor.
[CheckTraceRadial](../lean/checks/CheckTraceRadial.lean) sends the
difference of two separated points to the time axis and uses the
common translation law. The real part is \(F\) of the distance.

For any finite list of spatial positions \(x_i\), even with repetitions,
[CheckTraceSpatial](../lean/checks/CheckTraceSpatial.lean) proves that
\[
 G(t)=\sum_{i,j}F\bigl(\sqrt{t^2+\|x_i-x_j\|^2}\bigr)
\]
passes every finite exponential test. This means that
\(\sum a_j e^{-t_j E}\ge0\) for all \(E\ge0\) implies
\(\sum a_j G(t_j)\ge0\) whenever \(t_j>0\). First add the test
functions creating the different probes and use their physical
energy law. Then shrink them to points.

[LaplaceMeasure](../lean/math/LaplaceMeasure.lean) constructs a positive
measure on \([0,\infty)\) representing any function that passes these
tests. Extend the positive functional on exponential sums to include
all continuous compactly supported tests. Every such test is dominated
by a multiple of \(e^{-|E|}\). Apply the Riesz representation theorem
to those compact tests. For each \(t>0\) approximate \(e^{-t|E|}\)
from below by
\[
 \max(0,e^{-t|E|}-e^{-tn/2}e^{-t|E|/2}).
\]
These functions vanish off \([-n,n]\). The error in the readings is
bounded by \(e^{-tn/2}G(t/2)\), which tends to zero. Finally push the
measure forward by absolute value. Taking a single position gives the
positive-time energy representation of \(F\) itself. No finite value at
zero time is imposed.

## From spatial grids to a mass measure

[CheckTraceReading](../lean/checks/CheckTraceReading.lean) constructs
a positive measure \(\rho\) for which
\[
 \frac{t}{\pi}\int_{\mathbb R} F(\sqrt{t^2+x^2})\,dx
       =\int_{[0,\infty)} e^{-tm}\,d\rho(m),\qquad t>0 .
\]
The left side is finite even if no rate is known for \(F(t)\to0\).

1. Take a rectangular grid of sites in three dimensions. On a row of
   length \(n\) the distance of \(j\) steps occurs \(2(n-j)\) times
   for \(1\le j<n\). Passing to Riemann sums yields the weight
   \(1-y/R\) on \(0<y<R\). The [window limit](../lean/math/LaplaceWindowLimit.lean)
   preserves all the finite exponential tests for an integrable even slice.
2. Put \(r(t,x)=\sqrt{t^2+x^2}\). Before integrating two directions,
   take the difference of readings at \(t\) and \(t+h\), with \(h>0\).
   Its spectral multiplier \(1-e^{-hE}\) is nonnegative.
   [AbelAnnulus](../lean/math/AbelAnnulus.lean) and
   [AbelPlane](../lean/math/AbelPlane.lean) prove absolute integrability
   of the difference and the identity
   \[
   \int_{\mathbb R^2}
    [F(r(t,|z|))-F(r(t+h,|z|))]\,dz
       =2\pi\int_t^{t+h} u F(u)\,du .
   \]
   The boundary at large radius tends to zero by monotonicity and
   clustering. Divide by \(2\pi h\) and let \(h\downarrow0\). This gives
   positivity for \(tF(t)\) and still works after adding a finite row
   of probes in the third direction.
3. Write \(A_R(t)=\int_0^R(1-y/R)F(r(t,y))\,dy\).
   The tests make \(tA_R(t)\) decreasing. Thus
   \[
      A_R(t)\le 2[A_R(t)-A_R(2t)]
           \le 2\int_0^\infty [F(r(t,y))-F(r(2t,y))]\,dy .
   \]
   The last integral is finite. [AbelBound](../lean/math/AbelBound.lean)
   obtains integrability on the whole line, and
   [AbelMeasure](../lean/math/AbelMeasure.lean) applies the representation
   theorem again to the normalized integral.

## Why this gives the required mass kernel

For \(m\ge0\) and \(r>0\),
[AbelLayer](../lean/math/AbelLayer.lean) proves
\[
 2K_m(r)=\int_{\mathbb R} \frac{e^{-r\sqrt{m^2+p^2}}}{r}\,dp .
\]
At fixed \(E>m\) the interval \(\sqrt{m^2+p^2}<E\) has length
\(2\sqrt{E^2-m^2}\). Integrate the exponential in energy first.

Set \(r=\sqrt{t^2+x^2}\). For fixed \(p\ne0\) put
\(q=x\sqrt{m^2+p^2}/t\). The exponent becomes
\(-t\sqrt{m^2+p^2+q^2}\) and \(dx/r=dq/\sqrt{m^2+p^2+q^2}\).
The excluded momentum is a null set, even when \(m=0\). Integrating
over the plane in polar coordinates gives
\[
 2\int_{\mathbb R}K_m(\sqrt{t^2+x^2})\,dx
   =2\pi\int_0^\infty
      \frac{u e^{-t\sqrt{m^2+u^2}}}{\sqrt{m^2+u^2}}\,du
   =\frac{2\pi}{t}e^{-tm}.
\]
[AbelKernel](../lean/math/AbelKernel.lean) also proves
\(K_m(t)\le 2e^{-tm/2}/t^2\). Thus the mixture against \(\rho\)
converges for every \(t>0\), decays at infinity and has the same
spatial line integrals as \(F\). By the two-direction difference
formula they have equal integrals with weight \(u\) on each compact
positive interval. Differentiate to recover \(F\) pointwise.
[AbelInversion](../lean/physics/AbelInversion.lean) completes the proof,
using [MassUnique](../lean/physics/MassUnique.lean) for uniqueness.

The short-distance normalization now yields a statement about this
measure without any assumed spectral formula. In the conventions above,
[Trace.mass_growth](../lean/checks/CheckTraceMass.lean) gives
\[
 \lim_{R\to\infty}\frac{\log^2 R}{R^6}\rho([0,R])
  =\frac{\dim\mathfrak g}{768\pi^4}.
\]
This controls high masses. It leaves open the weight near the
lowest positive energy.

## Two windows at the same three times

Choose \(m,\eta>0\), \(a=e^{-m}\), \(b=e^{-(m+\eta)}\).
Write \(L_j\) for the normalized spatial integral above at time \(j\).
For a finite product \(W\) of compactly smeared fields let \(V_j(W)\)
be the Laplace transform at \(j\) of the physical energy distribution
of \(W\Omega\). The vacuum component is allowed.

[Trace.window_criterion](../lean/checks/CheckTraceWindows.lean) says
that U26 for the constructed measure is equivalent to the following.
On one matched SU(3) refinement there are fixed \(m,\eta>0\) and
arbitrarily large positive integers \(j\) such that
\[
 \begin{aligned}
 V_{j+1}(W)-V_{j+2}(W)&\le a[V_j(W)-V_{j+1}(W)]
        &&\text{for every such }W,\\
 L_{j+1}-bL_j&>0,\\
 L_{j+2}-bL_{j+1}&\ge a[L_{j+1}-bL_j].
 \end{aligned}
\]
The first line rules out all energies in \((0,m)\).
It follows that \(\rho\) gives no weight to masses below \(m\).
Set \(Y=e^{m-x}\), \(T_j=e^{mj}L_j=\int Y^j d\rho(x)\),
\(c=b/a\), \(R_j=T_{j+1}-cT_j\).
The last two inequalities become \(R_j>0\) and
\(R_{j+1}\ge R_j\). If \(D_j=R_{j+1}-R_j\), then
\[
 D_{j+1}-cD_j=-\int Y^j(1-Y)(Y-c)^2\,d\rho(x)\le0 .
\]
One strictly negative \(D_j\) forces all later ones to be strictly
negative. Thus the late inequalities make \(R_j\) increasing at all
indices. It tends to \((1-c)\rho(\{m\})\), so one strict positive
reading forces an atom. Its weight \(w=\rho(\{m\})\) satisfies
\(T_{j+1}-w\le c(T_j-w)\), which rules out mass in \((m,m+\eta)\).
Conversely a positive isolated atom gives both signs eventually.
[MassSigns](../lean/math/MassSigns.lean) and
[MassThree](../lean/math/MassThree.lean) formalize these steps.

This is an infinite family of tests. A finite set of readings
cannot certify the required arbitrarily late inequalities.

## What boosts imply about the Hamiltonian

For any matched refinement let
\(\Delta=\inf(\operatorname{spec}(H)\cap(0,\infty))\).
The positive spectrum is nonempty. In this same Hilbert space,
[Motion.ray](../lean/checks/CheckBoostThreshold.lean) and
[Motion.spectral_type](../lean/checks/CheckBoostType.lean) give
\[
 \operatorname{spec}(H)=\{0\}\cup[\Delta,\infty),\qquad
 {\bf 1}_S(H)=0\ \Longleftrightarrow\
 0\notin S\ \text{ and }\ |S\cap(\Delta,\infty)|=0
\]
for every Borel set \(S\). Here the bars denote Lebesgue measure.
In particular every positive singleton has zero energy projection,
including \(\{\Delta\}\) when \(\Delta>0\).

Take a boost along the first spatial axis. The state with opposite
rapidity has the original joint energy and momentum distribution
pushed forward by the boost. This follows from conjugating translations
and [uniqueness of characteristic functions](../lean/checks/CheckBoostTranslation.lean).
For a momentum \((p,E)\) in the forward cone with \(E>0\),
the new energy is
\[
  e(s)=E\cosh s+p_1\sinh s .
\]
It takes every value at least \(E\). This proves the ray statement
by taking the closure over states. Also \(e''(s)=e(s)>0\).
There is at most one critical point and the two branches each pull
back null sets to null sets by [change of variables](../lean/math/BoostNull.lean).

For a null set above zero, Fubini now gives zero projection of almost
every boosted state. Strong continuity gives the same conclusion at
rapidity zero. Conversely, if all states miss a set, almost every
momentum in each joint law misses it for almost every rapidity.
Choose such a momentum with energy below any given \(r>\Delta\).
The differentiable function \(e(s)\) sends null sets to null sets
and covers \([r,\infty)\). Let \(r\downarrow\Delta\) to obtain
[the converse](../lean/checks/CheckBoostVisibility.lean).

The distinction matters for U26. A particle of fixed positive
invariant mass can move and have continuously varying energy.
[Motion.glueball](../lean/checks/CheckBoostScalar.lean) gives the
exact remaining test on a matched SU(3) refinement. Require
\(\Delta>0\), then use \(m=\Delta\) in just the last two inequalities
above. The proof allows \(\Delta=0\) in the spectral formula, so the
positive gap in U18 is still open.

## A trace state in the physical Hilbert space

Take a centered stress trace smeared with a smooth test of integral
one around the origin. Apply \(\exp(-H/2)\) and shrink the test.
[The resulting vectors converge in norm](../lean/checks/CheckTracePoint.lean)
to a vector \(v\) in the selected vacuum sector. To see why, compute
the squared norm of the difference of two of the smoothed vectors.
It is the sum of four signed terms from the two-point kernel at
time one. Each term tends to the same value, even when the two
tests shrink at different rates.

Let \(Q\) be the joint energy and momentum distribution of \(v\),
with total mass \(\|v\|^2\). For every \(s\ge0\) and spatial
displacement \(x\), [the joint formula](../lean/checks/CheckTraceJoint.lean) is
\[
 \int e^{-sE}\cos(\mathbf p\cdot x)\,dQ(E,\mathbf p)
   = F\!\left(\sqrt{(1+s)^2+\|x\|^2}\right).
\]
Here \(F\) is the selected connected trace. Subtract a translated
copy of the original probe. On the spectral side the subtraction
multiplies the diagonal measure by
\(2-2\cos(\mathbf p\cdot x)\). On the field side the subtraction
compares the kernel at equal and separated positions. Both sides
have limits because all the remaining spectral weights are bounded
and the heights of the two insertions remain separated.

## Invariant mass is a physical spectral projection

Write \(m=\sqrt{E^2-\|\mathbf p\|^2}\) on the forward cone.
[The physical distribution of the pair \((m,E)\)](../lean/checks/CheckTraceMassState.lean)
is exactly
\[
 {\bf1}_{E>m}\sqrt{E^2-m^2}\ e^{-E}\,d\rho(m)\,dE .
\]
This uses the same \(\rho\) constructed by inverting the selected
trace. The equality includes any singular part of \(\rho\).

Here is how to prove it without guessing a density for the joint
projections. Apply the four-dimensional Euclidean Laplacian to the
joint formula. Two time derivatives give \(E^2\) and two spatial
derivatives in direction \(i\) give \(-p_i^2\). Every momentum
component has magnitude at most \(E\), so any positive amount of
extra time makes all these derivatives integrable. On the radial
side the same operator multiplies the kernel by \(m^2\). Repetition
gives [all even mass moments](../lean/math/JointShellMoments.lean)
with any additional damping \(e^{-sE}\), \(s>0\).

For each moment, Laplace uniqueness recovers the corresponding
weighted energy measure. Restrict to any energy set below a finite
\(R>0\). The variable \(m^2/R^2\) lies in the unit interval.
Polynomials determine its distribution, and the nonnegative square
root recovers \(m\). Increasing \(R\) then gives [joint uniqueness](../lean/math/JointShellUnique.lean)
on all mass and energy sets.

Let \(v_B\) be the projection of \(v\) onto momenta whose invariant
mass belongs to a Borel set \(B\). Its squared norm is
\[
 \|v_B\|^2=\int_B K_m(1)\,d\rho(m).
\]
The kernel is strictly positive at every nonnegative mass. In
particular \(v_B=0\) exactly when \(\rho(B)=0\).
[The vector \(v\) is nonzero](../lean/checks/CheckTraceParticle.lean)
by the short-distance law. U26 now asks for a matched SU(3)
refinement with \(\Delta>0\), \(v_{\{\Delta\}}\ne0\) and
\(v_{(\Delta,\Delta+\eta)}=0\) for some \(\eta>0\).
The test does not impose a hole in the energy spectrum.

## Conservation rules out a massless trace particle

For every matched refinement, [the trace measure obeys](../lean/checks/CheckTraceSuppression.lean)
\[
 \rho(\{0\})=0,\qquad
 \int_{(0,1]} m^{-4}\,d\rho(m)<\infty.
\]
In particular the projection of the trace vector onto the whole
light cone vanishes. This allows masses arbitrarily close to zero.

To prove this, take the real two-point function of \(T_{ij}\) and
the centered trace at separated points. Write \(u=\|z\|^2\).
[Rotation covariance](../lean/math/WardRadialShape.lean) gives
\[
 G_{ij}(z)=\delta_{ij}(a(u)+ub(u))-z_i z_j b(u).
\]
Here \(a\) is the longitudinal entry. Contracting gives
\(F(\sqrt u)=4a(u)+3ub(u)\). The [Ward divergence](../lean/checks/CheckWardConserved.lean)
gives \(2a'=3b\), so
\(3\Delta G_{44}=\Delta F-\partial_4^2 F\), with \(F\) evaluated
at the length of the separation. Only separated points enter.

Apply the same smoothing and point limit as for \(v\) to \(T_{44}\)
and to the centered trace plus \(L^2 T_{44}\). Call the three
distributions of \((m,E)\) for the trace, stress entry and sum
\(D,B,A_L\), respectively. [Expanding the square](../lean/checks/CheckWardExpansion.lean)
and applying the Laplacian gives the following [equality of measures](../lean/math/JointShellTransfer.lean)
after a common additional factor \(e^{-E}\) on both sides.
\[
 3m^2\,dA_L+2L^2 E^2\,dD
   =(3+2L^2)m^2\,dD+3L^4m^2\,dB .
\]
The factor makes every measure finite. The identity holds on all
Borel sets by the same even-moment argument as for the trace.

For \(0<L\le1\), restrict to \(m\in S\subset[0,L]\) and \(2<E\le3\).
Drop the nonnegative \(A_L\) term. The coefficient left on \(D\)
is at least \(3L^2\), and the coefficient on \(B\) is at most
\(3L^6\). The physical trace density above now gives
[the uniform bound](../lean/math/JointShellSuppression.lean)
\[
 \rho(S)\le e^6 L^4 B(S\times(2,3]).
\]
The same **finite** \(B\) works for every cutoff. Take \(S=\{0\}\)
and send \(L\) to zero. Then sum the bound on the disjoint bands
\((L/2,L]\) with \(L=2^{-j}\), \(j\ge0\), to obtain the
[inverse fourth moment](../lean/math/JointShellInverse.lean).

## Where the trace must be visible to the energy density

In the same measure identity write $x$ for invariant mass. Use the
sum $D+B$ as [a common base measure](../lean/math/JointShellDensityOrder.lean).
Writing $f,g$ for the two densities and discarding $A_L$ gives
\[
  2L^2(E^2-x^2) f\le 3x^2 f+3L^4 x^2 g .
\]
First use all rational $L$ on a common set of full measure. Then
use continuity in $L$ and [choose](../lean/math/JointShellOptimization.lean)
$L^2=3x^2/(E^2-x^2)$ where $0<x<E$. The endpoint cases follow
directly. Thus
\[
  (E^2-x^2)^2 f\le 9x^4 g .
\]
This includes atoms and singular components. In particular the
energy-density distribution dominates
\[
   \frac{(E^2-x^2)^{5/2}}{9x^4}e^{-E}
       \mathbf{1}_{0<x<E}\,d\rho(x)\,dE .
\]
See [the measure comparison](../lean/math/JointShellComparison.lean)
and [its physical application](../lean/checks/CheckTraceWardSpectrum.lean).
For any Borel set $S$ and $a<b$, positive trace measure on
$S\cap(-\infty,b)$ forces positive energy-density measure on
$S\times(a,b)$. This holds in particular for a single invariant
mass below $b$.

Let $m$ now be the decay rate of the **phase-averaged** Wilson
energy pair after subtracting the plateau. The
[energy-density exclusion](WilsonChargeBound.md) passes to the
[smoothed point state](../lean/checks/CheckTraceWardState.lean)
by continuity of the projection. Since $B$ vanishes at $0<E<m$,
the [window argument](../lean/math/JointShellVisibility.lean)
proves $\rho((-\infty,m))=0$. Thus **if $\Delta<m$ the trace
cannot see the lightest states**. In such a model U26 fails even
if the Hamiltonian has a positive gap.

## A particle and the Wilson wall tests

Use $s$ for the selected energy-density rate in the
[three-reading test](WilsonChargeBound.md). The sharper necessary
condition is $\rho((-\infty,s))=0$. Since $s\ge\Delta$, a
trace atom at $\Delta$ requires $s=\Delta$.

Let $p$ be the phase measure of the singleton consisting of the
selected phase. Its [contribution to the energy difference](../lean/checks/CheckTracePhaseWeight.lean)
is bounded by the full difference, by positivity in all phases.
Apply the joint measure bound above with the nonnegative multiplier
$e^{-(t-1)E}-e^{-(u-1)E}$, for $1\le t\le u$. Take $u$ to infinity.
The scalar term vanishes in the limit by dominated convergence on
$E>x\ge0$. Writing $K_2(t,x)=\int_x^\infty (E^2-x^2)^{5/2}e^{-tE}\,dE$,
the result is
\[
  p\int\frac{K_2(t,x)}{9x^4}\,d\rho(x)\le Y(t).
\]
There is no atom at zero. For $m>0$, divide through by $K_2(t,m)$
and keep the mass $m$ term on the left. The [residue bound](../lean/checks/CheckTraceScalarResidue.lean)
is
\[
  p\,\rho(\{m\})\le 9m^4\,\nu(\{m\}).
\]
Full support does not imply $p>0$.

If there is just one phase and a lightest trace particle, $m=s=\Delta$
and $\nu$ has positive weight there. The [three- and four-reading
wall tests](../lean/checks/CheckGapParticle.lean) with the pure
exponential $e^{-\Delta t}$ are then equivalent to U24 for
that model and spatial axis. These results do not produce the
particle or the detector.

## A long-distance bound without a spectral gap

Let \(L(t)=\int e^{-tm}\,d\rho(m)\) be the normalized line reading.
The identity [for a shifted observation](../lean/math/TraceInfraredMoment.lean) is
\[
 \int_0^\infty t^3 L(at+b)\,dt
     =\frac{6}{a^4}\int m^{-4}e^{-bm}\,d\rho(m)
     <\infty\qquad(a,b>0).
\]
Use the inverse fourth moment below one and the exponential above
one. There is no missing zero-mass contribution by the preceding
theorem. Monotonicity removes the shift on any tail by reducing the
slope. Also \(F(t)\le 2L(t/2)/t^2\). Thus [in the physical model](../lean/checks/CheckTraceInfrared.lean),
for each \(s>0\),
\[
 \int_s^\infty t^3 L(t)\,dt<\infty,\qquad
 \int_s^\infty t^5 F(t)\,dt<\infty,\qquad
 t^4L(t)\to0,\qquad t^6F(t)\to0 .
\]
For the last two limits, bound the reading at \(t\) using the
weighted integral on \((t/2,t]\). These power bounds do not imply
exponential decay.

One hypothesis can now be dropped from the endpoint test.
An atom at \(\Delta\) already implies \(\Delta>0\). It suffices
to establish visibility and isolation at the actual endpoint,
allowing it to be zero at the start of the proof.

## Two consecutive readings and a fixed operator

There is an [equivalent test with no candidate mass](../lean/checks/CheckTraceTwoTimes.lean).
On the selected Hilbert space let \(J\) act by zero on energy zero
and by \(e^{-E/2}\) at positive energy \(E\). Look for one matched
SU(3) model, a constant \(\eta>0\) and arbitrarily large integers
\(n\) such that, for **every finite linear combination** \(v\) of
compactly smeared field words acting on the vacuum,
\[
  (1-e^{-\eta(n+1)}) L(n+1)\|Jv\|^2
       \le L(n+2)\|v\|^2 .
\]
Only the two trace readings depend on the late time. The operator
and the space on which to test it stay fixed. This is still a
uniform estimate over an infinite family of states.

The [sharp squared norm](../lean/checks/CheckTraceSharpHeat.lean)
on that dense span is \(e^{-\Delta}\). To prove sharpness, project
onto \(0<E<r\) for \(r>\Delta\), then let \(r\) decrease to
\(\Delta\). This works also for \(\Delta=0\). Thus for
\(V_n=e^{\Delta(n+1)} L(n+1)\) the inequality bounds
\(V_n-V_{n+1}\) by \(e^{-\eta(n+1)}V_n\).

For any \(0<c<\eta\), the sequence
\(A_n=e^{c(n+1)}(V_n-V_{n+1})\) is a nonnegative mixture of
exponentials, so [its increments are nondecreasing](../lean/math/MassPairDefect.lean).
The bound along a subsequence forces those increments to be
nonpositive everywhere. This excludes any weight in
\((\Delta,\Delta+c)\). Since \(L(n+1)>0\), the same ratio bound
forces a positive atom at the endpoint. In the other direction an
isolated atom gives [the required comparison](../lean/math/MassPairRate.lean)
at all sufficiently late times with half the isolation width.
