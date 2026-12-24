# How much of a Wilson wall signal is enough?

For U24, a slab of fixed physical width can suffice even when its share
of the signal tends to zero. Here are several equivalent tests and one
conditional way to remove the parity constraint. These are results about
the actual Wilson integrals. None supplies a lower bound for a specific
matched refinement.

Fix the group, matched refinement and spatial axis. At time $t=2+2n$ let
$T$ translate by one physical unit along that axis. Use the energy
insertion $f$ at time $t/2$ and set

$$
F=f-Tf,\qquad V=\|F\|_{\rm ref}^2,\qquad
U=\|TF-F\|_{\rm ref}^2 .
$$

The norm uses reflection in time. For a continuous detector $a$ made
from the two time walls it is the ordinary Wilson mean square. Write
$A_j=\operatorname{Re}\langle T^{jW}a,F\rangle_{\rm ref}$ and
$b=\|a\|^2$. The detector reads the wall links in a slab of full width
$W=2w$, with $w$ a positive integer. Its score is $2A_0-b$.
The optimal odd score $q$ is the squared norm of the conditional mean
in U24, with oddness taken about the center of the slab.

All tests below require success at arbitrarily late times, at arbitrarily
large selected periods for each such time, and at arbitrarily fine cutoffs
for each such period. Constants stay fixed. Positions and detectors may
vary. This order lets us use any fixed multiple of the allowed width
without wrapping around the torus. Eventually $V>0$ and $tU/V$ tends to
$27m/5$, where $m$ is the nonnegative energy decay rate of this refinement.
Fix any $B>27m/5$, so that eventually $tU\le BV$.

## A width-dependent fraction

[CheckWallAmplify](../lean/checks/CheckWallAmplify.lean) proves that U24
is equivalent to finding some $C>0$ for which

$$
W\le C\sqrt t,\qquad q\ge \frac{W}{C\sqrt t}\,V .
$$

For the hard direction take an optimal odd detector. Its consecutive
copies have nonpositive pairings by spatial reflection positivity. The
first $N$ copies therefore cost at most $Nb$ in squared norm and their
sum is odd about the center of the enlarged slab. Telescoping the changes
in overlap, grouping by residues modulo $W$ and applying time reflection
positivity gives $4(A_0-A_i)\le b+4NW^2U$ for $i\le N$.
Half the sum then has score at least

$$
\sum_{i<N} A_i - Nb/4 \ \ge\ Nq/2-(NW)^2U .
$$

Put $d=\min(C/2,1/(8BC))$. If $W\ge d\sqrt t$, use the original
detector. Otherwise take $N=\lceil d\sqrt t/W\rceil$. Then $NW$
is between $d\sqrt t$ and $2d\sqrt t$. The enlarged slab fits the
original width budget and captures at least
$\min(1/8,1/(32BC^2))V$. This argument allows $m=0$.
The converse follows by taking $C\ge\max(\sqrt D,\sqrt D/\varepsilon)$
in U24.

## Three moments for a detector of any parity

[CheckRowLocalization](../lean/checks/CheckRowLocalization.lean) gives
an alternative with no comparison to a translated source. For some
$P>0$ take positive integers $N,w$ with $(NW)^2\le Pt$. Measure the
overlap $A_0$, the second moment $b$, and the second moment $S_N$ of
the sum of the $N$ copies. The test is

$$
N(2A_0-b)-S_N\ge 4V .
$$

To prove sufficiency, split each detector into its even and odd parts.
Their sums are orthogonal under the reflection of the entire row.
The correlations at distinct copies are nonnegative in the even part
and nonpositive in the odd part. Stationarity then bounds the cost of
every prefix by $S_k\le kD_0$ for $k\le N$, where $D_0=b+S_N/N$.
The even part uses monotonicity of cost per copy. The odd part costs
at most its one-copy second moment per copy.

Telescoping now gives $8(A_0-A_i)\le D_0+16iW^2U$ for $i\le N$.
Take $d=1/(4(BP+1))$ and $k=\lceil dN\rceil$. The test keeps each
of the first $k$ overlaps large, while every sum of $N$ consecutive
overlaps is at most $V+ND_0/4$ by the reflection norm inequality.
Averaging over the $N$ possible starts gives a translate of the first
$k$ detectors whose overlap drops enough to give contrast at least
$dV/4$ after scaling the sum by $1/4$. The two reflections below
produce an odd score at least $dV/64$ within width $2NW$.

Conversely, halve an optimal odd detector with score at least
$\varepsilon V$. The original sum costs at most $Nb$, so the halved
detector passes for any $N\varepsilon\ge 8$.

## Two adjacent slabs

[CheckWallScaleTest](../lean/checks/CheckWallScaleTest.lean) allows
one to prescribe $w=k\lceil\sqrt t\rceil$ for a fixed positive integer
$k$. It suffices to have $2(A_0-A_1)-b\ge\varepsilon V$ for some
$\varepsilon>0$. The detector can have any parity. Reflections about
the centers of the single and doubled slabs compose to the shift.
The contrast is eight times the sum of two scores against odd parts of
the target. One of the two optimal scores is at least the contrast
divided by 16. Conversely, center an odd detector in the prescribed
slab. With $N\varepsilon\ge 4$, its overlap must drop across some
neighboring pair in the first $N$ copies. Rescaling gives contrast
at least $\varepsilon V/(4N^2)$.

## What remains if only a single unrestricted score is available?

[CheckWallUnsigned](../lean/checks/CheckWallUnsigned.lean) proves
equivalence to a fixed fraction for an arbitrary detector in width
$O(\sqrt t)$ **together with** $m>0$. To recover oddness one can
increase the width by at most
$\lceil\sqrt{32tY/(\varepsilon X)}\rceil$, where $Y$ is the
continuum energy pair above its plateau and $X=-Y'$. This budget is
at most linear in time. A positive limiting rate makes it $O(\sqrt t)$.
No positivity of the rate has been derived from the unrestricted
score alone.

The [copy formula](../lean/checks/CheckCopyCapture.lean) and
[rational grid decisions](../lean/checks/CheckFiniteCapture.lean)
also give equivalent tests with the same ordered quantifiers. Passing
any finite list of boxes cannot establish those quantifiers.

## A stronger implication for the mass gap

[CheckWallRate](../lean/checks/CheckWallRate.lean) and the
[charge estimate](WilsonChargeBound.md) give

$$
  m\ge \frac{5}{27 C^2},\qquad
  \operatorname{spec}(H)\cap
  \left(0,\frac{5}{54 C^2}\right)=\varnothing.
$$

The row argument improves the earlier rate by a factor of 25. For the U24
constants take $C=\max(\sqrt D,\sqrt D/\varepsilon)$. The Hamiltonian
is the one on the same matched refinement.

Here is the finite estimate behind the improvement. Let $A_i$ be
the overlaps defined above and $x_+=\max(x,0)$. Nonnegative weighted
sums of disjoint odd detectors cost at most $b$ times the sum of
squared coefficients. Choosing weights from the positive overlaps
gives a Bessel inequality. Apply it to the same row of copies
numbered 1 through $N$, first against $F$ and then against
$T^W F-\lambda F$ for $0\le\lambda\le1$. This gives

$$
\sum_{i=1}^N(A_i)_+^2\le bV,\qquad
\sum_{i=0}^{N-1}(A_i-\lambda A_{i+1})_+^2
  \le b\big[(1-\lambda)^2V+\lambda W^2U\big].
$$

Some endpoint $j$ between 1 and $N$ has $(A_j)_+^2\le bV/N$.
Sum the inequality
$(1-\lambda^2)(x_+^2-y_+^2)\le(x-\lambda y)_+^2$
up to that endpoint. Since $b(2A_0-b)\le (A_0)_+^2$, a positive
score $q$ satisfies

$$
(1-\lambda^2)(q-V/N)\le(1-\lambda)^2 V+\lambda W^2 U.
$$

When $S=q-V/N\ge0$, choosing $\lambda=V/(V+S)$ gives
$S^2\le W^2UV$. Take the original number of copies with $Nq\ge4V$
and multiply that number by an arbitrary fixed positive integer $K$.
The enlarged row still fits eventually. At least $(1-1/K)q$
remains after the endpoint correction. The variable-width test
therefore forces $(1-1/K)^2/C^2\le 27m/5$ for each $K$.
Sending $K$ to infinity gives the stated rate. The spectral bound
uses the full spectrum estimate $m\le 2\inf(\operatorname{spec}(H)\cap (0,\infty))$.

## A fixed width budget cannot give perfect recovery

[CheckSlabCeiling](../lean/checks/CheckSlabCeiling.lean) proves that for
each matched refinement, spatial axis and $D>0$ there is a $c$ strictly
between zero and one such that eventually

$$
  W^2\le Dt \quad\Longrightarrow\quad q<cV
$$

at every placement with $w>0$. This is uniform in the ordered limits.
The constant may depend on $D$ and the model. U24 asks for some
positive fraction, so it remains open.

If $m=0$, the energy bound above already rules out every fixed positive
odd fraction. When $m>0$ the following proof allows **any** continuous
wall detector on the patch. It gives a very small, explicit loss.

1. Fix a positive integer $k\ge\lceil\sqrt D\rceil$, put
   $L=2k\lceil\sqrt t\rceil$, and sum $L+1$ consecutive translates.
   The detector sum $B$ fits in a spatial slab of length $2L$. The sum
   of the targets is $G=f-T^{L+1}f$. A score at least $(1-\eta^2)V$
   gives squared error at most $\eta^2 V$ before summing. For
   $0<\eta\le1$ put $H=(L+1)^2 V$. Then $\|B\|^2\le4H$ and the
   autocorrelations of $B$ and $G$ differ by at most $4\eta H$ at
   every shift. See [CheckWallErrors](../lean/checks/CheckWallErrors.lean).
2. Test the autocorrelations at distances $d_j=(2j+1)2L$. For any
   fixed $n$ and a sufficiently large period, the $2n$th difference
   of the detector autocorrelation at zero has magnitude at most
   $6\|B\|^2$. Spatial reflection positivity makes the even differences
   of a reflected correlation nonnegative. Repeated convexity and the
   mean square bound control their values at the endpoint. Polarizing
   the detector and its spatial reflection gives the ordinary
   correlation bound, even if its sign changes. See
   [CheckSlabCovariance](../lean/checks/CheckSlabCovariance.lean).
3. Differencing can multiply the error by at most $2^{2n}$. Choose
   $\eta=1/(1+4\cdot 2^{2n})$. The $2n$th difference for $G$ must
   then be at most $25H$ in magnitude. This is a statement on the
   actual finite Wilson law, proved in
   [CheckSlabApplied](../lean/checks/CheckSlabApplied.lean).
4. Divide by the centered continuum energy pair $Y(t)$. With
   $z=4k^2m$, $H/Y(t)$ tends to $7z/3$. The correlation of $G$ divided
   by $Y(t)$ tends at each $j$ to

   $$
   2g((4j+2)^2z)-g((4j+1)^2z)-g((4j+3)^2z),\qquad
   g(x)=(1-2x/3+x^2/15)e^{-x/2}.
   $$

   This uses the three actual separations $d_j$ and $d_j\pm(L+1)$.
   First remove the cutoff, then increase the period, then take the
   time limit. See [CheckSlabAsymptotic](../lean/checks/CheckSlabAsymptotic.lean).
5. Choose $k$ so $z\ge2000+1600e$ and put $n=\lceil e^{13z}\rceil$.
   The second entry of the limiting sequence is negative. Its
   contribution to the difference is at least $e^{z/2}$. The
   remaining tail has a geometric bound. The
   [symbolic estimate](../lean/physics/SlabViolation.lean) gives a
   difference strictly larger than $100z$, contradicting the upper
   bound $25\cdot 7z/3$.

Both $k$ and $n$ are fixed before the limits. No calculation of a
large binomial sum or finite sweep is needed. The resulting ceiling
for $m>0$ is $1-\eta^2$.

## Using a given positive fraction

For the original constants, define
$P(\varepsilon)=2(1-\sqrt{1-\varepsilon^2})$.
[CheckWallFraction](../lean/checks/CheckWallFraction.lean) and
[CheckGapWall](../lean/checks/CheckGapWall.lean) prove that
frequent capture at that fraction implies

$$
  0<\varepsilon<1,\qquad
  m\ge\frac{5P(\varepsilon)}{27D},\qquad
  \operatorname{spec}(H)\cap
    \left(0,\frac{5P(\varepsilon)}{54 D}\right)
  =\varnothing.
$$

Here $\varepsilon>0$ and $D>0$ are required in the hypothesis.
For fixed $N$, divide the row estimate by $V$, use $W^2\le Dt$,
then take the ordered limits. Sending $N$ to infinity gives
$(1-\lambda^2)\varepsilon\le(1-\lambda)^2+\lambda B$ for all
$0\le\lambda\le1$, with $B=27Dm/5$. For $B\le2$ choose
$\lambda=(1-B/2)/(1+\varepsilon)$. This gives
$\varepsilon^2+(1-B/2)^2\le1$. For $B>2$ the estimate $P\le B$
is immediate. The improvement over the earlier numerator
$\varepsilon^2$ is exactly $(1-\sqrt{1-\varepsilon^2})^2$.

## Correlation of the actual unit differences

For any matched refinement with \(m>0\), take a sequence of integer
displacements \(d\) with \(d\sqrt{m/t}\to s>0\).
[CheckWallGradientProfile](../lean/checks/CheckWallGradientProfile.lean)
proves, independently of any capture hypothesis, that
\[
 \frac{\operatorname{Re}\langle F,T^d F\rangle_{\rm ref}}{V}
 \longrightarrow
 \Phi(s)=\left(1-\frac{11}{5}s^2+\frac{19}{35}s^4-\frac1{35}s^6\right)
         e^{-s^2/2}.
\]
As throughout, first remove the cutoff, then increase the period,
then send time to infinity.

To justify the second derivative, fix \(0<h<s\) and take the even
integer \(k\) obtained by rounding \(h\sqrt{t/m}\) upwards. Put
\(G=\sum_{j<k} T^j F=f-T^k f\). The displacement estimate in
[CheckWallDisplacementBound](../lean/checks/CheckWallDisplacementBound.lean)
gives \(\|G-kF\|_{\rm ref}^2\le k^4 U\). Now \(k^2 U/V\to 27h^2/5\),
so eventually the normalized autocorrelation of \(G\), divided by
\(k^2 V\), differs from the desired reading by at most \(12h\).

Write \(a(s)=g(s^2)\) using the stress profile above. The normalized
correlation of \(G\) tends to
\[
 -\frac{a(s-h)+a(s+h)-2a(s)}{7h^2/3}.
\]
All three inputs are ordinary two-point values. [WallUnitLimit](../lean/math/WallUnitLimit.lean)
then sends \(h\) to zero and [WallSignal](../lean/math/WallSignal.lean)
computes \(-3a''(s)/7=\Phi(s)\). Merely differentiating the limiting
shape would have left the interchange of limits unjustified.

## An explicit loss for an odd detector

[CheckWallTripletLimit](../lean/checks/CheckWallTripletLimit.lean)
proves that any fraction attainable frequently in the ordered limits
with fixed \(D>0\) satisfies
\[
 \varepsilon < 1-\frac{s^8}{6{,}250{,}000}
                 \exp\bigl(-(s+2/s)^2\bigr),
 \qquad s=\max(4,\sqrt{Dm}).
\]
At \(m=0\), every positive fraction is already excluded.

For \(m>0\), write \(A\) for the autocorrelation of the odd projection,
normalized by \(V\). At an even separation covering the slab,
spatial reflection positivity applied to the difference of two weighted
translates gives
\(r^2 A(d)-2r A(d+k)+A(d+2k)\le 0\).
Oddness gives the sign. The step \(k\) can be much smaller than the slab.
If the projection retains \(1-\eta^2\) with \(0<\eta\le1\), its
autocorrelation differs from that of the original gradient by at most
\(4\eta\). Rounding the two displacements upwards to even integers,
then using the gradient limit, gives the necessary condition
\[
 r^2\Phi(s)-2r\Phi(s+h)+\Phi(s+2h)
      \le 4(r+1)^2\eta
\]
for every \(s>0\) with \(s\ge\sqrt{Dm}\), every \(h>0\) and \(r\ge0\).

At \(s\ge4\), take \(h=1/s\) and \(r=\Phi(s+h)/\Phi(s)\in(0,1]\).
The negative of the polynomial factor in \(\Phi\) is positive
and log concave there. [WallTailPolynomial](../lean/math/WallTailPolynomial.lean)
checks the required polynomial inequalities after expanding about 4.
The Gaussian factor then forces the left side to be at least
\(s^4\exp(-(s+2/s)^2/2)/150\). This rules out
\(\eta=s^4\exp(-(s+2/s)^2/2)/2500\), giving the stated loss.
Whether any fixed positive fraction can be retained remains open.

## Three ordinary energy readings

[CheckWallWideTest](../lean/checks/CheckWallWideTest.lean) proves an
equivalent test that uses just one undifferenced energy insertion.
Write $Y(t)$ for the continuum energy correlation minus its limit at
infinite separation. Fix an integer $k>0$ and $\delta>0$.
Set $W=2k\lceil\sqrt t\rceil$. In each box use any continuous detector
$a$ on the two walls inside a slab of full width $W$, with either parity
or a mixture. Use ordinary Wilson averages to form

$$
g(j)=\operatorname{Re}\mathbb E[\overline{T^ja}\,Tf],
\qquad b=\mathbb E|a|^2 .
$$

With the same nested quantifiers as U24, the test is

$$
Q=2\big(2g(W)-g(0)-g(2W)\big)-b\ \ge\ \delta Y(t).
$$

Both directions preserve the chosen model and axis. To see why the
three readings suffice, set $d_j=g(j+1)-g(j)$. Translation invariance
gives $d_j=\operatorname{Re}\langle T^ja,F\rangle_{\rm ref}$.
The expression in parentheses is the sum of $d_j-d_{j+W}$ for
$0\le j<W$. For at least one $j$ the detector $T^ja/W$ has adjacent
score at least $Q/W^2$. The [normalization limit](../lean/checks/CheckWallNormalization.lean)
is $W^2 V/Y(t)\to(28/3)k^2m$. Its finiteness gives sufficiency even
before the rate $m$ is known to be positive.

Conversely, a U24 witness gives a positive rate and an adjacent
score at least $\varepsilon V$ for some fixed $\varepsilon>0$.
Take $S=\varepsilon V+b$. Reflection positivity bounds $|d_i|$ by a
constant times $S$ and $|d_{i+1}-d_i|$ by a constant times $S/W$,
using bounded $W^2U/V$. Thus the initial drop $d_0-d_W\ge S/2$
persists at size at least $S/4$ for $L$ consecutive steps, with
$L$ at least a fixed fraction of $W$. Average these short sums
of drops at offsets $0,W,2W,\ldots$. Their partial sums telescope
and are bounded by a constant times $LS$, so one of the first
boundedly many has size at most $LS/8$ from above. Comparing it
to the initial sum gives a large second difference of $g$ somewhere
along the row. [WallDetection](../lean/math/WallDetection.lean)
tracks the constants. Moving and rescaling the detector yields
$Q$ at least a fixed fraction of $W^2V$.

For a direct gap estimate, [CheckWallWideCost](../lean/checks/CheckWallWideCost.lean)
expands the second difference as $W^2$ unit second differences.
The squared-norm inequality gives $Q\le W^4U$. As $tU/V\to 27m/5$,
any successful test must satisfy $\delta\le(1008/5)k^4m^2$. The
spectrum of that same model is disjoint from

$$
\left(0,\ \frac{1}{2}\sqrt{\frac{5\delta}{1008 k^4}}\right).
$$

The outstanding existence question is whether the stated lower bound
on $Q$ holds for a matched refinement of each group.

## Building the detector by summing translates

[CheckWallSeedCriterion](../lean/checks/CheckWallSeedCriterion.lean)
gives another equivalent test, useful when a narrow observable has a
weak signal. Let $L=2k\lceil\sqrt t\rceil$ and fix $J=2$ or $3$.
For a continuous wall observable $a$ in a width-$L$ slab take any
$B>0$ bounding each row sum of the real matrix of ordinary overlaps
of $a,Ta,\ldots,T^{L-1}a$. Negative entries count with their signs.
Using the same $g$ as above, require

$$
A=g(L)-g(0)-g((J+1)L)+g(JL),\qquad
L A^2 \ge \delta Y(t) B.
$$

Only $B$, placement and the observable can vary with the box.
For sufficiency form $c=\sum_{j=0}^{L-1} T^j a$. Its mean square
is at most $LB$. It fits inside a slab of width $JL$.
Its gradient overlap less that of $T^{JL}c$ telescopes to $A$.
Scaling $c$ by $A/(LB)$ gives adjacent score at least
$A^2/(LB)\ge\delta Y(t)/L^2$. This argument works at every fixed
integer $J\ge 2$.

For necessity the three-reading difference equals the four-reading
expression at $J=3$ less the expression at $J=2$ starting one width
later. One of these has at least half the absolute size. A row sum
is bounded by $L$ times the original mean square. This gives the new
test with a quarter of the old coefficient. At least one of the two
choices of $J$ succeeds frequently in the required order.

### A sufficient estimate per observable

[CheckWallTransverse](../lean/checks/CheckWallTransverse.lean)
uses $L^2$ observables in one patch. They may for example be placed
across the two transverse spatial directions. Suppose each satisfies
$A\ge \alpha\sqrt{Y(t)/L^3}$ and the matrix of all $L^3$
observables including their longitudinal translates has every row
sum at most $B$, for fixed $\alpha,B>0$. Adding the $L^2$ observables
gives the preceding test with $\delta=\alpha^2/B$. For $J\ge 2$
this gives U24 on the model. [CheckWallArrayGap](../lean/checks/CheckWallArrayGap.lean)
also proves $m^2\ge 5\alpha^2/(1008 B J^2 k^4)$ for any integer
$J\ge 1$, with a Hamiltonian exclusion interval up to the square
root of this lower bound divided by two. The
[same proof](../lean/checks/CheckGapWall.lean) applies to the single
seed with $\delta$ in place of $\alpha^2/B$.

The construction does not establish the hypotheses for any particular
family of observables. In particular, the individual signal estimates
must survive the continuum limit in the same boxes as the row bounds.
