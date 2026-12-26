# Three energy readings and a local test on Wilson walls

**U18 remains open.** [`matched_of_capture`](../../../lean/physics/yang-mills/CheckOddProjectionValues.lean) gives a sufficient condition using the Wilson integral on a spatial slab. Any fixed positive fraction of the available prediction score suffices if the detector is odd under reflection through the slab center. The unresolved part is proving such a fraction survives for a matched refinement of each gauge group.

## Three spatial positions

Fix a matched Wilson refinement, one spatial axis, and a sampled time separation $t=2+2n$. Let $C_t(d)$ be the time-reflected pair of energy insertions at spatial displacement $d$. Each insertion is at distance $t/2$ from the time reflection plane. Use the energy itself here. Spatial subtraction cancels the constant part. In a single box define

$$
L_t(d)=C_t(0)-C_t(d),\qquad B_t=4L_t(1)-L_t(2).
$$

Write $m$ for the exponential decay rate of the centered axial energy pair. The pair averages all vacuum sectors, and the physical Hamiltonian acts in [the selected one](../../WilsonChargeBound.md). These statements are proved for any given matched model.

| Result | Conclusion |
| --- | --- |
| [`three_limit`](../../../lean/physics/yang-mills/CheckThreeReadingsValues.lean) | $\displaystyle t B_t/L_t(1)\to 27m/5$, including $m=0$. The denominator is eventually positive. |
| [`three_floor`](../../../lean/physics/yang-mills/CheckSpatialFloor.lean) | For every $0\le b<216/5$, eventually $t^2 B_t>b L_t(1)$. |
| [`three_iff` and `three_gap`](../../../lean/physics/yang-mills/CheckThreeReadingsValues.lean) | Some $\alpha>0$ with $tB_t\ge\alpha L_t(1)$ cofinally is equivalent to $m>0$. It excludes physical energies in $(0,\alpha/43{,}200{,}000)$. |

The order of limits is cutoff first, period second and time last. Cofinal means arbitrarily late times, arbitrarily large periods at each selected time, and arbitrarily fine cutoffs at each selected period. A single simultaneous sequence need not witness this condition. The limit identifies the energy rate, and the earlier [energy estimate](../../../lean/physics/yang-mills/CheckMassRate.lean) bounds the Hamiltonian gap from below.

## What is missing

Let $f$ be the energy insertion and $T$ the translation by one physical unit along the chosen spatial axis. Set $F=f-Tf$. In the time reflection form,

$$
\|F\|^2=2L_t(1),\qquad \|F-TF\|^2=2B_t.
$$

For a continuous function $a$ of the two time walls, use the real score
$$
Q(F,a)=2\operatorname{Re}\mathbb E[F\overline a]-\mathbb E|a|^2.
$$
The maximum over all wall functions is $\|F\|^2$ by [`best_score`](../../../lean/physics/yang-mills/CheckWallResponse.lean).

Choose a spatial slab of physical width $2w$ for an integer $w>0$. Require $a$ to read only wall links in the slab and change sign under reflection through its center. There is no restriction on the other two spatial directions. The reflection reverses the orientation of bonds normal to the plane.

**Open estimate.** For each gauge group, find one matched model, one axis, and constants $D,\varepsilon>0$ so that cofinally a slab with $(2w)^2\le Dt$ retains at least $\varepsilon\|F\|^2$. Its position and width can vary in each box. The exact statement is [`captured`](../../../lean/physics/yang-mills/CheckOddProjection.lean).

The retained score is an explicit Wilson integral. In the coordinates of the slab, let $F'$ be the transformed target, $J$ the reflection in the center and $A$ the available wall links. Keep the links $K$ in both $A$ and its reflected copy. The maximum over the allowed detectors equals

$$
\mathbb E\left|\mathbb E\left[\frac{F'-F'\circ J}{2}\,\middle|\,U_K\right]\right|^2.
$$

[`odd_best` and `block_best`](../../../lean/physics/yang-mills/CheckOddProjection.lean) prove equality and attainment. Conditional averaging uses the Wilson density over all complementary links. Taking the odd part preserves the support in $A$ and can only improve the score against the original target compared with predicting its odd part. The proof does not assume the original lattice energy token transforms equivariantly under the spatial reflection.

## Why any fixed fraction suffices

Choose a positive integer $N$ with $N\varepsilon\ge4$. At a fixed time there is room in all sufficiently large periods for $N$ consecutive translates of the slab. [`block_room`](../../../lean/physics/yang-mills/CheckOddProjection.lean) checks this uniformly over the allowed widths and cutoffs.

1. Translate the detector by multiples of $2w$. Reflection in the intermediate plane takes one detector to the negative of the other. [`odd_sign`](../../../lean/physics/yang-mills/CheckOddCopies.lean) uses Wilson reflection positivity in the spatial direction to prove nonpositive pairwise correlations.
2. The sum of the $N$ detectors therefore has squared norm at most $N\|a\|^2$. [`drift` and `sum_overlap`](../../../lean/physics/yang-mills/CheckSpreadScore.lean) control the change of each overlap with $F$ by $\|F-TF\|^2$. All translates use the same box and cutoff.
3. [`odd_gradient`](../../../lean/physics/yang-mills/CheckOddTest.lean) gives $L_t(1)\le N^3(2w)^2 B_t$. Together with $(2w)^2\le Dt$, this supplies the three-reading condition with $\alpha=1/(N^3D)$.

Under the open estimate, [`odd_rate` and `odd_gap`](../../../lean/physics/yang-mills/CheckOddTestValues.lean) imply

$$
m\ge\frac5{27N^3 D},\qquad
\operatorname{spec}(H_{\rm phys})\cap\left(0,\frac1{43{,}200{,}000N^3D}\right)=\varnothing .
$$

Conversely [`capture_vanishes`](../../../lean/physics/yang-mills/CheckOddProjectionValues.lean) proves that $m=0$ forces every fixed positive fraction to fail eventually, uniformly over every allowed slab for fixed $D$. The local test is sufficient. The reverse implication from a gap to local capture is unproved.

## Why the radial proof stops one power short

For the centered axial pair $Y$, set $X=-Y'$, $Q=X/t$, $K=Y''+Q$ and $U=K/t^2$. In the continuum the spatial loss at separation $s$ satisfies the [two-sided bound](../../../lean/math/WilsonSpatialRemainder.lean)

$$
\frac{21}{40}s^4 U(\sqrt{t^2+s^2})
\le \frac76s^2Q(t)-L_t(s)
\le \frac{21}{40}s^4 U(t).
$$

The quadratic terms cancel in $4L_t(s)-L_t(2s)$. The [remainder limit](../../../lean/math/WilsonRemainderRate.lean) and [relative estimate](../../../lean/math/WilsonSpatialFloor.lean) yield, for every positive sequence with $s^2/t\to0$,

$$
\frac{t^2[4L_t(s)-L_t(2s)]}{s^2 L_t(s)\,[K(t)/Q(t)]}\longrightarrow\frac{27}{5}.
$$

The radial Laplacian is nonnegative, giving $K/Q\ge8$ and the unconditional coefficient $216/5$. The [scalar example](../../../lean/math/WilsonFloorExample.lean) $Y(r)=r^{-8}+r^{-6}$ has $r^8Y(r)\to1$ at the origin and $K/Q\to8$ at infinity. It satisfies the radial identities and Gram inequality, with decreasing curvature rate tending to zero. Hence the coefficient is sharp for these scalar assumptions. This example has no claimed Wilson realization.

A proof must still control the large-distance physics. One concrete target is to bound how much of the odd component is lost when conditioning on the slab links. The conservation identities alone leave that conditional average undetermined.

### Splitting the remaining loss

The following is a next step on paper, outside the Lean audit. In slab coordinates write $W$ for the full time walls, $P=\mathbb E[F'\mid U_W]$ and $R=\mathbb E[P\mid U_K]$. The tower property gives $R=\mathbb E[F'\mid U_K]$. Since $J$ preserves the measure and maps $K$ to itself, conditional expectation on $K$ commutes with $J$. Thus the retained score is the squared ordinary $L^2$ norm of $(R-R\circ J)/2$. Two orthogonal decompositions give

$$
2L_t(1)-\mathrm{oddScore}
=\mathbb E|P-R|^2+\tfrac14\mathbb E|R+R\circ J|^2.
$$

The first term measures information lost outside the slab. The second measures the even part still present inside it. A bound on their sum by $(1-\varepsilon)2L_t(1)$ in the same slab would suffice. Bounding either term in isolation leaves the other uncontrolled.

## Related tests

The [earlier test](PairedWalls.md) used a time increment and two predictors. For the direct energy insertion [`unit_pair`](../../../lean/physics/yang-mills/CheckOnePair.lean) needs an excess $c/\sqrt t$ over half the unrestricted score at a single unit displacement. [`sector_rate_improved`](../../../lean/physics/yang-mills/CheckThreeReadingsValues.lean) then gives $m\ge20c^2/27$. [`sector_iff`](../../../lean/physics/yang-mills/CheckWallSector.lean), [`fits_iff`](../../../lean/physics/yang-mills/CheckSectorScore.lean) and [`peak_trial`](../../../lean/physics/yang-mills/CheckSectorTest.lean) eliminate detector optimization for that test. The odd detector proof above changes the support and symmetry conditions and allows any fixed positive fraction.

The standard checker runs from `lean` with `bash physics/yang-mills/check.sh ~/yang-mills-existence`. The scalar sharpness example can be built separately with `lake build math.WilsonFloorExample`.
