# A two-wall prediction test for the Wilson mass gap

For the later single-distance result and the remaining integral estimate, see [Three energy readings and a local test on Wilson walls](OddProjection.md).

**U18 remains open.** [`matched_of_paired`](../../../lean/physics/yang-mills/CheckPairedWallsValues.lean) proves a sufficient condition for the matched gap. The missing result is a uniform lower bound on how well two spatially reflected functions of the time walls predict two energy differences. The restriction on the predictors matters. Optimizing the two predictors independently removes the key sign constraint.

## The finite lattice question

Take one matched refinement for each compact simple gauge group. Fix one spatial axis and write $t=2+2n$. Let $f_j$ be the unit time increment of the energy insertion translated by the integer physical distance $j$ along the axis. At sites $0,d,2d$ take
$$
F=f_0-f_d,\qquad J=f_{2d}-f_d.
$$
Both have the same squared norm $S=2(V_n-R_n(d))$ in the time reflection form. Here $V_n$ is the reflected square of $f_0$ and $R_n(d)$ is its reflected pairing with $f_d$. In this paragraph all quantities are taken in one finite box.

For a continuous function $a$ of the two time walls, use the score
$$
Q(F,a)=2\operatorname{Re}\mathbb E[F\overline a]-\mathbb E[|a|^2].
$$
The best unrestricted wall score is $S$ for either target by [`best_score`](../../../lean/physics/yang-mills/CheckWallResponse.lean). Require $a,b$ to be reflected copies of one function supported on a half lattice in the spatial direction, allowing a translation of the reflection plane. The exact support and reflection conditions are [`Paired`](../../../lean/physics/yang-mills/CheckSideMirror.lean) and [`Fits`](../../../lean/physics/yang-mills/CheckPairScore.lean).

**Open estimate.** Find constants $D>0$ and $0<c\le1$ such that for every sufficiently large $n$ and every integer $d>0$ with $Dt\le d^2$ and $2d\le t+2$, there are cofinally many boxes admitting such a pair with
$$
\frac{Q(F,a)+Q(J,b)}{2}\ \ge\ \left(\frac12+c\right)S.
$$
The constants and axis can depend on the refinement. The predictors may depend on $n,d$, period and cutoff. For each $n,d$ one needs arbitrarily large periods admitting arbitrarily fine cutoffs. This is the order in [`PairedWalls`](../../../lean/physics/yang-mills/CheckPairedWalls.lean).

## Why it would suffice

1. [Spatial reflection](../../../lean/physics/yang-mills/CheckSideMirror.lean) preserves the Wilson law after the corresponding changes of coordinates. Reflection positivity gives $\operatorname{Re}\mathbb E[a\overline b]\ge0$. It supplies a sign, leaving the size of the scores open.
2. [`score_bound`](../../../lean/physics/yang-mills/CheckPairScore.lean) applies time reflection positivity to $2(a-b)-(1+c)(F-J)$ and $2c(a+b)-(1+c)(F+J)$. The score inequality and the sign give $\|F-J\|^2\le(4-4c^2)S$ in the time reflection form.
3. Put $\ell_n(s)=V_n-R_n(s)$ in the continuum. [`grid_twice`](../../../lean/physics/yang-mills/CheckPairedWalls.lean) and [`paired_doubling`](../../../lean/physics/yang-mills/CheckPairedWallsValues.lean) give $\ell_n(2d)\le(4-4c^2)\ell_n(d)$. Integer physical shifts double exactly on every cutoff. The proof takes the cutoff limit first and the period limit second.
4. [`dyadic_obstruction`](../../../lean/physics/yang-mills/CheckSpatialDoublingValues.lean) shows that zero energy rate would violate every fixed factor $0\le q<4$ at arbitrarily late times in this range. Thus the fixed improvement $4c^2$ implies positive rate.

For any natural number $k$ with $(1-c^2)^k<1/100$, [`quantitative_paired`](../../../lean/physics/yang-mills/CheckPairedWallsValues.lean) gives
$$
m\ \ge\ \delta=\frac{3}{20\,4^kD},\qquad
\operatorname{spec}(H_{\rm phys})\cap\left(0,\frac{\delta}{8{,}000{,}000}\right)=\varnothing .
$$
Here $m$ is the decay rate of the energy pair, which averages all vacuum sectors, and $H_{\rm phys}$ acts in [the selected one](../../WilsonChargeBound.md). The spectral bound uses the existing [energy-to-spectrum implication](../../../lean/physics/yang-mills/CheckMassRate.lean). No value of $c$ has been established for the required refinements.

## How to detect nearly quadratic growth

Write $Y$ for the centered axial energy pair and $h=-Y'''/Y''$. [`bendRate_limit`](../../../lean/physics/yang-mills/CheckBendRateValues.lean) gives $h(t)\to m$. There are arbitrarily late sampled times with $r h(r)\ge(19/20)(t+2)h(t)$ for every $r\ge t$. At these times the [weighted radial derivative](../../../lean/math/WilsonFluxDrop.lean) and [a common mean value point](../../../lean/math/WilsonBendRate.lean) give a [same-time negative response](../../../lean/physics/yang-mills/CheckStrongCrossingValues.lean) at some $0<s<t+2$ with
$$
\frac35 < \frac{s^2 h(t)}t < 12,\qquad R_n(s)<-\frac{V_n}{15000}.
$$
This also holds in all sufficiently late boxes at those fixed $n,s$. The reference signal is measured at the same time even when the signal decays rapidly.

Suppose $m<3/(20\,4^kD)$. Set $L=2^k$ and $d=\lfloor s/L\rfloor$. For sufficiently late such times, $d^2\ge Dt$. The upper bound $\ell_n(x)\le 2x^2h(t)V_n/t$ gives $\ell_n(d)\le24V_n/L^2$. A bound with factor $q$ at every doubling up to $Ld$ would give $\ell_n(Ld)\le V_n/4$ if $(q/4)^k<1/100$. The same upper bound makes the rounding loss $\ell_n(s-Ld)\le V_n/4$ since $0\le s-Ld<L$ and $h(t)/t\to0$. Reflection positivity gives $\ell_n(s)\le2\ell_n(Ld)+2\ell_n(s-Ld)\le V_n$, contradicting the strictly negative response. This is [`dyadic_threshold`](../../../lean/physics/yang-mills/CheckSpatialDoublingValues.lean).

## Why the radial argument alone stops

[`WilsonPowerBarrier`](../../../lean/math/WilsonPowerBarrier.lean) constructs the scalar data
$$
Y=r^{-8},\quad X=8r^{-9},\quad L=16r^{-10},\quad B=160r^{-11},\quad Z=640r^{-12}.
$$
They obey the radial differential identities, positivity and the Gram inequality in [`WilsonInvariant.Data`](../../../lean/math/WilsonInvariant.lean). Here $h=10/r$ decreases to zero. Every strict weighted drop at radii $0<x<y$ requires $5t^2<18y^2$. In particular, no fixed $D$ permits the [six-reading test](SpatialCrossing.md) within $y^2\le Dt$ at arbitrarily late times. This example only concerns the scalar assumptions. It supplies no Wilson realization.

A next step is to study the cost of restricting the optimal conditional wall predictor for $F$ to one spatial half of the walls and reflecting it for $J$. This requires a quantitative estimate on the joint Wilson law. Separate optimal scores and reflection positivity alone do not establish it.
