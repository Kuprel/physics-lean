# Where the Wilson energy response first changes sign

The [three-reading test](OddProjection.md) uses fixed spatial displacements to recover the energy rate and gives a sufficient condition based on local wall data.

**U18 remains open.** For any given matched Wilson refinement, the response becomes negative before $\sqrt{9/10}(t+2)$ on every spatial axis at each sampled time, in sufficiently late boxes. At arbitrarily late times a negative reading before $t+2$ has magnitude greater than $V_n/15000$ at the same time. A nonpositive response within $C\sqrt t$ for fixed $C$ at arbitrarily late times would give a positive energy rate. The [paired wall test](PairedWalls.md) gives a different sufficient condition using finite lattice predictions.

## What the test measures

Fix a [matched model](../../../lean/physics/yang-mills/CheckMatched.lean). Write $t=2+2n$, $F_n$ for the unit time difference of the energy insertion, $V_n$ for its reflected square, and $R_n(z)$ for the reflected pairing with a copy displaced by the physical spatial vector $z$. In Lean these are `stamp`, `insertionDelta`, `reading` and `response` with `offset`. All readings in a comparison use the same box and cutoff. The lattice rounds the physical coordinates.

The order in `lateBoxes` is cutoff first, physical period second and separation last. A cofinal test asks for arbitrarily large separations, then arbitrarily large periods at each such separation, then arbitrarily fine cutoffs. A single simultaneous sequence of larger boxes need not suffice.

| Lean result | What it proves |
| --- | --- |
| [`cone_margin`](../../../lean/physics/yang-mills/CheckFluxDropValues.lean) | For $y=\sqrt{9/10}(t+2)$ there is a reading at $0<s<y$ below $-V_j/351$, where $j$ rounds $\sqrt{(t+2)^2+y^2}$ up to the even time grid. |
| [`strong_boxes`](../../../lean/physics/yang-mills/CheckStrongCrossingValues.lean) | For arbitrarily late $n$, a reading at $0<s<t+2$ lies below $-V_n/15000$. If $m=0$ such readings occur beyond every fixed multiple of $\sqrt t$. |
| [`box_margin`](../../../lean/physics/yang-mills/CheckLinearCrossingValues.lean) | For $t\ge20$ on each spatial axis there is an $s\in(0,32t)$ with $R_n(s)<-2^{-29}V_j$ eventually in the two box limits. Here $j=\lfloor(3n+2)/2\rfloor$ and $3t/2\le t_j\le3t/2+1$. The later reading may be much smaller than $V_n$. |
| [`profile_uniform`](../../../lean/physics/yang-mills/CheckSpatialUniformValues.lean) | For every finite $D$, the normalized response converges to the profile below uniformly over $\|z\|^2\le Dt$. The observing position may depend on the box. |
| [`rate_from_first`](../../../lean/physics/yang-mills/CheckFirstZeroValues.lean) | The location of the first nonpositive reading determines the energy rate, including the case of rate zero. |
| [`gap_of_crossing` and `matched_of_crossing`](../../../lean/physics/yang-mills/CheckFirstZeroValues.lean) | A cofinal crossing within $\sqrt{Dt}$ yields an explicit spectral gap. One successful matched refinement for each compact simple group suffices. |

## Exact spatial profile

Let $m$ be `energyRate`, the exponential rate of the centered axial energy pair. Define

$$
P(u)=\left(1-\frac{2u}{3}+\frac{u^2}{15}\right)e^{-u/2}.
$$

By [the radial limit](../../../lean/math/WilsonDiffusion.lean) and [the increment limit](../../../lean/physics/yang-mills/CheckDiffusionValues.lean), uniformly on each bounded range of $\|z\|^2/t$,

$$
\frac{R_n(z)}{V_n}-P\left(m\frac{\|z\|^2}{t}\right)\longrightarrow0.
$$

The roots are $5\pm\sqrt{10}$. For $m>0$, every position with $3\le m\|z\|^2/t\le4$ eventually has response below $-V_n/20$. When $m=0$ the normalized response tends uniformly to one on every such bounded search region in $\|z\|^2/t$.

Let $D_*$ be the infimum of $\|z\|^2/t$ over nonpositive responses in the box. The linear search ensures this set is eventually nonempty. Its infimum handles half-open rounding cells. For $m>0$, $D_*\to(5-\sqrt{10})/m$. For $m=0$, $D_*\to\infty$. In both cases $(5-\sqrt{10})/D_*\to m$.

A cofinal nonpositive reading with $\|z\|^2\le Dt$ implies $m\ge(5-\sqrt{10})/D$. The existing [energy-to-spectrum bound](../../../lean/physics/yang-mills/CheckMassRate.lean) then excludes the open interval

$$
\left(0,\frac{5-\sqrt{10}}{8{,}000{,}000\,D}\right).
$$

The energy rate and the Hamiltonian gap are distinct quantities. The implication above is a lower bound on the latter. The rate belongs to an average over all vacuum sectors, the gap to [the selected sector](../../WilsonChargeBound.md).

## Why a sign change is unavoidable

[Rotation covariance](../../../lean/math/WilsonQuartic.lean) and [stress conservation](../../../lean/math/WilsonProfile.lean) determine the centered pair from its axial value $Y$. With spatial radius $s$, full radius $r=\sqrt{t^2+s^2}$ and $H(t,s)=Y(r)$, the pair is

$$
H+\frac35 s\,\partial_s H+\frac1{15}s^2\partial_s^2 H.
$$

The same identity holds after a second unit difference in $t$. Write $G$ for that difference of $H$ and $R$ for the resulting response. Then

$$
\partial_s(s^5 G)=s\,J,\qquad
J=s^3(5G+s\,\partial_s G),\qquad
\partial_s J=15s^2R.
$$

A drop in $s^5G$ forces $J<0$ somewhere. Since $J(0)=0$, it also forces $R<0$ somewhere. The [linear search proof](../../../lean/math/WilsonCrossing.lean) compares $s=t$ and $s=32t$ using the established inverse-sixth-power estimate and controls the margin by adding a constant before applying both mean value arguments.

## The sharp threshold for six axial readings

[`matched_of_radial_drop`](../../../lean/physics/yang-mills/CheckRadialDropValues.lean) proves that it suffices to find one matched refinement per group and a fixed finite $D$ such that, at arbitrarily large sampled times, two radii $0<x<y$ satisfy

$$
y^2\le Dt,\qquad y^5G(t,y)<x^5G(t,x).
$$

The radii may vary with time. For each of the two radii $s$, put $r_k=\sqrt{(t+k)^2+s^2}$. Then $G(t,s)=E(r_0)-2E(r_1)+E(r_2)$ uses the axial energy pair $E$ directly. The constant plateau cancels. [`cone_drop`](../../../lean/physics/yang-mills/CheckFluxDropValues.lean) supplies a drop with $y^2\le(9/10)(t+2)^2$ for every $n$.

[`drop_threshold` and `drop_above_threshold`](../../../lean/physics/yang-mills/CheckDropThreshold.lean) show that a cofinal drop at $y^2\le Dt$ implies $mD\ge5$, and $mD>5$ suffices for a drop at all sufficiently late times. The equality case is left open. The six-reading criterion thus excludes the interval $(0,5/(8{,}000{,}000D))$. For comparison, the first sign change has threshold $5-\sqrt{10}$. The [power-law example](../../../lean/math/WilsonPowerBarrier.lean) rules out deriving the required scale from the radial identities and Gram bound alone.

## Related checks

- [`boxWidth_limit`](../../../lean/physics/yang-mills/CheckWidthRateValues.lean) recovers $7m$ from the six-direction loss divided by the signal and multiplied by $t/s^2$ when $s>0$ and $s^2/t\to0$.
- [`wall_response_limit`](../../../lean/physics/yang-mills/CheckWallResponseValues.lean) gives the exact normalized optimal two-wall prediction score for $F_{n+2j}-qF_n$ as $(e^{-2mj}-q)^2$ in the ordered limit.
- [`plane_rate`](../../../lean/physics/yang-mills/CheckWallLagValues.lean) uses one spatial plane and a fixed time lag. [`array_rate`](../../../lean/physics/yang-mills/CheckWallArrayValues.lean) combines translated detectors. [`gradient_rate`](../../../lean/physics/yang-mills/CheckWallGradientValues.lean) gives $m\ge c/14$ from a positive normalized spatial difference estimate using equal-time detector correlations.

## Reproduction

From the `lean` directory, run `bash physics/yang-mills/check.sh ~/yang-mills-existence` with the November Wilson checkout. The checker builds against the public definitions and runs [the declaration audit](../../../lean/physics/yang-mills/CheckAudit.lean). The results assume a matched model wherever one is supplied. They neither construct a matched model nor establish positivity of its limiting energy rate.
