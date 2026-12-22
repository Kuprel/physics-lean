# How 48 probabilities can constrain both metric coefficients

[Research roadmap](RelationalRoadmap.md) · [Pressure and density](FiniteMatter.md) · [Twelve-probability example](TwelveProbabilities.md) · [Lean check](../lean/checks/CheckFiniteMetric.lean) · [Combined audit](audits/finite-metric-2026-12-19.json)

Imagine looking at a clock that only shows the position of one hand. After a long run there is no way to read off how many revolutions it made. We can still measure how far it fell behind a second hand advancing at its **last** rate. In this model that difference carries information about the distance light traveled through the radial geometry.

The [finite theorem](../lean/math/EventFortyEightErrors.lean) concerns an orbit in a static spherical spacetime with three space dimensions. Choose a target precision. With sufficiently close reference orbits, a sufficiently late image of a flash, and sufficiently precise probabilities, **48 selected entries** can constrain four quantities at once.

| Quantity at the subject | Meaning | Value in the [example](../lean/math/EventSpanHalo.lean) |
|---|---|---:|
| $r$ | Areal radius, so the orbit lies on a sphere of area $4\pi r^2$ | $20$ |
| $W$ | Time coefficient in the photon-orbit convention | $160$ |
| $\sin^2\alpha$ | Squared sine of the shadow's angular radius | $1/3$ |
| $H$ | Inverse radial coefficient, so the radial distance element is $dr/\sqrt H$ | $401/640$ |

These are the **true values** about which arbitrarily narrow bounds can be obtained. A single finite record has no asserted exact inverse. The proof supplies a positive simultaneous tolerance for all the inputs of a successful construction. It does not give a universal tolerance, a maximum image number or a numerical choice of 48 entries for that example.

## What the observers supply

Follow the [one-axis protocol](OneAxisSurvey.md#which-assumptions-remain). A circular free-fall receiver labels the radial arrival of a flash 0. Subsequent labels count the images traveling against its orbital motion. For each run, the receiver supplies two transition probabilities of a calibrated probe along the normal to the orbit. Each probability is a quantity to be estimated over repeated preparations.

| Receiver role | Runs, by start and end arrival | Entries per receiver | Receivers |
|---|---|---:|---:|
| Subject and one nearby orbit on each side | $0\to 1$, $j\to j+1$, $0\to j$, $0\to j+1$ | 8 | 3 |
| Two reference orbits for each of these three | $0\to 1$, $j\to j+1$ | 4 | 6 |

The three main orbits use a common emission radius. Its value and the receiver radii are absent from the input. The first two runs and the reference orbits give the [twelve-entry calculation](TwelveProbabilities.md) at each main station. The long runs add information about the radial distance. We need the arrival order and index $j$, even though the intervening gaps need no probability readings. There are at most nine receivers. Locating adequate references in a dense family can take further observations.

## Keeping track of the cycles

A short run gives its phase $\theta_i$ in radians with $0<\theta_i<\pi$. Define $\Theta_j=\sum_{i<j}\theta_i$. A long run only gives $C_j=\cos\Theta_j$ through the probability ratio. A second long run ending one image later provides the [missing sine](../lean/math/EventSpanPair.lean).

$$
\sin\Theta_j=\frac{C_j\cos\theta_j-C_{j+1}}{\sin\theta_j}.
$$

This determines the cosine of $L_j=j\theta_j-\Theta_j$. The successive short phases increase, so $L_j\ge 0$. The following test gives $L_j<\pi$, making the inverse cosine unambiguous even when $\Theta_j$ spans many cycles.

Let $x=\theta_0/(2\pi)$ and let $t>0$ be a certified lower bound on the ratio $m$ of photon-orbit angular speed to receiver angular speed. The [data test](../lean/math/EventSpanPacket.lean) obtains this bound from the short runs. Define

$$
C=\frac{(1-x)^2-(tx)^2}{2tx}.
$$

When $2C\le 1+t$, the [error estimate](../lean/math/EventSpanBudget.lean) for $j>0$ is

$$
0<B-\frac{L_j}{\theta_j}\le\frac{C^2}{txj}.
$$

Here $B$ is the accumulated optical phase deficit in turns for a limiting ray. For the existence theorem a [sufficient condition](../lean/math/EventSpanBranch.lean) at the subject is $B+1/m<1$. The proof checks it in the example. It then persists at nearby main orbits. To check a particular finite report one uses the data test above.

## From a phase difference to radial distance

Use the [spherical assumptions](OneAxisSurvey.md#which-assumptions-remain). Write $b=F'(p)$ at the squared photon radius $p$, $W(r^2)=F(r^2)/b$ and $H(r)=D(r)F(r^2)$. In these variables, define

$$
M(r)=\frac{1}{\sqrt{bD(r)}},\qquad
J(r)=r^2\left(1+\sqrt{1-W(r^2)/r^2}\right),\qquad
2\pi B(r)=\int_s^r\frac{M(u)}{J(u)}\,du.
$$

Subtract the values of $2\pi B$ at two receivers. Everything from the unknown common source $s$ up to the nearer receiver cancels. The remaining difference divided by the radius difference is a secant slope $S_{ab}$, the average of $M/J$ between the receivers $a$ and $b$.

Assume $D$ is nonincreasing outside the photon sphere. A [radial null energy inequality](../lean/math/EventSpanRadial.lean) suffices. Then $M$ is nondecreasing and the optical geometry makes $J$ nondecreasing. For three ordered main orbits $a,b,c$ we get the [two bounds](../lean/math/EventSpanSecant.lean)

$$
J(r_a) S_{ab}\le M(r_b)\le J(r_c) S_{bc},\qquad
H(r_b)=\frac{W(r_b^2)}{M(r_b)^2}.
$$

As the neighboring radii approach the subject, the bounds on $M$ converge to the same number. For any chosen open target, the proof first finds neighbors that suffice, then controls the errors in the data at those fixed radii. Dividing by small radius differences can amplify the errors. This explains why the input precision may have to improve as the neighbors get closer.

## Scope of the claim

The [soundness theorem](../lean/math/EventFortyEight.lean) applies to **every compatible realization** passing the test, including alternative radial profiles and unknown common source radii. The [stability theorem](../lean/math/EventFortyEightErrors.lean) quantifies over all 48 entries simultaneously. The example uses $F(r^2)=(r-5)/(r+4)$, $D(r)=1+1/r^2$, a source at radius 6 and a subject at 20. The reference family can omit radius 20 altogether. The subject still supplies its own eight entries.

The [complete survey](OneAxisSurvey.md#recovering-an-outer-metric) recovers the two functions without the extra monotonicity condition. It requires dense orbits with complete histories. Here the number of selected entries stays fixed while the observations, precision and target can change. The derivation assumes the forward geometry class, the ray and probe laws, calibration and image identification. It leaves the microscopic origin of the source, the feasibility of these measurements and the black hole state count open.
