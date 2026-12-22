# Clocks and light with two independent metric functions

[Roadmap](RelationalRoadmap.md) · [Clocks alone](ClocksOnly.md) · [Light intervals](FlashClocks.md) · [Interactive shell](../relational/OrbitSurvey.html)

Can we distinguish the functions that convert a coordinate increment into a distance or a duration? In static spherical geometry the answer depends on the available observations. There are several choices of observations. A stronger assumption about matter can replace a whole series of optical measurements.

| Observation at each site | Extra assumptions | What follows |
|---|---|---|
| One usable table, the longer limiting arrival interval and a shadow radius | A single admissible circular laboratory | Both metric coefficients at that site, the normalized derivative of the time coefficient and the opposite interval |
| An infinite set of tables triggered by successive arrivals with the motion | Dense sites, one fixed initial orientation at each site | Outer metric and effective source, including a test of radial null energy. No angular input or energy inequality is needed for the reconstruction. |
| [Two probabilities per gap on a single axis](OneAxisSurvey.md) against the motion | Dense sites, alignment at radial arrival, common unknown source radius | Outer metric, source and an omitted receiver prediction without an energy or mass estimate |
| One usable local table with no optical data | Dense sites, dominant energy, finite mass and continuous second derivative outside the photon sphere | [Outer metric, source and optical predictions](ClocksOnly.md), even for an omitted site |

In these cases the metric is recovered in areal radius, up to a fixed normalization of static time. The [admissible profiles](ClocksOnly.md#assumptions-and-coordinates) constrain the geometry. We do not infer spherical symmetry from an arbitrary collection of probabilities.

## Why the older decoder still works

Let $x=r^2$, $A=F'$, $J=F''$, $Q=F-xA$ and $b=A(p)$ at the photon sphere. The metric is

$$
ds^2=-F\,dt^2+\frac{dr^2}{d(r)F}+r^2d\Omega^2 .
$$

In the [local connection and curvature](../lean/math/EventRadialJet.lean), terms involving $e=d'(r)/2$ appear. The combination probed along a [circular freely falling frame](../lean/math/EventRadialTides.lean) cancels those terms. The effective local parameters in the tidal calculation are $dF,dA,d(A+2xJ)$. They are values at one site. Differentiating $dF$ as if it were the lapse would introduce spurious terms.

The [site construction](../lean/math/EventRadialSite.lean) requires $dQ<1$ so the three tides are strictly ordered. Under dominant energy this [follows from the mass bound](../lean/math/EventRadialMass.lean). Without the energy hypothesis it is required at the measured sites.

## One clock with optical inputs

For a [usable table](ClocksLight.md#recovering-the-clock), read $\bar a=dA$, $\bar q=dQ$ and $v=\bar a/\bar q$. Given the longer limiting proper gap $C$ and measured $S=\sin^2\alpha$, the [local inverse](../lean/math/EventRadialInverse.lean) is

$$
D=(1/C+\sqrt v/\pi)^{-1},\qquad
x=\frac{CD}{4\pi^2 S},\qquad
k=\left(\sqrt{\bar a}+\frac{2\pi\sqrt{\bar q}}{C}\right)^2 .
$$

The [light calculation](FlashClocks.md) gives $k=db$. Thus

$$
H=\bar q+x\bar a=dF,\qquad W=H/k=F/b,\qquad \bar a/k=A/b .
$$

The radial pressure times the squared radius and coupling is $P=H+2x\bar a-1$. A single site has no access through these equations to $d'$. This leaves the density and transverse pressure undetermined there without additional data.

## One winding direction at a dense set of sites

A laboratory starts a fresh probe at one arrival and ends it at the next arrival in the same direction. Keep one such direction, with the motion. Each site supplies an unordered set of distinct probability tables. Inside a set, the same initial frame is used for the genuine records. The set may omit any number of records and contain finitely many spurious ones, provided infinitely many distinct genuine records remain. Pairing nonconsecutive arrivals would change the experiment.

[Analyticity and strict growth](../lean/math/EventGateClock.lean) show that only finitely many of these tables can fail the usability test, even if the limiting table itself is singular. [Limits after discarding finite subsets](../lean/math/EventGateTables.lean) give $C,\bar a,\bar q$ without ordering the tables, reading external timestamps or knowing their winding indices. This is an infinite-data result. It imposes no bound on an arbitrary finite prefix of bad records.

At site $i$ form $k_i$ as above. The resulting [normalized tangent and crossing](../lean/math/EventEchoTangent.lean) are

$$
L_i(y)=\frac{\bar q_i+y\bar a_i}{k_i},\qquad
z_i=\frac{\bar q_i}{k_i-\bar a_i},\qquad p<z_i<x_i .
$$

Here $z_i$ means the crossing with the line $L(y)=y$. The vertical label in the [clock-only proof](ClocksOnly.md) is different. With dense coverage the [envelope theorem](../lean/math/EventEchoEnvelope.lean) yields

$$
p=\inf_i z_i,\qquad W(y)=\inf_i L_i(y)\quad(y\ge p).
$$

The unique contact point of $L_i$ with $W$ gives $x_i$. The predicted squared sine is $z_i/x_i$. Extend $k_i$ by continuity in the recovered radii and compute $H=kW$. [Both functions](../lean/math/EventEchoMetric.lean) then agree in any two fits, as do the recovered locations.

## An energy condition on the observations

For the mixed Einstein tensor multiplied by $r^2$, use $(-\rho,P,T,T)$ with

$$
P=d(F+2xA)-1,\qquad
\rho=-P-2reF,\qquad
T=dx(3A+2xJ)+er(F+xA).
$$

[The derivative calculation](../lean/math/EventEchoSource.lean) recovers the three entries from the normalized functions, using derivatives from the outside at the photon sphere. Because $F>0$ there, $\rho+P\ge0$ is equivalent to $d'\le0$. The crossing $z_i$ increases strictly with radius. Therefore the [radial null energy test](../lean/math/EventEchoEnergy.lean) is an equivalence on the recovered region,

$$
\rho+P\ge0\ \text{at every}\ r\ge\sqrt p
\quad\Longleftrightarrow\quad
\forall i,j,\ z_i<z_j\ \Longrightarrow\ k_j\le k_i.
$$

A single reversed pair contradicts the radial null inequality within this model. The converse uses dense coverage. Radial null energy alone does not imply all the dominant inequalities.

## An invisible shell

Can perfectly recovered outer geometry fix the inner zero? There is a family of dominant-energy exteriors with identical outer clocks and even identical outgoing arrival records from the displayed sources. Its value is that it passes stronger tests than matching the shadow alone.

Take $R\in[39/20,2]$, set $w_+=\max(w,0)$ and define

$$
Z_0(r)=(11/4-r)_+^3-2(21/8-r)_+^3+(5/2-r)_+^3,
\quad g=\frac{2-R}{(3/32)(21/8-R)} .
$$

Use [the following profile](../lean/math/EventShellProfile.lean),

$$
f(r)=F(r^2)=\frac{r-2+gZ_0(r)}r,\quad
Z=(rf)'=1+gZ_0',\quad V=Z'=gZ_0'',\qquad d=1/Z .
$$

The [second derivative](../lean/math/EventShellShape.lean) is a nonnegative triangular function supported on $[5/2,11/4]$. The [source identities](../lean/math/EventShellMatter.lean) are

$$
P=0,\qquad \rho=\frac{rV f}{Z^2},\qquad
T=\frac{rV(Z-f)}{4Z^2}.
$$

On the support $f\ge1/5$ and $Z\le1$, so $0\le T\le\rho$. Outside the layer the stress vanishes. The [inner zero and photon sphere](../lean/math/EventShellProfile.lean) have radii $R$ and 3. From radius $11/4$ outward the geometry is exactly Schwarzschild with mass one.

* [Every local probe history and every angular threshold](../lean/math/EventShellOrbit.lean) outside radius 3 is unchanged.
* [All finite arrival gaps, both directions](../lean/math/EventShellHidden.lean) from sources $11/4\le s<3$ are unchanged. Rays from farther inside need not agree.
* [One common countable survey](../lean/math/EventShellSurvey.lean) of light-triggered tables and [one common survey of single tables](../lean/math/EventShellClocks.lean) each admit every area fraction in $[1521/1600,1]$ of $16\pi$. The upper bound is sharp.

This is a mathematical stress profile with unequal radial and transverse pressures. No particular microscopic material or dynamical stability has been proved. [Earlier work on equal shadows](https://arxiv.org/abs/2102.07034) treats optical degeneracy. The example here also imposes pointwise energy inequalities and equalities of the specified clock and arrival data. A microscopic calculation of entropy remains a separate goal.
