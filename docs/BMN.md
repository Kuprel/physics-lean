# Two traveling waves and two excitations on a trace

Do interactions change the energy by the same amount on the two sides?
For the reduced systems below, **the first two coefficients agree, and
so does their first correction in inverse charge**. The relevant Lean
statements are [two_loop_match](../lean/math/BMNMatch.lean) and
[curvature_match](../lean/math/BMNCurvature.lean).

Imagine a ring of $J$ background letters with two identical marked
letters inserted. Local interactions swap nearby letters. Separately,
consider a rotating string on a sphere. Put one wave on the string in
each direction. We compare the change in the energy of this pair.
The free energy above charge $J$ is two in both descriptions.

Let $n\ge1$ be the mode number, $\lambda$ the 't Hooft coupling and
$g=\lambda/J^2$. $J$ is a charge. $N$ would be the gauge group rank,
which has already been taken large in the planar operator.

| Energy above the free pair | Particle calculation | String calculation |
|---|---|---|
| Coefficient of $g$ at large $J$ | $n^2$ | $n^2$ |
| Coefficient of $g^2$ at large $J$ | $-n^4/4$ | $-n^4/4$ |
| Coefficient of $g/J$ | $-2n^2$ | $-2n^2$ |
| Coefficient of $g^2/J$ | $0$ after cancellation | $0$ |

At $n=1$ this gives $g-g^2/4$ and the first curvature correction
$-2g/J$. Changing the interaction rule at adjacent letters would
change the last row. This is a theoretical comparison of two calculations.
It is a restricted instance of a known BMN test of AdS/CFT.

## What is assumed

* **Particle side.** Take the planar one- and two-loop scalar interaction
  densities of [Loebbert, Nandan, Sieg, Wilhelm and Yang, equations
  2.28 and 3.15](https://arxiv.org/pdf/1504.06323). They compute these
  operators from form factors. Lean starts with their permutation rules.
  It does not perform the quantum field theory loop integrals.
* **String side.** Use the product geometry with common radius $R$,
  the bosonic light-cone action and oscillator quantization as in
  [Berenstein, Maldacena and Nastase, sections 2 and 3](https://arxiv.org/abs/hep-th/0202021).
  For the curvature term take the uniform gauge constraints of
  [Arutyunov and Frolov, section 2](https://arxiv.org/abs/hep-th/0411089)
  at the center of AdS. Keep a single circular polarization on the
  sphere and use normal ordering.
* **Identification.** Compare the two marked letters to modes $+n,-n$,
  identify the charge $J$ and use $R^4/\alpha'^2=\lambda$. The
  [rescaling](../lean/math/BMNUnits.lean) gives $g$ on the string with
  leading longitudinal momentum $J/R^2$. The dictionary is physical
  input. No equality of energy shifts is an input.

The established calculations to compare against are
[Beisert, Kristjansen and Staudacher, section 5](https://arxiv.org/abs/hep-th/0303060)
and [McLoughlin and Swanson, equations 2.9 and 3.12](https://arxiv.org/abs/hep-th/0407240).
The contribution here is the checked derivation within the stated
models, including quantitative errors and a test of the contact term.

## From local swaps to an energy level

[Exchange](../lean/math/BMNExchange.lean) takes the adjacent operator
$2(I-P)$ and the three-site density
$-2(PQ+QP-3P-3Q+4I)$, where $P,Q$ swap consecutive pairs.
There are just two types of letter. The three-site action therefore
reduces to swaps at distances one and two.

On a ring of length $J+2$, each [cyclic pair](../lean/math/BMNRing.lean)
has a unique representation by a vector $u_p$, where $p$ is the
number of intervening background letters and $u_{J-p}=u_p$.
Write $K_d u$ for the sum of $u_p-u_{p\pm d}$ over destinations still
in $[0,J]$. The [reduction](../lean/math/BMNTrace.lean) gives

$$
H(t)=t H_1+t^2 H_2,\qquad t=\lambda/(16\pi^2),\qquad
H_1=4K_1,\quad H_2=-16K_1+4K_2.
$$

With $D$ the projection onto the endpoints, the
[contact identity](../lean/math/BMNContact.lean) is
$H_2=-(H_1^2+H_1 D H_1)/4$. The endpoints represent adjacent marks.

For $\theta=\pi n/(J+1)$ and $2n\le J$ the mode
$v_p=\cos((2p-J)\theta)$ has [one-loop eigenvalue](../lean/math/BMNMode.lean)
$16\sin^2\theta$. The endpoint term can mix modes.
[Differentiating](../lean/math/BMNTangent.lean) the standing wave
equation gives a [correction](../lean/math/BMNPerturb.lean) $w$.
The trial vector $v+tw$ has an [exact residual](../lean/math/BMNTrial.lean)
of the form $t^3 d$. The [spectral bound](../lean/math/BMNLevels.lean)
on the symmetric subspace turns that residual into a statement about
a true energy of the truncated Hamiltonian.

Write $A_J$ and $B_J$ for the linear and quadratic coefficients in $g$.
For each $J\ge2$ with $2n\le J$, [actual_bound](../lean/math/BMNUnits.lean)
gives a positive window and an explicit constant $C_{J,n}$ with a level
$E$ satisfying

$$
\begin{aligned}
A_J&=\frac{J^2}{\pi^2}\sin^2\theta,\\
B_J&=-A_J^2\left(\frac14+\frac{\cos^2\theta}{J+1}\right),\\
|E-gA_J-g^2 B_J|&\le C_{J,n}|g|^3 .
\end{aligned}
$$

The bound controls the spectrum of the stated two-loop operator.
Uncomputed higher-loop operators have their own errors.
As a small independent test, the [four-letter problem](../lean/math/BMNExample.lean)
has exactly the possible shifts $0$ and $12t-48t^2$ for every real $t$.

## From geometry to the string calculation

The [metric limit](../lean/math/BMNGeometry.lean) zooms in on a null
orbit in $\mathrm{AdS}_5\times S^5$. With the rescaled spatial coordinate
$\sigma$ of period $2\pi$, the transverse action integrates
$(\dot X^2-gX'^2-X^2)/2$. Lean [differentiates the action](../lean/math/BMNAction.lean)
on a finite cylinder and [integrates by parts](../lean/math/BMNVariation.lean).
Periodic variations vanish at both time endpoints. A cosine wave
passes every such variation exactly when $\omega^2=1+gn^2$.

[Quantization](../lean/math/BMNQuantum.lean) uses the square-summable
occupation space. Opposite momenta require equal counts in the two
modes. The [least positive energy](../lean/math/BMNPair.lean) there is
$2\sqrt{1+gn^2}$. For $g\ge0$ the [string remainder](../lean/math/BMNString.lean)
satisfies

$$
0\le 2\sqrt{1+gn^2}-2-gn^2+g^2n^4/4\le g^3 n^6/8 .
$$

### The first effect of curvature

The [sphere metric](../lean/math/BMNSphereChart.lean) comes from the
embedding in six Euclidean dimensions. Fix global time and uniform
angular momentum density $J$. Solving the [two constraints](../lean/math/BMNSphereConstraints.lean)
gives the energy density on the positive branch. Set $z=1/J$,
rescale the four transverse coordinates and momenta canonically, and
write $u=y^2$, $v=p^2$, $w=y'^2$, $c=p\cdot y'$. After subtracting $J$,
the [first two terms](../lean/math/BMNSphereExpansion.lean) are
$H_0+zH_4$ with

$$
H_0=(u+v+gw)/2,\qquad
H_4=u^2/8-guw/2-(v+gw)^2/8+gc^2/2 .
$$

The two [rotating waves](../lean/math/BMNSphereMotion.lean) have
independent phases $\phi,\psi$ and amplitudes $a,b$. Integrating
the [canonical one-form](../lean/math/BMNSphereActions.lean) gives
$a^2\,d\phi+b^2\,d\psi$. Thus the two actions are $L=a^2,R'=b^2$.
Lean justifies [differentiating the spatial average](../lean/math/BMNSphereIntegral.lean)
of the exact energy. With $x=gn^2$, the [averaged derivative](../lean/math/BMNSphereSymbol.lean)
is independent of both phases and of time,

$$
-\frac{x}{2(1+x)}(L^2+{R'}^2)-2x L R' .
$$

[Normal ordering](../lean/math/BMNSphereOrder.lean) puts the creation
operators on the left. Two annihilations of the same mode give a
count $m(m-1)$, while one of each gives $m_+m_-$. In the state
$(m_+,m_-)=(1,1)$ only the mixed term survives. The
[response](../lean/math/BMNSphereExtraction.lean) is therefore
$-2gn^2$ at first order in $1/J$.

## What the comparison can detect

The [rates](../lean/math/BMNLimits.lean) give the next targets for
an independent string calculation,

$$
\begin{aligned}
A_J &= n^2-\frac{2n^2}{J}
  +\frac{n^2(3-\pi^2 n^2/3)}{J^2}+o(J^{-2}),\\
B_J &=-\frac{n^4}{4}
  +\frac{n^4(5/2+\pi^2n^2/6)}{J^2}+o(J^{-2}).
\end{aligned}
$$

If $H_2$ were replaced by $-H_1^2/4$, the second coefficient would be
$-A_J^2/4$ and its error would start at $+n^4/J$. The
[comparison](../lean/math/BMNCurvature.lean) proves this alternative
fails. Thus the test is sensitive to a change in the local interaction.

**Order of limits matters.** On the particle side extract two
coefficients at each fixed $J$, then take $J$ large at fixed $n$.
On the string side the first curvature coefficient comes from the
large-charge expansion at fixed $g$. They agree to the displayed
orders. No uniform interchange of limits or all-coupling result
follows. The $1/J^2$ targets above come from the particle calculation.

The [Lean checks](../lean/checks/CheckBMN.lean) include the first
harmonic and the four-letter spectrum. The [pair scattering calculation](BMNModes.md)
extends this projection to a finite band in the same polarization.
It compares the matrices, time evolution and outgoing probabilities,
and identifies a high-mode obstruction. Full interacting type IIB
string theory, finite-rank gauge dynamics and the
[U23 dictionary](U23Roadmap.md) remain open.
