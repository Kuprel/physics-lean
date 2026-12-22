# What a finite-height measurement can distinguish

Compare two ways to lose the same amount of charge. A single probe
removes $a+b$ units. A pair removes $a$ and then $b$. Use both paths
on incoming charges $k$ and $l$ at one rank $N$.

Let $x,y,z,w$ be the four **complex amplitudes**, arranged as

| Incoming charge | One emission | Two emissions |
|---|---|---|
| $k$ | $x$ | $y$ |
| $l$ | $z$ | $w$ |

Write $D=xw-yz$ and $R=xw/(yz)$. Both paths include the full
intermediate quantum state. No observation selects an intermediate
column. The table below uses $h$ for height in oscillator coordinates
to distinguish it from the amplitude $y$. The Lean variable for this
height is `y`. The physical height convention is $h=\sqrt N\,Y$.

## Result

[Lean's comparison theorem](../lean/math/HeightForecast.lean) assumes
$a,b\ge2$, $a+b\le k<l\le N$ and neither final charge equal to one.

| Regime | What follows |
|---|---|
| Every positive height | The traceless matrix reading and the reduced quantum bulk reading [agree for every finite path](../lean/math/HeightPaths.lean). |
| Far-field limit at fixed rank | The [two products](../lean/math/HeightExperiment.lean) agree, so $D=0$ and $R=1$. |
| All sufficiently large finite heights | All four entries are nonzero, $D\ne0$, $\operatorname{Re} R>1$, and the direct path has a higher conditional probability at the smaller charge. |
| As $h\to\infty$ | $h^2(R-1)\to c>0$ and $h^2(\lvert R\rvert^2-1)\to 2c$. The calibrated difference $l-k$ can be [recovered from powers](../lean/math/HeightInference.lean). |

This proves that the far-field limit loses information. The proof
gives an eventual inequality. It leaves open how far towards the
plane the inequality persists. These statements use the quantum
oscillator and the associated bulk field. Extending a sharp classical
droplet or the one-vacancy rule on its own is a different problem.

## The rank-eight test

Take $N=8$, $k=6$, $l=8$, $a=b=2$. The paths are $[4]$ and $[2,2]$.
Lean gives $c=10981/1638$ and $Y^2(R-1)\to10981/13104$.
The [check file](../lean/checks/CheckHeight.lean) also tests the
missing endpoint at charge five.

The following **separate Python calculation** uses rational interval
arithmetic. From the repository root run
`python3 -B lean/finite_height.py`. It uses the Python standard library.
The values at $Y=1$ are rounded here. The script prints outward bounds.

| Incoming charge | Direct amplitude | Split amplitude |
|---|---:|---:|
| 6 | −0.007031680744 | +0.003047992445 |
| 8 | −0.003800486271 | +0.002438275220 |

At this height $-0.000005561320\le D\le-0.000005561319$ and
$1.480092354286\le R\le1.480092354287$. The same calculation gives
$R\approx1.088476832261$ at $h^2=64$ and $R\approx1.001631044123$
at $h^2=4096$. None of the decimal enclosures is an input to Lean.

The [program](../lean/finite_height.py) works in two different bases.
It constructs centered minors from traces with Newton's identities
and acts on them by the trace Laplacian recursion. Separately it
moves occupied orbitals with signs and projects away the center
oscillator after each emission. It compares **every ordered coefficient**
of the resulting radial moments before substituting the height.
For $u=h^2$ those moments are

$$
G_{j,r}(u)=\frac{1}{j!}\int_0^\infty e^{-x}x^j
                    \left(\frac{u}{u+x}\right)^r dx .
$$

To enclose $G_{0,1}$, divide the square of a Laguerre polynomial by
$x+u$. The integral of its square against $e^{-x}$ is checked to be
one, while $u/(u+x)$ lies in $[0,1]$. Polynomial division therefore
bounds the remaining unknown integral from both sides. The other
moments follow by integration by parts and the identity
$x=(x+u)-u$. This is an independent arithmetic check of the proposed
finite formulas. The program and the numerical enclosures have not
been verified by the Lean kernel.

## Why a separation appears

The finite probe has the window
$z^q(1+\lvert z\rvert^2/h^2)^{-q-2}$. For emission use the adjoint.
The [matrix rule](../lean/math/HeightPaths.lean) integrates the
trace occupation operator. Independently the bulk rule is characterized
by [horizontal derivatives of the bulk field](../lean/math/DropletReadout.lean).
The existing unitary intertwines these operators. This explains the
finite-height equality for every sequence in the reduced model.

1. Expand the bounded probe in inverse squared height. A
   [dominated convergence argument](../lean/math/HeightMoment.lean)
   gives the first variation on every polynomial test vector. It
   contributes one extra radial power and the factor $-(q+2)$.
2. On the alternating determinant the radial power weights the
   [original occupied orbital](../lean/math/HeightJet.lean) by its
   level plus one. [Commuting through the center subtraction](../lean/math/HeightRemove.lean)
   and [summing the surviving terms](../lean/math/HeightCoefficient.lean)
   gives a correction affine in the incoming charge.
3. For [two emissions](../lean/math/HeightSplit.lean) the first
   corrections add at charges $k$ and $k-a$. The
   [product of the two error vectors](../lean/math/HeightCross.lean)
   vanishes after multiplying by $h^2$. This is why the full
   intermediate state is permitted.
4. Write $v=1/N$ and
   $g_j=((1+v)^{j+1}-v^{j+1})/((1+v)((1+v)^{j-1}-v^{j-1}))$.
   The common terms cancel. What remains is
   $c=(l-k)((a+2)g_a+(b+2)g_b-(a+b+2)g_{a+b})$.
   Since $g_j$ is [positive and nonincreasing](../lean/math/HeightMonotone.lean)
   for $j\ge2$, this is strictly positive. The determinant has limit
   $h^2D\to c\,x_\infty w_\infty$, including its phase.

## Normalization

Divide the matrix element by the norm of the initial state, the norm
of the final state and the product of the light-state norms, one per
probe. This convention agrees with the [far-field word calculation](VacancyWords.md).
Independent nonzero complex gains for the rows and columns multiply
$D$ by their product and cancel in $R$. If any entry vanishes the
[guarded ratio](../lean/math/HeightPanel.lean) returns `none`.
Charge one is absent after the projection. A zero there is a convention
for a missing transition. The vacuum at charge zero remains allowed.

Squared amplitudes are strengths. To get conditional probabilities
for two distinguishable, calibrated outcomes with amplitudes $x,y$,
divide the two strengths by $\lvert x\rvert^2+\lvert y\rvert^2$.
Both zero gives no conditional trial. With a single zero the other
outcome is certain given detection. A coherent recombination instead
adds complex amplitudes before squaring. An absolute detection rate
would need a specified coupling and a normalized measurement including
failures to detect.
