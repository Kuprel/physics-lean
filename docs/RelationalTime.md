# Can quantum probabilities tell time without timestamps?

[Research roadmap](RelationalRoadmap.md) · [Coupled motion and global clocks](CoupledGeometry.md)

**Yes, for a specified experiment.** Give each event three labelled
transition probabilities. No event has to carry a timestamp, a sequence
number or a distance from any other event. For a scalar Gaussian probe,
the numbers determine an order and an elapsed time on a regular branch.
They also determine the tidal force along that branch.

The [main theorem](../lean/math/ProbabilityClockTest.lean#L181) is an equivalence.
A consistency test on the records passes exactly when there is a **unique**
assignment of elapsed times compatible with the specified class of
evolutions. The test does not require a trial clock or a trial curvature.

## A clock hidden in a constant signal

In the unit-radius anti-de Sitter example the original probability is
[exactly $e^{-\pi}$ at every time](../lean/math/UntimedRadius.lean#L128).
Even an infinitely precise history of that one number shows no motion.
Now include two comparisons made with displaced inputs. Suppose that at
one event the probabilities are

$$
(p_0,p_q,p_p)=(e^{-\pi},e^{-3\pi},e^{-\pi(2-\sqrt3)}).
$$

Compute $c_i=-\log(p_i)/\pi$. Two differences give

$$
A=\frac{1+c_0-c_p}{2}=\frac{\sqrt3}{2},\qquad
B=\frac{c_q-c_0-1}{2}=\frac12.
$$

The [anti-de Sitter formula](../lean/math/UntimedRadius.lean#L47) gives
$L=|B|/\sqrt{1-A^2}=1$ and, on the branch around preparation,
$\tau=L\arctan(B/(LA))=\pi/6$. Neither $L$ nor a time label was
supplied. Lean [verifies this triple](../lean/math/UntimedRadius.lean#L133).

## What one record means

Prepare the same normalized Gaussian $\psi$ with three input settings.
The Weyl displacement $W(q,p)$ shifts position and momentum in fixed
units. Compare the evolved input with a momentum-shifted copy of the
evolved reference. At event $e$ the transition probability is

$$
p_{q,p}(e)=\left|\left\langle U_e W(q,p)\psi,\,
                      W(0,1)U_e\psi\right\rangle\right|^2.
$$

Use $(q,p)=(0,0),(1,0),(0,1)$ in that order. These are three comparisons
of unit states, each using the same evolution at the same event. An exact
probability requires an ensemble or an ideal model. One measurement
outcome does not supply a record.

For the quantization of the scalar Jacobi equation, the
[transition formula](../lean/math/JacobiReadout.lean#L108) gives

$$
-\frac{\log p_{q,p}}{\pi}=(B+q)^2+(A-p)^2 .
$$

These are squared distances to three fixed points in an auxiliary plane.
Taking differences gives the signed $A,B$ above. A record is valid exactly
when its three entries are positive and $c_0=A^2+B^2$.
The [redundancy check](../lean/math/JacobiReadout.lean#L49) implies all three
entries are at most one. A displacement convention supplies the signs.

## The clock and the tidal force from the same curve

For an arbitrary collection of records form two observable coordinates,

$$
x=\frac BA,\qquad y=\frac1A .
$$

On the branch containing the preparation, $A>0$. Sort events by $x$.
Repeated values must give the same $y$ and the same probabilities.
The clock and the scalar tidal coefficient are

$$
\boxed{\displaystyle
\tau(x)=\int_0^x \frac{dr}{y(r)^2},
\qquad
K(\tau(x))=y(x)^3\,\frac{d^2 y}{dx^2}(x).}
$$

Every derivative on the right is with respect to an observable ratio.
No timed sampling interval enters either formula. For instance, a
constant graph $y=1$ gives $\tau=x$ and $K=0$.

### Why this measures time

To check the interpretation, consider any candidate evolution with
$A''=-KA$, $B''=-KB$ in its own parameter. At preparation the values
are $(A,B)=(1,0)$ and the velocities are $(0,1)$. Hence the
[Wronskian](../lean/math/RelationalTime.lean#L52) $AB'-A'B$ stays equal to one.
It follows that

$$
\frac{d}{d\tau}\frac BA=\frac1{A^2}>0,
\qquad d\tau=A\,dB-B\,dA=A^2\,d(B/A).
$$

Elapsed time equals twice the signed area swept by the vector $(A,B)$
from preparation. This explains why knowing the entire curve on a branch
suffices even if its samples arrive out of order. Lean proves the
[ordering](../lean/math/RelationalTime.lean#L103), [elapsed time](../lean/math/RelationalTime.lean#L142)
and [tidal coefficient](../lean/math/ProbabilityClockTest.lean#L102) for every
compatible scalar evolution. Events with identical records receive the
same time.

### The converse

The [consistency conditions](../lean/math/ProbabilityClockTest.lean#L34) can be
checked without knowing a force law.

1. The observed $x$ values fill an open interval containing zero. The
   positive graph $y(x)$ reproduces every record with $A=1/y$, $B=x/y$.
2. The graph is twice continuously differentiable, with $y(0)=1$ and
   $dy/dx(0)=0$.
3. For a single evolution defined on the whole real line, the function
   taking $\tau(x)$ to $y^3 y''$ admits a continuous extension to the line.

The first two conditions suffice on [every smaller open interval](../lean/math/ProbabilityClock.lean#L148)
containing zero whose closure lies inside the observed interval. The
extension outside the observations is unconstrained by the data. A key
step is that any solution $J$ of the reconstructed equation satisfies
$y(x)J(\tau(x))=J(0)+xJ'(0)$. Applying this
[identity](../lean/math/ProbabilityClock.lean#L86) to both initial conditions
recovers the original probabilities through a unitary evolution.

These statements use an ideal continuum of records. With finitely many
readings of an unknown force, gaps in the curve leave the integral
undetermined in general. The constant-curvature example uses a stronger
model and avoids that requirement.

## Two transverse directions define a spacetime region

Use one scalar probe per transverse direction in a four-dimensional
plane wave with fixed axes and no mixed transverse term. Give the two
records the same event identifiers. Suppose each passes its own clock
test and each inferred force has a smooth extension. Then the **only
additional consistency condition** is

$$
\tau_1(e)=\tau_2(e)\qquad\text{for every event }e.
$$

The [metric theorem](../lean/math/UntimedPlane.lean#L120) gives a unique common affine
parameter $u(e)$ and metric components on every observed slice,

$$
g=2\,du\,dv+dX^2+dY^2-
 \bigl(K_1(u)X^2+K_2(u)Y^2\bigr)\,du^2 .
$$

Every pair of smooth force profiles admits a [common branch](../lean/math/UntimedPlane.lean#L137)
around preparation. Both forces can vary. The two probes supply their own
clocks. The [axis calculation](../lean/math/UntimedPlane.lean#L51) identifies both
forces with the curvature of the resulting metric. The underlying chart has
[Lorentzian signature](../lean/math/ProbabilityPlane.lean#L114) and a
[central null geodesic](../lean/math/ProbabilityPlane.lean#L95). The parameter $u$
is affine along that light ray. Proper time along a light ray vanishes.
The dimension, coordinate form, transverse frame, common event identifiers
and absence of mixing are assumed. The [earlier theorem](ProbabilityGeometry.md)
allows mixing but takes the parameter as input.
The [coupled reconstruction](CoupledGeometry.md) removes both restrictions
using ten probability comparisons per event. Overlapping experiments
with known shared events can extend the reconstruction across branches.

## Constant curvature and repeated readings

Along a [unit timelike geodesic](../lean/math/TimelikePacketScale.lean#L37)
in four-dimensional anti-de Sitter geometry, a transverse coefficient
equals $1/L^2$. In the corresponding scalar model

$$
A=\cos(\tau/L),\qquad B=L\sin(\tau/L),\qquad
\mathrm{Scal}=-12\frac{1-A^2}{B^2}.
$$

[One record with $B\ne0$](../lean/math/UntimedRadius.lean#L51) fixes the positive
radius and scalar curvature, even if its cycle is unknown. On
$-\pi/2<\tau/L<\pi/2$, the additional probability test is $A>0$ and
$A^2+(B/L)^2=1$ at every event with the same inferred $L$. With one
nondegenerate record, this is [equivalent](../lean/math/UntimedRadius.lean#L115)
to existence of a unique radius and time assignment on this branch.
The model is global as an oscillator. The construction of the timelike
geodesic in the spacetime chart is local.

A single oscillator repeats after $2\pi L$. A separate mathematical
extension assumes two simultaneous internal modes with relative rate
$\sqrt2$. Their cycle counts cannot differ by a common nonzero period.
The [six ideal probabilities](../lean/math/RelationalCycles.lean#L66) determine
all real elapsed times, even with $L$ unknown. This is a set-theoretic
inverse. The extra mode and its rate are additional assumptions.

There is a general limitation. For **any finite list of probabilities**,
however it depends on time, [arbitrarily distant times](../lean/math/RelationalCycles.lean#L88)
can have arbitrarily close lists. Compactness of the probability cube
suffices. With any fixed nonzero error tolerance, [no decoder](../lean/math/RelationalCycles.lean#L110)
has a uniform finite time-error bound over the whole future.

## What remains assumed

Preparation fixes the origin. Signed shifts fix an orientation. The
canonical velocity normalization sets the unit. If a common rate $r$ is
free, changing $(r,t)$ to $(r/c,ct)$ leaves readings unchanged for $c>0$,
[even for the two modes](../lean/math/RelationalCycles.lean#L75). The result
supplies no absolute second, thermodynamic arrow or universal chronology.
It assumes the probe family, the grouping of measurements into events and
the chosen branch. It leaves open backreaction and quantization of geometry.

Normalizing a plane curve by its determinant is classical
[centro-affine geometry](https://arxiv.org/pdf/1808.08454#page=2).
[Höhn, Smith and Lock](https://arxiv.org/abs/1912.00033) study quantum
dynamics relative to internal clocks. The contribution here is the
explicit connection between displaced Gaussian probabilities, the
consistency test, the unique inferred parameter and the metric in these
models. Publication priority has not been established.

## Verification

From the Lean project directory, run

~~~sh
lake build math.UntimedPlane math.RelationalCycles math.CoupledSource math.GlobalClock
lake env lean checks/CheckRelationalTime.lean
~~~

The [audit](../lean/checks/CheckRelationalTime.lean) checks every imported project
declaration for dependencies beyond Lean's standard axioms. It rejects
project axioms and imports from the physics, problems and checks trees.
The combined Lean 4.33.0 run checked 3,464 declarations including 2,632
proofs across 94 math modules. The only axioms used were `propext`,
`Classical.choice` and `Quot.sound`.
