# Maxwell evolution in a moving energy frame

Write the metric in coordinates orthogonal to the time slices as
$\lambda(dt^2-h)$ with $\lambda>0$. Here $h$ is the positive optical
spatial metric. Take a smooth invertible $3\times3$ matrix $Z$, with
inverse $W$, and put

$$
G=Z^T Z,\qquad h=(\det Z)^{-2}G,\qquad
h^{-1}=(\det Z)^2 WW^T.
$$

[The metric calculation](../../../math/MaxwellOpticalMetric.lean)
gives $G=h/\sqrt{\det h}$. Conversely any smooth positive $h$ admits
such a local frame by factoring $h/\sqrt{\det h}$.

## Evolution

Use electric and magnetic flux densities $D,B$. The corresponding
spatial covectors are $GD,GB$. For the spatial current density $j$
the equations are

$$
\partial_t D=\operatorname{curl}(GB)-j,\qquad
\partial_t B=-\operatorname{curl}(GD).
$$

In variables $X=ZD,\ Y=ZB$, the upper off-diagonal principal block for
the covector $\xi$ sends $v$ to $Z(\xi\times Z^Tv)$. It is skew, so
putting its negative in the other off-diagonal block gives a symmetric
matrix. Its [quadratic form](../../../math/MaxwellPrincipal.lean) is
bounded in absolute value by

$$
|\det Z|\,|W^T\xi| \left(|X|^2+|Y|^2\right)
=\sqrt{\xi^T h^{-1}\xi}\left(|X|^2+|Y|^2\right).
$$

[Time derivatives of $W$](../../../math/MaxwellMovingFrame.lean)
and [spatial derivatives of $Z$](../../../math/MaxwellCurlFrame.lean)
contribute to the zeroth-order matrix.
[Frame.evolution_iff](../../../math/MaxwellSymmetricSystem.lean)
proves both directions of the change of variables with all these terms.

## Constraint propagation

The charge density $\rho$ obeys $\partial_t\rho+\operatorname{div}j=0$.
Taking divergences puts every metric derivative inside a curl, so
$\operatorname{div}D-\rho$ and $\operatorname{div}B$ are constant
along the time coordinate lines. [Evolution.propagate](../../../math/CurvedGauss.lean)
proves that the full equations hold exactly when the source is conserved
and the two Gauss laws hold on the chosen slice. It reuses the
[flat problem's admissibility predicate](../../../math/MaxwellCauchy.lean)
on the densitized fields.
