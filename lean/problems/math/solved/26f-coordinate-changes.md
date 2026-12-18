# Compatibility on overlaps

Suppose $x'=\phi(x)$ is a spatial coordinate transition in an orthogonal
time splitting. Put $J=D\phi$ and $\sigma=\operatorname{sign}(\det J)$.
With the primed quantities evaluated at $(t,\phi(x))$, the gluing laws are
$$
 h=J^T h'J,\quad B=\operatorname{adj}(J)B',\quad
 D=\sigma\operatorname{adj}(J)D',\quad j=\sigma\operatorname{adj}(J)j'.
$$

[The local frame calculation](../../../math/MaxwellJets.lean) holds at a
single point where the fields are smooth. [Differentiating the transition](../../../math/MaxwellJacobian.lean)
and [pulling back a covector](../../../math/MaxwellPullback.lean) give
$$
 \operatorname{curl}(J^T u'\circ\phi)
   =\operatorname{adj}(J)(\operatorname{curl} u')\circ\phi .
$$
The second derivative terms vanish by equality of the mixed partials.
The adjugate is time independent, so the time derivative of a flux
transforms by the same matrix as the flux.

[The metric determinant](../../../math/MaxwellOrientation.lean) gives the
sign in $G\operatorname{adj}(J)=\sigma J^T G'$. It follows that the
reconstructed field transforms as $F=L^T F'L$, $L=\operatorname{diag}(1,J)$.
The sign is locally constant even if different components of an overlap
give different signs.

[`naturality`](../../../math/MaxwellNaturality.lean) now transfers smoothness
and both evolution equations to the new coordinates. There is no hypothesis
identifying solutions on different charts. The proof uses only the
displayed transition rules and smoothness of the coordinate change.
