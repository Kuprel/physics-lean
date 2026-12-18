# 5. Heat balance with initial correlations

`capture-record-bound`

Let $\rho$ be a joint density matrix on a finite system and bath with
$\rho_B=\tau=e^{-\beta H}/Z$, where $H=H^*$ and
$Z=\operatorname{tr}e^{-\beta H}$. Write $\sigma=U\rho U^*$ for any
unitary $U$ and $Q=\operatorname{tr}H(\sigma_B-\tau)$ for heat into
the bath. Entropies are in nats.

Every eigenvalue of $\tau$ is strictly positive. In an eigenbasis of $H$
the scalar formula $\log(e^{-\beta E}/Z)=-\beta E-\log Z$ therefore gives
$\log\tau=-\beta H-(\log Z)I$. For every bath state $\eta$,

$$
D(\eta\Vert\tau)=-S(\eta)+\beta\operatorname{tr}(H\eta)+\log Z .
$$

Subtract the same equation at $\eta=\tau$ from that at $\eta=\sigma_B$.
The partition function cancels and

$$
\beta Q=S(\sigma_B)-S(\tau)+D(\sigma_B\Vert\tau).
$$

Since $S(\sigma)=S(\rho)$, expanding
$I(\rho)=S(\rho_S)+S(\rho_B)-S(\rho)$ gives the exact identity

$$
\beta Q=S(\rho_S)-S(\sigma_S)+I(\sigma)-I(\rho)+D(\sigma_B\Vert\tau).
$$

For a product input $I(\rho)=0$. Subadditivity gives $I(\sigma)\ge0$,
with equality precisely at $\sigma=\sigma_S\otimes\sigma_B$. Klein's
inequality gives $D(\sigma_B\Vert\tau)\ge0$, with equality precisely at
$\sigma_B=\tau$. The heat bound is attained if and only if
$\sigma=\sigma_S\otimes\tau$. No division by $\beta$ was used, so the
identity and the scaled inequality include $\beta=0$.

## Lean

[GibbsBalance](../../../math/GibbsBalance.lean) proves positivity,
normalization and the logarithm formula directly for an arbitrary
Hermitian matrix. Its theorems `relative`, `balance` and `sharp` use
the full support of the exponential reference. The diagonal version is
in [PureHeatBalance](../../../math/PureHeatBalance.lean).
