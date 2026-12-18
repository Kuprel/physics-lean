# Dispersion from a higher-gradient Hamiltonian

In Fourier variables let $p$ be the spatial momentum magnitude, $s>0$
the squared scale and $0\le r\le1$ a regulator. For either normalized
transverse tensor mode the [Hamiltonian](../../../math/DispersiveOscillator.lean)
is
$$
 \mathcal H=\tfrac12\left(y^2+(px)^2+s(p^2x)^2+r s^2(p^3x)^2\right).
$$
Its derivatives give $\dot x=y$ and
$\dot y=-(p^2+s p^4+r s^2p^6)x$. For $p>0$ the unique positive
frequency is $\omega=p\sqrt{1+q+r q^2}$, $q=s p^2$.
The coordinate $z=(\omega x+i y)/\sqrt{2\omega}$ has
$\mathcal H=\omega|z|^2$ and evolves by $e^{-it\omega}$.

[`cutoff_iff`](../../../math/DispersiveCutoffs.lean) identifies the
condition $rq\le 1$ with $p\le L$ at $r=1/(sL^2)$ for $L>0$ and
$sL^2\ge1$. At $r=0$ all $p>0$ are included. For each fixed $p$ the
cutoff frequency tends to the unregulated one as $L$ tends to infinity.

All regulators keep the region $0<q\le1/2$. There
$$
  \omega^2/p^2-1-q=r q^2 .
$$
Consequently $\alpha=1$ and $C=1$ work throughout this common interval.
The coefficient also follows by taking the limit of
$(\omega^2/p^2-1)/q$ at zero. The error bound is sharp at $r=1$.
