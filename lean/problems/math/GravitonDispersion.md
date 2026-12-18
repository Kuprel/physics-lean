# Dispersion in a free spin-two model

The [Lean theorem](../../math/GravitonDispersion.lean) constructs a free
Hamiltonian with a regulator-independent bound. It treats gravitons as
quanta of the [two transverse, traceless tensor modes](../../math/TensorHelicity.lean).
The [target check](../../checks/CheckSolvedTargets.lean) specializes the
theorem to the [dispersion predicate](UnsolvedTargets.lean).

## Hamiltonian

Set $c=1$ and let $\ell^2=G\hbar>0$ be a free scale. Work in a fixed frame
on $\mathbb R^3$. For each cutoff $\Lambda\geq1/\ell$ keep modes
$0<|k|\leq\Lambda$ and set $r=(\ell\Lambda)^{-2}$. The unregulated model
has $r=0$. For a real symmetric tensor field $h$ and its conjugate
momentum $\pi$ impose transversality and zero trace on both. In a frame
with third axis along $k$, the only independent components of $h$ are
$h_{11}=-h_{22}$ and $h_{12}=h_{21}$. Their complex combinations
$h_{11}\pm i h_{12}$ transform under axial rotations by the phases
$e^{\pm 2i\theta}$.

The model is defined in Fourier variables in
[DispersiveOscillator.lean](../../math/DispersiveOscillator.lean).
Its position-space expression for sufficiently regular fields is

$$
H_\Lambda=\frac12\int_{\mathbb R^3}
\left(|\pi|^2+|\nabla h|^2+\ell^2|\Delta h|^2+
r\ell^4|\nabla\Delta h|^2\right)d^3x .
$$

The final higher-derivative term tends to zero for each fixed momentum
as the cutoff increases. Fourier transformation gives, for each normalized
polarization and $p=|k|$, the Hamilton equations

$$\dot h_k=\pi_k,\qquad
\dot\pi_k=-(p^2+\ell^2p^4+r\ell^4p^6)h_k.$$

Hence the positive oscillator frequency is
$\omega_\Lambda(p)=p\sqrt{1+\ell^2p^2+r\ell^4p^4}$.
At small $p$ the modes have the linear dispersion of free gravitational waves.

## Unitarity and uniform bound

Quantize the oscillators on symmetric Fock space over square-integrable
momentum wavefunctions with two polarizations in the allowed momentum range.
The normal-ordered Hamiltonian on each $n$-particle sector multiplies by
$E_n=\hbar\sum_{j=1}^n\omega_\Lambda(|k_j|)$, with $E_0=0$.
The [symmetric configuration space](../../math/SymmetricPackets.lean)
includes all particle numbers. The [direct sum](../../math/SymmetricEnergy.lean)
is self-adjoint on the maximal domain
$\sum_n\|E_n\psi_n\|^2<\infty$ since the multipliers are real. Multiplication
by $e^{-itE_n/\hbar}$ gives unitary evolution, strongly continuous by
dominated convergence. This also applies without the cutoff.

For $0<q=\ell^2p^2\leq1/2$ every regulator retains the mode. Since
$0\leq r\leq1$, the exact residual is

$$\left|\frac{\omega_\Lambda(p)^2}{p^2}-1-q\right|=r q^2\leq q^2.$$

Thus $\alpha=1$, $C=1$ and $q_0=1/2$ work
[uniformly](../../math/DispersiveCutoffs.lean). Both helicities admit
[normalizable wave packets](../../math/TensorPackets.lean) with arbitrarily
small momentum spread and energy error around every such mode. The coefficient
comes from the chosen gradient energy. This free model uses a preferred
frame and makes no prediction for interacting quantum gravity.
