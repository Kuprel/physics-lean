# The hexagonal lattice and the U30 predicate

U30 asks about the lowest unprotected scalar dimension of SU(2)
𝒩=4 Yang–Mills theory as a function of the coupling τ. On the chamber
Im τ > 0, 0 ≤ Re τ ≤ 1/2, |τ| ≥ 1, the target
`UnsolvedTargets.selfDualScalarMaximum` asks whether its unique maximum
is at the self-dual point τ = (1+i√3)/2.

A natural modular-invariant function has this shape. The
[witness](../lean/physics/MinimalTheta.lean) takes the lattice theta
function

$$\Theta(\tau)=\sum_{(m,n)\in\mathbb Z^2}\exp\Big(-\frac{\pi|m+n\tau|^2}{\operatorname{Im}\tau}\Big),$$

the Gaussian sum over the lattice ℤ + τℤ rescaled to area one. It
proves that S(τ) = {−Θ(τ)} satisfies the predicate. Since each S(τ) is
a single number, the content is exactly the strict inequality
Θ((1+i√3)/2) < Θ(τ) for every other τ in the chamber. This is
Montgomery's theorem at α = 1 (H. L. Montgomery, *Minimal theta
functions*, Glasgow Math. J. 30 (1988) 75–85). Montgomery proved it for
every α > 0. Only α = 1 is formalized.

This shows that the predicate is consistent and not vacuous. It says
nothing about 𝒩=4 Yang–Mills theory, its scaling dimensions or any
other physical quantity at the self-dual point.

## The proof

**A dual series.** Poisson summation in m, from Mathlib's Gaussian
summation formula, gives
([MinimalThetaSeries](../lean/math/MinimalThetaSeries.lean))

$$\Theta(x+iy)=\sqrt y\sum_{n,k\in\mathbb Z}e^{-\pi y(n^2+k^2)}\cos(2\pi nkx).$$

Reindexing the lattice proves Θ(τ+1) = Θ(τ), Θ(−1/τ) = Θ(τ) and
Θ(1−x+iy) = Θ(x+iy)
([MinimalThetaModular](../lean/math/MinimalThetaModular.lean)).

**The middle of each row.** At every height y ≥ 1/2,
Θ(1/2+iy) < Θ(x+iy) for 0 ≤ x < 1/2
([MinimalThetaSlope](../lean/math/MinimalThetaSlope.lean)). With
N = nk, each cosine rises by at most N²(1+cos 2πx) when x moves to
1/2. Together the four terms with n, k = ±1 fall by 4(1+cos 2πx)e^{−2πy}.
The others rise by at most (1+cos 2πx)((Σₙ n²e^{−πyn²})² − 4e^{−2πy}), and
Σₙ n²e^{−πyn²} ≤ (32/15)e^{−πy} once e^{−πy} ≤ 1/4. Since
(32/15)² < 8, the fall wins. This compares values only. It does not
claim that Θ is monotone in x.

**The middle line.** Write G(y) = Θ(1/2+iy) and y₀ = √3/2
([MinimalThetaLine](../lean/math/MinimalThetaLine.lean)). The
modular map τ ↦ −1/(τ−1) sends 1/2+iy to a point at height
h(y) = y/(1/4+y²) whose real part differs from 1/2 unless y = y₀.
Since Θ is invariant, the previous step gives G(h(y)) < G(y). The map
h contracts toward y₀: |h(y) − y₀| ≤ |y − y₀|/2 for y ≥ 1/2, and h
keeps [1/2, 9/5] inside itself. Along the iterates G decreases
strictly and tends to G(y₀) by continuity, so G(y₀) < G(y) for
y ≠ y₀ in that range. For y ≥ 9/5 a direct bound suffices:
G(y) ≥ √y ≥ √(9/5), while G(y₀) ≤ √y₀ (13/11)² < √(9/5). No
derivative is used. This route on the line is not claimed to be
Montgomery's own.

**The chamber.** A point of the chamber other than the corner either
lies left of the middle line at height y ≥ √3/2 or lies on it above
y₀. The two steps combine to Θ(corner) < Θ(τ).

## Scope

Not proved: Montgomery's theorem for α ≠ 1, monotonicity of Θ in
Re τ, and the statement as a minimum over all lattices of area one,
which would follow from modular invariance but is not stated. The
[checks](../lean/checks/CheckMinimalTheta.lean) restate the dual
series, the modular identities, both comparison steps, the chamber
theorem and the witness, and print the axiom dependencies.
