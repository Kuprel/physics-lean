# Entropy growth in an expanding test gas

[TestGas.arrow](../../math/GasArrow.lean) proves the existence statement
for `cosmic-initial-conditions`. The [catalogue check](../../checks/CheckSolvedTargets.lean)
applies the proof to [entropyArrow](UnsolvedTargets.lean).

## Dynamics and boundary data

On the unit three-torus take the expanding metric

$$ds^2=(1+\eta)^2(-d\eta^2+d\mathbf x^2),\qquad \eta\geq 0.$$

Use $N$ labelled, collisionless massless test particles. The mass-shell
equation cancels the conformal factor and gives the positive Hamiltonian
$H=|\mathbf p|$ in conformal time. Thus $\mathbf p$ is constant and
$\mathbf x(\eta)=\mathbf x(0)+\eta\mathbf p/|\mathbf p|$ modulo the torus.
Restrict momenta to the invariant shell $1\leq|\mathbf p|\leq2$.
Normalize the Liouville volume $d\mathbf x\,d\mathbf p$ there to one and
use its product for $N$ particles.

At the initial boundary sample particles independently with density
$1+\tfrac12\cos(2\pi x_1)$ relative to this volume. This law is normalized,
is everywhere positive and uses no entropy test. For a common sample space
take the first $N$ coordinates of the infinite product law.

## Cell volumes and probability

At every time, group configurations by the count $K$ of particles with
$x_1\in[-1/4,1/4)$ modulo one. The resulting $N+1$ cells have volumes
$V_N(k)=2^{-N}\binom Nk$. Put $S(\eta)=\log V_N(K(\eta))$.

Initially the probability of being in that half of the torus is
$p_0=1/2+1/(2\pi)$ by integration. Directions are uniform on the sphere,
independently of position. The area of a spherical strip with first
coordinate in $[u,u+du]$ is $2\pi\,du$ on the unit sphere. Thus at
$\eta=1/2$ the first-coordinate displacement is uniform on a full period.
The new membership probability is $p_1=1/2$.

The law of large numbers gives $K(0)/N\to p_0$ and $K(1/2)/N\to p_1$
jointly in probability. Independence between times is unnecessary.
The [binomial estimate](../../math/CountEntropy.lean) compares the largest
term at parameter $k/N$ with the sum of all $N+1$ terms. This gives $N^{-1}\log\binom Nk=h(k/N)+O(\log(N+1)/N)$
uniformly in $k$, with $h(p)=-p\log p-(1-p)\log(1-p)$ extended continuously
at the endpoints. Consequently

$$\frac{S(1/2)-S(0)}{N}\ \longrightarrow\ \log 2-h(p_0)=\delta>0$$

almost surely and hence in probability, since $h$ has a strict maximum at $1/2$. Taking $t_N=1/2$
and $c=\delta/2$ proves the required probability tends to one.

## Lean proof

* [Dynamics](../../math/GasDynamics.lean) derives the energy and velocity
  from the null equation and differentiates the flow.
* [Caps](../../math/GasCaps.lean), [shell](../../math/GasShell.lean) and
  [projection](../../math/GasProjection.lean) compute the distribution
  directly with Lebesgue measure. A cone with direction cosine at least
  $u$ cuts a fraction $(1-u)/2$ from each ball for $0≤u≤1$.
* [Boundary data](../../math/GasBoundary.lean) and
  [one-particle laws](../../math/GasLaw.lean) establish normalization,
  positivity, preservation of volume and both window probabilities.
* [Counting](../../math/CountCells.lean) partitions the sample by the
  occupied labels. The [limit theorems](../../math/CountLimits.lean)
  combine the strong law with the finite bound whose error is at most
  $\log(N+1)/N$. [Growth](../../math/GasArrow.lean) uses both limits on
  the same sample and proves the required probability statement.

The initial density supplies a spatial inhomogeneity. This example leaves
its origin unexplained and neglects backreaction. It establishes a change
in coarse cell volume while the microscopic flow preserves Liouville volume.
