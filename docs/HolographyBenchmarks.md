# Eight completed measurement problems

The eight [original propositions](../lean/math/HolographyBenchmarks.lean) have
kept their declaration names. [One check file](../lean/checks/CheckHolographySolutions.lean)
assigns each solution to the corresponding proposition. The old U numbers have
been reused for different problems. These statements concern specified models.

The table records a targeted literature comparison on 21 December 2026.
An assessment of publication potential is a judgment. The Lean checks
establish the theorem statements, and the literature search does not
establish priority.

| Benchmark and proof | What the proof establishes | Assessment |
|---|---|---|
| [Droplet moment thresholds](../lean/math/DropletDichotomy.lean) | The first failure with any number of readings occurs at rank 7. The first failure with two occurs at rank 26. | Strongest paper candidate. The later [minimum theorem](../lean/math/DropletMinimal.lean) determines the answer at every rank and [four readings](../lean/math/DropletFourNoise.lean) tolerate independent errors. |
| [Moving clock density](../lean/math/JacobiAmbiguity.lean) | The optimal worst-case error has order $h+\varepsilon/h^2$ for two scalar Jacobi channels, unknown sampling times and bounded Lipschitz curvature. | Worth pursuing. A time change produces indistinguishable data even at zero noise. Earlier [clock compasses](https://arxiv.org/abs/2006.09716) use a different observation model. [Optimal differentiation](https://arxiv.org/abs/2609.15564) puts the rate itself in context. |
| [Three constant recovery](../lean/physics/ThreeConstantRecovery.lean) | Six fringes at three unknown events control the sum of the errors of three parameters linearly, uniformly over the stated compact set. | Interesting stability statement. Its relevance depends on the evolution law, mixing fractions and timing windows. Compare the different data in [cosmic chronometer studies](https://arxiv.org/abs/2011.11645). |
| [Three returns](../lean/physics/ThreeReturnClock.lean) | Three lags fix the exponent, radius parameter and step on the stated branch. Two can coincide at distinct exponents. | A good paired result with the common-shell experiment. |
| [Six states](../lean/math/SixStateGeometry.lean) | Six distinct directions in four dimensions fix the exponent and distances. Five can fail. The [simplex argument](../lean/math/ShellSimplex.lean) works in general dimension. | The sharp protocol is the most interesting part. The mathematical rigidity follows closely from a known distance transformation. |
| [Scalar resolution](../lean/math/ScalarOptimum.lean) | Given an exact reference, the adjacent signal gap determines the tolerable error and has a unique maximizing separation. | Useful complement to the finite inverse problem. |
| [Finite height](../lean/math/RadialResolution.lean) | For $h^2\ge M$ the squared ratio has remainder at most $2M^2/h^4$, with the stated budget on signed products. | The explicit error budget is useful. Individual windows are rescaled Tricomi functions with [known integrals](https://dlmf.nist.gov/13.4) and [asymptotics](https://dlmf.nist.gov/13.7). |
| [Singlet four-point function](../lean/math/SingletFourPoint.lean) | The connected part is the crossed propagator product times $4/D$ for the free complex model. | A Wick calculation. Compare [Bekaert et al., equation 4.1](https://arxiv.org/pdf/1508.04292#page=20) for the related real vector model. The later operator and evolution results go beyond this benchmark. |

## Why the distance result needs careful attribution

For two competing exponents the change in squared distance has the
form $d\mapsto (1+c d)^\alpha-1$ up to scale, with $c>0$ and
$0<\alpha<1$. This is a nonlinear Bernstein function. Apply
[Guella, Theorem 4.1](https://arxiv.org/pdf/2102.00633#page=8)
to the original squared distances and a signed sum of point masses
of total mass zero. On distinct points the transformed quadratic form is
strictly negative for every nonzero vector of coefficients summing to
zero. A Euclidean realization would therefore have affinely independent
points. This explains the obstruction to $m+2$ points in dimension $m$.
The [cylinder application](../lean/math/CylinderInference.lean) also
specifies the physical packet assumptions and the weaker protocols that fail,
five positions and [two returns](../lean/physics/CylinderInference.lean).

## What the droplet theorem rules out

The fixed data are the [projected vacancy powers](Vacancy.md), with
order-dependent constants absorbed into the gains. The putative
alternative uses monomial waves, one positive position measure, and
one multiplier per order. [The comparison with the matrix oscillator](../lean/math/DropletVacancyComparison.lean)
and [the identification of the column weights](../lean/math/DropletMomentFit.lean)
matter for the physical interpretation. The result permits nonradial
position measures since only the distribution of squared radius enters.

Finite-rank SU(N) correlators were studied by
[de Mello Koch and Gwyn](https://arxiv.org/abs/hep-th/0410236)
and [Brown](https://arxiv.org/abs/hep-th/0703202).
[Berenstein](https://arxiv.org/abs/1301.3519) gives a collective coordinate
description. The restriction to fixed monomials and a common positive
measure is an additional modeling choice. Failure of that choice leaves
more general state spaces and observables open. The minimum number of
readings and their noise tolerance are the specific claims to compare
with earlier work.
