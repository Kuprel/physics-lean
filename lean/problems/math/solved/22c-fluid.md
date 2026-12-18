# Flat expansion with a constant equation of state

On positive times take Λ = 0, H > 0, p = wρ and w > −1. Write
κ = 3(1+w)/2. The [flat equations](../../../math/FlatEvolution.lean)
give H′ = −κ H² and a′ = aH. Hence a^κ H is constant and the derivative
of a^κ is κ times that constant. The big-bang condition a(t) → 0 as
t ↓ 0 sets the intercept to zero. The [solution and converse](../../../math/FluidExpansion.lean)
give, for an arbitrary positive normalization A = a(1),

    b = 2/(3(1+w)),    a(t) = A t^b,    H(t) = b/t,    ρ(t) = 3H(t)².

Radiation has b = 1/2 and pressureless dust has b = 2/3.

A [particle horizon](../../../math/ParticleHorizon.lean) bounds distances
from which signals emitted since the bang can arrive by t. The bound exists
exactly when 1/a is integrable on (0,t]. The [future criterion](22b-event.md)
uses (t,∞). The [two power integrals](../../../math/FluidHorizons.lean)
therefore give the following classification.

| Equation of state | Particle horizon | Future event horizon |
|---|---|---|
| w > −1/3 | yes | no |
| w = −1/3 | no | no |
| −1 < w < −1/3 | no | yes |
| w = −1 on the whole real time axis | no | yes |

For w = −1, H is a positive constant and a(t) = a(0) exp(Ht).
With an infinite past, a signal at constant comoving speed 1/a(t)
can cover any prescribed finite distance before time t because every
earlier scale factor is at most a(t). The future proper radius is 1/H.
