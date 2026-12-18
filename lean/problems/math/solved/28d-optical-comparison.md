# Comparison on the causal region

Let $D$ be compact. The [local hierarchy](../../../math/OpticalLocal.lean)
uses smooth alternating extensions, imposing both coefficient equations
only on $D$. The exact vacuum field must satisfy both Maxwell equations
on $D$ and agree with the long packet on the initial slice of $D$.
A point is reached if it lies on that slice or admits a characteristic
energy cut from it inside $D$. A short normal cone suffices.

1. Differentiating $g c_{m+n}$ once produces
   $(\partial g)c_{m+n} + (g\,\partial S)c_{m+n-1}$ for $n>0$.
   Induction on the derivative list proves the
   [uniform bound](../../../math/OpticalDerivatives.lean)
   $|\partial_x^\beta (g c_{m+n})|\le B\epsilon^m$ for $|\beta|\le n$,
   after localization. This is uniform in the phase offset.
2. The localized forcing agrees with the actual Maxwell defect on $D$.
   Take $n=3$ in the derivative estimate and apply
   [pointwise stability](28c-optical-stability.md).
3. [Reconstructing](../../../math/OpticalComponents.lean) from both
   triples of energy components uses smooth frame matrices with uniformly
   bounded entries on $D$. Thus [`Chart.comparison`](../../../math/OpticalComparison.lean)
   bounds the error in **every component of the two-form** by
   $M\epsilon^m$ at every reached point. The packet in this estimate
   retains terms through $m+3$.

All constants are independent of $0<\epsilon\le1$, the offset, observation
point, and choice of exact field satisfying the trace condition.
