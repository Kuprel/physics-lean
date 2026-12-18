# Cauchy evolution on a sliced spacetime

[Atlas.System.solve](../../../math/CauchyAtlas.lean) constructs a unique
solution for any smooth data on the chosen time level. Its companion
`finite_speed` compares different data and sources at a specified event.
Only equality on the intervening causal shadow is required.

## Inputs

* A [slicing](../../../math/CauchySlab.lean) supplies a continuous time
  function and causal order. Every level is an acausal
  [Cauchy section](../../../math/CauchyDiamonds.lean). In particular
  inextendible causal curves cross it. This gives compactness of the
  truncated causal relation over every compact set of vertices.
* [Time-adapted charts](../../../math/CauchyChart.lean) have pointwise
  field coordinates, a smooth first-order operator with symmetric
  principal matrices, a bound on its symbol by the metric speed, and
  short [normal cones](26b-local-cone.md) around each vertex. A field is
  smooth when its components in these frames are smooth.
* The same local equation must represent the law on overlaps. This is a
  pointwise statement for every field. The atlas contains no solution
  operator, estimate or propagation postulate.

## Comparison

For an event $p$ and a level $a$, its shadow is the part of $J^-(p)$
above $a$ if $p$ is above the level, or the part of $J^+(p)$ below $a$
otherwise. Compare two solutions on a neighborhood of that compact
set. If they differ, minimize the time distance to $a$ on the closure
of the disagreement set. Near the minimizer, choose a short cone ending
at an actual disagreement. Its base is either the initial level or a
strictly earlier level in the direction of evolution. The solutions
there agree, contradicting [local comparison](../../../math/CauchyDomain.lean).
Taking the closure handles solutions that begin to differ to arbitrarily
high order. The [argument](../../../math/CauchyComparison.lean) treats
both directions of time.

## Existence

Take the [union of all developments](../../../math/CauchyDevelopment.lean)
on open sets closed under passage to their causal shadows. Comparison
ensures agreement on overlaps, and locality preserves the law under
gluing. If an event were missing, choose a first missing point in its
shadow by compactness. Start in a chart there, from the original data
or the trace of the existing field on a nearby earlier slice.
[Cutoff extension and smooth evolution](../../../math/HyperbolicChart.lean)
provide a solution on a neighborhood of the short shadow.

The set of vertices whose full short shadows fit in that neighborhood
is [open](../../../math/CauchyNeighborhood.lean). At points farther
back, [Cauchy crossing](../../../math/CauchyContinuation.lean) keeps the
older part of each shadow in the original domain. The new solution thus
[enlarges the union](../../../math/CauchyGlobal.lean), a contradiction.
There is no requirement that the spatial sections be compact or that
one timestep work on the entire spacetime.
