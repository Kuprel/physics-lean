# Geometry from event probabilities

[Research roadmap](RelationalRoadmap.md) · [Clocks and light](ClocksLight.md) · [Lean check](../lean/checks/CheckEventGeometry.lean)

Start with a set of events. No coordinates, dimension, topology, metric or time order are assigned to that set. The question is which tables of ideal transition probabilities support those structures, and what remains ambiguous.

**The answer is conditional.** We can test for a smooth space of a given dimension and reconstruct a signed quadratic form from the readings. Examples in Lean give four-dimensional Lorentzian geometry, including one that cannot have a single global chart. Other tables fail the tests or leave a time reversal symmetry. Quantum probability rules alone do not select our spacetime.

## What is measured?

Event $x$ names two roles, a preparation $a_x$ and a comparison state $b_x$. They need not coincide. Paired labels and a strictly positive normalized transition table $P(x,y)=|\langle a_x,b_y\rangle|^2$ are supplied. The reconstruction uses

$$
D(x,y)=\frac{\log P(x,x)+\log P(y,y)-\log P(x,y)-\log P(y,x)}{2\pi}.
$$

The choice of the logarithm and Gaussian units is part of the protocol. [The contrast](../lean/math/EventObservations.lean) is symmetric, vanishes on the diagonal and ignores positive row and column gains. It can have either sign. If the same normalized state serves both roles, $P(x,x)=1$ forces $D\ge0$. [The resulting infinitesimal square](../lean/math/EventSignature.lean) cannot have a time direction of negative norm. The second role matters.

| Step | Test or construction | What it yields |
|---|---|---|
| Events | Identify equal reading profiles $D(x,\cdot)$. Convergence means convergence of every reading. | A topology, Hausdorff when profiles separate events. |
| Smooth probes | A parametrized family is smooth when each profile against a fixed reference is smooth. | [Compatible local charts](../lean/math/EventPatches.lean) whenever a local parametrization and inverse exist. |
| Direction | Differentiate all smooth scalar observations along paths through an event, then take the linear span of these rate lists. | [An intrinsic tangent space](../lean/math/EventDirections.lean). In finite charts its dimension is the chart dimension. |
| Metric | For each velocity require a well-defined limit $Q(v)=\lim_{t\to0}D(c(t),c(0))/t^2$. Check that polarization gives a nondegenerate bilinear form. | [A unique signed metric at the event](../lean/math/EventMetric.lean) if the test passes. Lorentzian signature is a further condition. |
| Atlas | Find $d$ references whose readings locally separate events, fill an open neighborhood and express every other profile smoothly. Require the same references to work near the point. | [A Hausdorff smooth manifold of dimension $d$](../lean/math/EventAtlas.lean) with the profile topology. Second countability needs a separate argument. |

The real parameters used to differentiate a family of readings are auxiliary mathematical variables. They supply no physical ordering of the events. With a symmetric, zero-diagonal contrast, joint twice differentiability at the diagonal and the metric condition, the atlas test is also necessary for a cover by such finite-dimensional patches. [The mixed derivative](../lean/math/EventHessian.lean) controls the local pairing. [The references can be arbitrarily nearby](../lean/math/EventNearby.lean).

## Why a finite table cannot settle the whole question

The [Gaussian criterion](../lean/math/EventGaussianRank.lean) characterizes exactly which contrasts have a representation by finitely many displacement coordinates with the two roles above. They are the symmetric, zero-diagonal kernels whose columns span a finite-dimensional vector space. This concerns equality of the contrast. Reproducing the individual raw probabilities is a stricter demand.

Every finite contrast from this construction admits such a normalized Gaussian representation. Conversely, [a countable event set cannot itself fill a positive-dimensional open chart](../lean/math/EventSampling.lean). Inferring a continuum from a finite sample requires extra hypotheses. A finite table can still exclude specific models, as the [three-pair test](../lean/math/EventPairLimit.lean) illustrates. There the dimension refers to the Gaussian instrument.

A separate [test for conditioned states](../lean/math/EventProtocolStates.lean) starts with two nonzero rows of a finite complex amplitude table. If a two-by-two minor of the rows is nonzero, one can construct a unit detector giving zero probability on one state and positive probability on the other. If every such minor vanishes, all projective comparisons agree. [Row and column gains](../lean/math/EventProtocol.lean) preserve the zero-minor condition when the gains are nonzero. Complex amplitudes and intensity-only tables have different information content.

## Two four-dimensional examples

**A compact example.** On a product of four circles, [a normalized Born table](../lean/math/EventTorus.lean) passes the atlas test and has one negative and three positive tangent directions everywhere. No one map to four real readings serves as a chart around every point. The example has a periodic timelike direction. It tests the mathematics of local charts without purporting to describe a causal universe.

**A plane wave.** Choose candidate [landmarks](../lean/math/EventLandmarks.lean) from the events and form the coordinates $(u,v,x)$ from combinations of their readings. [The test](../lean/math/EventWave.lean) checks a bijective range, a smooth recovered function $h$ vanishing on the reference axis, and the whole two-event contrast. The recovered tangent square is

$$
2\,du\,dv+\sum_i dx_i^2+h(u,v,x)\,du^2 .
$$

[Normalized Gaussian states](../lean/math/EventQuantumWave.lean) realize this construction. Two transverse axes give three spatial dimensions and one time dimension. For a quadratic plane wave, combine the complete cross-table with a connected, covering network of [coupled probe comparisons](CoupledGeometry.md). The ten comparisons per event of a local two-axis experiment are in addition to the cross-table. The protocol supplies event identifications, overlaps, shift labels, a reference event and a calibration.

[The reconstruction theorem](../lean/math/EventReconstruction.lean) gives an equivalence between passing the combined test and having one compatible clock and tidal history. It also proves a family of examples, agreement with the plane-wave metric and curvature, and equality of further probe predictions. The clock is a calibrated affine parameter along a null ray. The [orbiting clock](ClocksLight.md) instead measures proper time. [A time-reversing symmetry](../lean/math/EventOrientation.lean) of a raw flat-space table shows why an arrow of time need not be inferable from the two-event probabilities alone.

## A geometric extra dimension

Let $d$ be the positive intrinsic dimension at a regular event with a nondegenerate metric. Suppose the span of the contrast columns is finite-dimensional. On that span [the unique bilinear form](../lean/math/EventCone.lean) satisfying

$$
B(D_x,D_y)=-D(x,y)/2
$$

is nondegenerate and every event column is null. The lifted tangent directions are orthogonal to the corresponding null column. [The dimension bound](../lean/math/EventExtraDimensions.lean) is $\operatorname{rank}(D)\ge d+2$. A [flat family](../lean/math/EventSharpRank.lean) attains it.

At equality with Lorentzian signature, the column space has two timelike directions. [The level set](../lean/math/EventAdS.lean) $B(X,X)=-L^2$ gives the anti-de Sitter hyperboloid of dimension $d+1$ for any $L>0$. The radius is free. [A local section](../lean/math/EventAdSBoundary.lean) produces boundary coordinates and the induced interior line element. This constructs the hyperboloid, without choosing its universal cover. A two-space-plus-time boundary gives three spatial directions and time in the interior. The same construction works in other dimensions.

For an event column $D_x$, the functional $-B(D_x,\cdot)$ evaluates to $D(x,y)/2$ at $D_y$. On its positive region of the hyperboloid, let $F(X)=(-B(D_x,X))^{-\Delta}$. [Projecting the gradient](../lean/math/EventBulkWave.lean), [differentiating](../lean/math/EventBulkProfile.lean) and [taking the tangent trace](../lean/math/EventColumnWave.lean) yields

$$
\Box F=\frac{\Delta(\Delta-d)}{L^2}F .
$$

This identifies a free scalar profile. There is no interacting field equivalence in this construction. Nothing here selects two spatial boundary directions for our universe. The independent [U23 project](U23Roadmap.md) studies a different question.

## Context and checks

[Contrast functions in information geometry](https://arxiv.org/abs/1904.00709) and [spacetime from local field measurements](https://arxiv.org/abs/2111.12724) are related ideas. The null-ray construction is related to the [embedding formalism](https://arxiv.org/abs/1107.3554) and [AdS propagators](https://arxiv.org/abs/1404.5625). The rank, reconstruction and ambiguity statements above describe the precise scope of this Lean development. Historical priority for the combination is unverified.

Run these commands in `lean/` using [the project setup](README.md).

```sh
lake build math.EventReconstruction math.EventTorus math.EventOrientation math.EventSampling math.CoupledSource math.RelationalCycles math.UntimedPlane math.EventSharpRank math.EventProtocolStates math.EventColumnWave
lake env lean checks/CheckEventGeometry.lean
```
