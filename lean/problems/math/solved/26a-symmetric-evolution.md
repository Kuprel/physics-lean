# Smooth evolution in a coordinate chart

[Hyperbolic.existence](../../../math/HyperbolicExistence.lean) constructs a
smooth solution on $\mathbb R\times\mathbb R^3$ of

$$
\partial_t u = \sum_{k=1}^3 A^k(t,x)\partial_k u + B(t,x)u + f(t,x),
\qquad u(a,x)=g(x).
$$

The number of real components is arbitrary and finite. Each $A^k$ is
symmetric. The smooth coefficient matrices $A^k,B$ vanish off one compact
spatial set. The smooth data and forcing have no support or growth
restriction. The compact support condition on the matrices allows a
local application after multiplying them by a cutoff. It imposes no
uniform-in-time bound on their values in the compact set.

## Construction

1. Subtract $g(x)+\int_a^t f(s,x)\,ds$. The remaining problem has zero
   data and forcing supported where the matrices are supported.
2. Replace only spatial derivatives by centered differences. At any fixed
   mesh, [finite Picard iteration](../../../math/HyperbolicApproximation.lean)
   integrates the residual and adds the primitive to the previous trial.
   An exponential majorant halves the weighted residual bound at each
   step. For mesh $1/(m+1)$ require this accuracy through spatial order
   $m$ on $|t-a|\le m$.
3. For each order $n$ sum the squared $L^2$ norms of all ordered spatial
   derivatives through $n$. In the principal part pair entries $ij$ and
   $ji$ before taking absolute values. [Translation and symmetry](../../../math/HyperbolicCancellation.lean)
   put the divided difference on a coefficient. In every
   [commutator](../../../math/HyperbolicCommutator.lean) at least one
   derivative already fell on a coefficient. Differentiating a translated
   correlation bounds the remaining divided difference by one derivative
   of the field. This closes the estimate at the same order.
4. [Two-sided Grönwall](../../../math/HyperbolicEstimate.lean) gives a bound
   independent of the mesh on each fixed compact time interval. Integrate
   the mixed derivative $\partial_3\partial_2\partial_1$ over a
   [lower orthant](../../../math/HyperbolicOrthant.lean) to recover a
   point value. Three additional derivative orders suffice to bound the
   supremum. The equation bounds the time derivatives of spatial jets.
5. A [single ultrafilter refining the tails](../../../math/HyperbolicCompactness.lean)
   selects limits at every order. Local Lipschitz bounds give convergence
   even when the evaluation point moves. By the mean value theorem each
   centered difference samples a spatial derivative within one mesh of
   the point. The [joint limits of derivatives](../../../math/HyperbolicConsistency.lean)
   therefore identify the full differential of the limit. Induction in
   the differentiability order gives smoothness. The residual tends to
   zero, so the limit satisfies the exact equation.

This proves the local analytic existence result used in the Maxwell
problem. Propagation and agreement between charts are separate steps.
