# Fixing both the optimum and the expected vertex costs

Use the [weighted normalization](reductions.md), with ordered cost \(m\) and \(b=2/25\). The following reduction eliminates an unknown optimum value when searching for inequalities. It allows fractional edge probabilities.

**Lemma.** A counterexample exists if and only if there are finitely many positive vertex weights \(w_i\) of sum one and a symmetric matrix \(W\), zero on the diagonal, with the following properties.

1. All entries are in \([0,1)\) and the positive entries form a triangle-free graph.
2. The minimum of \(\sum_{i,j}w_iw_jW_{ij}\mathbf1_{\chi_i=\chi_j}\) over cuts \(\chi\) is exactly \(b\).
3. There is a distribution on minimizing cuts satisfying
\[
 \mathbb E_\chi\sum_j w_jW_{ij}\mathbf1_{\chi_i=\chi_j}=b
 \quad\text{for every }i.
\]

In the forward direction the positive entries of \(W\) can all be chosen equal. The weights can also be chosen so that the minimum never exceeds \(b\) under any reweighting of this fixed \(W\).

**Proof.** Take a graph and maximizing weights as in the extremal reduction, with \(B>b\) and adjacency matrix \(A\). Set \(W=(b/B)A\). All cut costs and all same-side degrees are multiplied by \(b/B\). This leaves the minimizing cuts unchanged, gives properties 1–3 and preserves maximality over the weight simplex.

Conversely, put \(a=\max_{ij}W_{ij}\). Then \(0<a<1\) by properties 1 and 2. For every cut, its cost using the adjacency matrix of the support is at least its cost using \(W\) divided by \(a\). Thus the weighted minimum on the support is at least \(b/a>b\). Continuity and rational approximation give an ordinary unweighted counterexample by taking twins. \(\square\)

## Sample identities

Fix such \(w,W\) and a random minimizing cut. Sample vertices independently with replacement and colour each sampled vertex by its side of the cut. For every pair of sample positions use an independent edge coin whose probability is the corresponding entry of \(W\). The sampled graph is triangle-free with probability one. For any fixed number of initial samples, the probability that two further independent samples form a monochromatic edge is \(b\), even conditional on the entire initial coloured graph. This is property 2 applied before averaging over the cut.

If a single initial vertex is marked and only the **uncoloured** initial graph is revealed, the probability that the marked vertex and one new sample form a monochromatic edge is also \(b\). Condition first on the initial vertex identities and their edges and apply property 3. This identity also holds when colours from a second, independently drawn minimizing cut are revealed on the initial vertices.

These identities concern sampling with replacement. The [25-vertex certificate](finite/README.md) uses distinct samples and has its own counting argument.

## What remains

The reduction still requires ruling out the three properties simultaneously. Balanced five-cycle blow-ups show why the strict upper bound \(W_{ij}<1\) matters. At the boundary \(W_{ij}=1\) on all edges they have optimum \(b\) and a distribution obtained by leaving a uniformly random pair of consecutive classes uncut.

