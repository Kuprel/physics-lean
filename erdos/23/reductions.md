# Finite reductions for Erdős 23

These lemmas are exact. The last inequality needed for a full proof remains open in these notes.

## Normalization

Let \(A\) be the adjacency matrix of a simple triangle-free graph and \(w\) nonnegative vertex weights of sum 1. Pick vertices independently according to \(w\), with replacement. Put
\[
 p=\sum_{i,j}w_iw_j A_{ij},\qquad
 m=\min_{s\in\{-1,1\}^V}\sum_{i,j}w_iw_j A_{ij}(1+s_is_j)/2 .
\]
Both sums count ordered pairs. Thus with uniform weights \(p=2e/N^2\) and \(m=2D_2/N^2\), where \(D_2\) is the minimum number of edges to remove to get a bipartite graph. We want \(m\le b=2/25\). This distinction between ordered pairs and edges matters throughout.

The minimum is unchanged if signs range over \([-1,1]\). The expression is affine in each coordinate separately because \(A_{ii}=0\). Round each coordinate to an endpoint that does not increase the expression. In particular, splitting a vertex into independent twins with the same neighbors and the same total weight preserves \(m\). This proves all of the following.

* Proving the assertion for graphs of order divisible by five suffices for every order. Replace each vertex by five twins.
* An asymptotic bound \(D_2(G)\le N^2/25+o(N^2)\) uniform over all graphs of order \(N\) suffices. For a fixed graph replace every vertex by \(t\) twins, divide by \(t^2\), and let \(t\) tend to infinity.
* The weighted assertion is equivalent to the unweighted one. Clear denominators of rational weights by taking integer numbers of twins. Then use continuity of a minimum of finitely many polynomials.

## Sharpness and two elementary ranges

A balanced blow-up of a five-cycle gives \(D_2=N^2/25\) by the twin argument and the fact that deleting exactly one edge suffices and is necessary in a five-cycle.

Independent fair signs give \(m\le p/2\). Thus \(p\le4/25\) suffices. Write \(d_i=\sum_j w_j A_{ij}\). The neighborhood of any vertex is independent. Putting that neighborhood on one side and all other vertices on the other side leaves cost \(p-2\sum_{j}w_j A_{ij}d_j\). Averaging over \(i\) gives
\[
 m\le p-2\sum_i w_i d_i^2 \le p-2p^2 .
\]
The last bound is at most \(2/25\) whenever \(p\ge 2/5\).

[Balogh, Clemen and Lidický](https://arxiv.org/abs/2103.14179) state a stronger result in their Theorem 2, with density measured using \(\binom N2\). For the interior of the low and high ranges, the twin argument transfers those bounds to \(p\). The work here treats their result as background.

## Necessary constraints at an extremum

Suppose a counterexample exists. Pick a support of smallest possible size carrying such weights and maximize \(m\) on its simplex. Denote the value by \(B>b\). No optimizing weight can be zero. All proper subsets with all normalized reweightings have cost at most \(b\). All reweightings of the same graph have cost at most \(B\).

Assign some vertices signs \(z_i=\pm1\) and leave the rest unassigned with \(z_i=0\). Let \(U_i=1-|z_i|\) and \(s=\sum_i w_iU_i\). On the unassigned part take an optimal cut, then use one of its two orientations at random with equal probabilities. This gives
\[
 \frac12\sum_{i,j}w_iw_j A_{ij}
 (1+z_iz_j-U_iU_j) \ \ge\ B(1-s^2).
\]
Indeed, on the edges incident with the assigned vertices the expected cost is the left side. The internal cost of the unassigned vertices is at most \(Bs^2\), and every cut costs at least \(B\). If any vertex was assigned, the right side strictly exceeds \(b(1-s^2)\).

There is a probability distribution on optimal cuts \(\chi\) satisfying
\[
 \mathbb E_\chi\sum_{j:\chi_i=\chi_j}w_jA_{ij}= B\quad\hbox{for each }i .
\]
To see this, call the vector of the inner sums \(u_\chi\). Its weighted average is \(B\). If the constant vector \(B\mathbf1\) is outside the convex hull of the vectors for optimal cuts, separation gives a vector \(h\) with \(h\cdot(u_\chi-B\mathbf1)>0\) for all those cuts. Perturb the weights along \(h-(\sum_i h_i)w\), which has sum zero. For each optimal cut the derivative of its cost is exactly twice the displayed positive scalar product. A small positive perturbation is feasible and strictly improves all these costs. The other cuts remain above \(B\) by continuity and finiteness. This contradicts maximality. Flipping one vertex in an optimal cut cannot improve it, so \(d_i\ge 2B\) for each vertex.

The extremal argument and related tests are recorded in [the Plasma AI research notes](https://erdosproblems.ai/wiki/research/triangle_free_bipartization/proof_sketch). These necessary constraints do not in themselves yield the desired contradiction.

