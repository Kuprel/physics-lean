# Distances in the crossing graph of a maximum cut

Fix a maximum cut of a simple triangle-free graph on \(n\) vertices. Let \(B\) consist of the crossing edges and \(M\) of the uncut edges. Write \(d(u,v)\) for distance in \(B\). All edge counts in this note are unordered.

Flipping the signs of any set \(S\) gives
\[
 |\delta_M(S)|\le |\delta_B(S)|. \tag{1}
\]
Here \(\delta_H(S)\) consists of edges of \(H\) with exactly one endpoint in \(S\). In fact (1) characterizes maximum cuts. Apply it to each component of \(B\). No edge of \(M\) goes between components, so \(B\) is connected when the original graph is connected. Every edge of \(M\) has finite even endpoint distance, and distance two would give a triangle. Thus
\[
 25|M|\le\Gamma:=\sum_{uv\in M}(d(u,v)+1)^2.
\]

Grok's December 21 investigation suggested trying to prove \(\Gamma\le n^2\). The [partial cube argument](partial-cubes.md) proves this stronger inequality when each component of \(B\) embeds isometrically into a hypercube. The general distance inequality is unproved here. The two-coordinate argument below yields the requested bound on \(|M|\) under a different hypothesis. A [routing criterion](routing.md) for the general inequality is recorded separately, together with examples of orders 9 and 24 that limit it.

## What the first examples show

* On an odd cycle of length \(q\ge5\), there is one uncut edge and its distance is \(q-1\), so \(\Gamma=q^2\).
* Replace the cycle vertices by nonempty independent sets of sizes \(a_i\) and make every consecutive join complete. A cut keeping each class together can be optimal by [merging twins](../reductions.md). The optimum is \(\min_i a_i a_{i+1}\), since at least one join must be uncut and any specified one can be the sole uncut join. For such an optimum \(\Gamma=q^2\min_i a_i a_{i+1}\le n^2\), by multiplying all \(q\) products and applying AM–GM. Equality requires all classes equal. In particular \(2,1,1,1,1\) gives 25 against 36. An unconditional equality claim for unbalanced blow-ups fails.
* If \(B\) is a tree, deleting any one edge separates at most one pair in \(M\) by (1). Hence the paths for the pairs are edge-disjoint. If their lengths are \(d_j\), then \(\sum d_j\le n-1\) and \(|M|\le(n-1)/4\). Since \((a+b+1)^2-(a+1)^2-(b+1)^2=2ab-1>0\) for positive integers, \(\Gamma\le n^2\). Equality for \(n>0\) requires one spanning path and its closing edge. For a forest sum the component bounds.
* Write \(s(v)=d_B(v)-d_M(v)\). Applying (1) to singletons and pairs gives \(s\ge0\) and \(s(u)+s(v)\ge2\) on each crossing edge. Summing over a maximum matching in \(B\) gives \(|M|\le |B|-\nu(B)\). This estimate alone is weak on balanced pentagon blow-ups.

## A cut criterion using several distance functions

The next argument also works with vertex weights summing to one, counting an edge \(ij\) with weight \(w_iw_j\). In that case normalize \(n=1\) throughout. A function \(f\) on the vertices satisfies
\[
 \sum_{uv\in M}|f(u)-f(v)|\le\sum_{uv\in B}|f(u)-f(v)| \tag{2}
\]
by integrating (1) over all thresholds \(S=\{v:f(v)>t\}\).

Suppose \(k\ge1\) real functions \(f_1,\ldots,f_k\) change by at most one along each crossing edge. Require that for every uncut edge at least one function changes by at least four. Set \(c_k=2^{-k}\sum_{j=0}^k\binom kj|k-2j|\). Then
\[
 4|M|\le c_k |B|,\qquad
 |M|\le \frac{c_k}{4+c_k}\,e(G). \tag{3}
\]
Indeed apply (2) to a sum of the functions with independent fair signs. On an edge of \(M\), average first in the sign at a separating coordinate and use \((|a+b|+|a-b|)/2=\max(|a|,|b|)\). On an edge of \(B\), the expected absolute sum is convex in each difference in \([-1,1]\), so its maximum occurs at endpoints and equals \(c_k\).

In particular \(c_1=c_2=1\). For \(k=2\) the transformed functions are \(f_1+f_2\) and \(f_1-f_2\). This proves Erdős 23 when the two functions exist and \(e(G)\le n^2/5\). For \(e(G)\ge n^2/5\), putting a random vertex's neighborhood on one side gives the bound [directly](../reductions.md). Thus the two-function criterion has no density restriction. For three or four functions \(c_k=3/2\), which suffices up to \(e(G)=11n^2/75\).

For example, it suffices to cover \(M\) by \(k\) families, each joining two sets at mutual \(B\)-distance at least four. Take the distance to the first set truncated at four, using four for infinity. Conversely, a single function may separate several families.

## Why the two-function criterion cannot settle every graph

On \(\mathbb Z/13\mathbb Z\) join each vertex to its translates by \(\pm1,\pm5\). There are 26 edges and no triangle since sums of two steps are never steps. There are 26 distinct pentagons given by all translates of
\[
 (0,1,2,3,8),\qquad (0,5,10,2,1).
\]
The step counts in the first cycle are three of length 1 and two of length 5. In the second they are two of length 1 and three of length 5. Each edge belongs to exactly five of these cycles by translation, so \(|M|\ge\lceil26/5\rceil=6\). The cut with side \(\{0,2,4,6,8,10\}\) leaves one edge of length 1 and five of length 5 uncut, so the optimum is six. Since \(4\cdot6>26-6\), no optimum has the required pair of functions, even though \(6<13^2/25\).

## Reproducible finite test of the distance inequality

The C++17 [checker](check.cpp) uses the project's [graph generator](../research/g.hpp). It adjoins each independent neighborhood and identifies isomorphic extensions. It checks the number of types at every order and computes all cut sizes by inserting one vertex at a time. It fixes the last sign to account for complementation. On a nonbipartite graph it computes the distances by breadth-first search at **every** optimum. On a bipartite graph the sum is empty.

Run from this directory with `c++ -O3 -std=c++17 check.cpp -o /tmp/erdos23-distance && /tmp/erdos23-distance`. The default run stops at order 11. Pass `12` as an argument to include order 12, which needs about 4 GB of memory. The test passed through order 12. At order 11 there are 105,071 graphs and 225,479 optimum cuts of nonbipartite graphs with the last sign fixed. In 23 graphs every optimum uses at least two different distances. At order 12 there are 1,262,180 graphs and 2,920,513 such cuts. The largest sum is 130 against 144, and 1,143 graphs force two different distances. The finite test is independent of the all-orders arguments.
