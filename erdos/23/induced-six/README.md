# A necessary range for induced six-cycles

**Theorem.** Let \(G\) be a triangle-free graph on \(N\) vertices and let \(I_6\) be the number of six-element sets that induce a cycle of length six. If
\[
 I_6\le \frac{N^6}{720000}
 \qquad\text{or}\qquad
 I_6\ge \frac{N^6}{187200},
\]
then a bipartition leaves at most \(N^2/25\) uncut edges. Equality for the best cut is possible only for a balanced complete pentagon blow-up.

In particular the result applies to graphs without an **induced** six-cycle. A six-cycle with an extra edge between two opposite vertices does not count toward \(I_6\).

## Weighted statement

Give the vertices positive weights summing to one and give an unordered edge \(uv\) weight \(w_uw_v\). Write \(D\) for the minimum uncut weight, \(p\) for the probability that two independent samples are adjacent and \(q\) for the probability that six independent samples induce a six-cycle on their positions.

Assume \(D\ge1/25\) and that the graph is not a complete blow-up of the pentagon with each class of weight \(1/5\). Then
\[
 \boxed{\frac{1}{1000}<q<\frac{1}{260}} .
\]
For equal vertex weights, \(q=720 I_6/N^6\). Indeed repeated vertices cannot occur in the event defining \(q\), because two positions with the same vertex would have identical neighborhoods and no two vertices of the six-cycle do. Each qualifying set allows \(6!\) orderings. This proves the unweighted implication from the weighted one.

## Proof

By the [density theorem](../density/README.md) we may assume \(p\le 1/3\). Use the [lower certificate](lower.json.gz) under the hypothesis \(q\le1/1000\), and the [upper certificate](upper.json.gz) under the hypothesis \(q\ge1/260\).

Draw nine positions independently, with replacement. Mark the edges between their sampled vertices. Repetitions are nonadjacent. For each record use its terms only when the indicated ordered graph occurs on the first \(r\) positions, called roots. We form an integer function \(P\) of the nine samples by adding the following terms.

* **Cycles.** For \(r=3\), let \(J\) indicate that the last six positions induce a six-cycle. Add \(c(1-1000J)\) in the lower certificate or \(c(260J-1)\) in the upper certificate, with nonnegative integer multiplier \(c\) in `six`. Since the last six samples are independent of the roots, their event has conditional probability \(q\). Each term has nonnegative expectation under its hypothesis.
* **Density.** Write \(E\) for the edge indicator between the first two positions after the roots. A coefficient \(c\) in `hi` adds \(c(1-3E)\), with conditional expectation \(c(1-3p)\ge0\). Any `lo` coefficient adds a nonnegative multiple of \(E\).
* **Cuts.** A vertex's profile is its mask of adjacencies to the roots, with bit zero for the first root. The first two positions after the roots have profiles \(i,j\). A record `[a,s,v]` adds
  \[
   a\big(25E(s^2+v_iv_j)-4s^2\big),\qquad
   a\ge0,\quad s>0,\quad |v_i|\le s .
  \]
  Conditional on the root identities give every original vertex an independent sign with mean \(v_i/s\) on profile \(i\). Denote the resulting uncut edge weight by \(D'\). The expected contribution of the term is \(50as^2\) times the conditional mean of \(2D'-2/25\), which is nonnegative by the definition of \(D\). The use of independent signs is valid for all edges because their endpoints are distinct.
* **Squares.** For \(9-r=2\ell\), split the remaining positions into two groups of size \(\ell\). For each group record its graph together with the roots, preserving all root labels while allowing permutations within the group. Use their indices \(F,F'\) in `flags`. For each row \(v\) in `vectors` add \(v(F)v(F')\). The groups are independent with the same distribution given the root identities, so the conditional expectation is a square.

Thus \(\mathbb E P\ge0\). On each possible unlabelled graph \(H\) of the nine positions, let \(Z(H)\) be the sum of \(P\) over all \(9!\) orders. By exchangeability \(\mathbb E Z=9!\mathbb E P\ge0\).

The [checker](verify.py) enumerates all 1,897 types by extending smaller graphs by one vertex with an arbitrary independent neighborhood. Every triangle-free graph arises by this procedure, as seen by deleting its last vertex. The canonical form only relabels vertices. It refines vertex classes using neighbor counts and tries all tied choices up to exchanges of identical twins. To sum the orders the checker chooses the roots, accounts for each admissible ordering, and then counts the orders of the unused vertices. For cycle terms any of the \(6!\) orders gives the same indicator. On six positions in a triangle-free graph every degree is two exactly when they induce a six-cycle, because the alternative of two triangles is forbidden.

Both calculations use integers. The maximum \(Z(H)\) is \(-15323447659475298963255120\) for the lower certificate and \(-4109486074140639743842164\) for the upper certificate. Each is negative, giving the required contradiction in both cases. \(\square\)

## Reproduction

Run `python3 -B verify.py` here with Python 3.9 or newer. It checks both files by default, using only the standard library. Run `python3 -B ../density/verify.py` to reproduce the dense range.

The lower certificate contains 196 cuts and 3,270 squares. The upper certificate contains 270 cuts and 3,345 squares.

