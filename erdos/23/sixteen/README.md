# Triangle-free targets on at most sixteen vertices

**Theorem.** Suppose \(G\) has a homomorphism to a triangle-free simple graph \(H\) on at most 16 vertices. Then \(G\) has a bipartition leaving at most \(N^2/25\) uncut edges, whatever the number \(N\) of vertices of \(G\).

More generally, assign the vertices of \(G\) positive weights of total one. Give each unordered edge \(xy\) weight \(w_xw_y\). The minimum uncut weight \(D\) satisfies \(D\le 1/25\). Equality holds precisely for a complete blow-up of a pentagon with each class of weight \(1/5\).

A homomorphism maps the ends of every edge to the ends of an edge. Equivalently, this theorem allows arbitrary subgraphs of blow-ups of any of the indicated targets. In particular it applies to a triangle-free graph having at most sixteen distinct open neighborhoods, since vertices with identical neighborhoods can be identified.

## Reduction to a weighted target

Sum the weights in each fiber of the map to \(H\). A cut of \(H\) pulls back to a cut of \(G\), whose uncut weight is at most that of the target. This reduces the upper bound to the weighted case on at most sixteen vertices.

Let \(p\) be the probability that two independent samples from the weighted target are adjacent. If \(p\ge 1/3\), the [density theorem](../density/README.md) applies after discarding zero weights. Its equality case also transfers. The completion of \(G\) over the target is then a balanced complete pentagon blow-up. If any edge of this completion is missing, choose a cut of the pentagon leaving just the pair of classes containing that edge uncut. This gives a strict saving. Conversely the balanced complete pentagon blow-up attains equality by the [twin argument](../reductions.md).

It remains to prove that \(p\le1/3\) and \(D\ge1/25\) are incompatible on the weighted target. Here \(D\) denotes the minimum for the target. The following proof uses [one integer certificate](certificate.json.gz).

## Two different sampling laws

Pad \(H\) with isolated vertices of weight zero to have exactly \(K=16\) vertices. Pick \(T\) uniformly from these sixteen vertices. Independently sample \(X_1,\ldots,X_8\) with replacement from the prescribed weights. Form the induced graph on the **positions**, with a nonedge for equal samples. The mark at position \(i\) is

* \(2\) if \(X_i=T\),
* \(1\) if \(X_i\) is a neighbor of \(T\),
* \(0\) otherwise.

The positions marked \(1\) are independent. Every position marked \(2\) is adjacent to exactly those marked \(1\).

For a position \(j\), delete that position and consider the resulting graph on seven positions. Let \(F_j\) mark by a single bit the neighbors of \(T\) in that graph, and let \(G_j\) mark instead the neighbors of \(X_j\). For **every** real function \(h\) on such graphs with binary marks we have
\[
 \mathbb E\left[K\mathbf 1_{\{X_j=T\}} h(F_j)-h(G_j)\right]=0. \tag{1}
\]
Indeed, condition on all eight \(X_i\). The event has probability \(1/K\), and on the event the two marked graphs coincide. This identity is the only step that uses the bound on the order of the target. It requires no lower bound on the positive weights.

## Certificate

For each of the \(8!\) orders of the positions, add the expression inside (1) for the first position, with the integer function \(h\) specified by `root` in the certificate. This sums to \(7!\) times the sum over the eight possible choices of \(j\). Its expectation is zero.

For each order also add the following terms from `terms`. A record is used only when the ordered graph and marks of the first \(r\) positions, called roots, match its specifications. Condition on \(T\) and the identities at the roots. The remaining positions are still independent samples from the weights.

* **Density.** With \(r=6\), write \(E\) for the edge indicator on the two remaining positions. Add \(a(1-3E)\) where \(a\ge0\) is `cap`. Its conditional expectation is \(a(1-3p)\ge0\).
* **Cuts.** A profile consists of the mark and the mask of adjacencies to the \(r\) ordered roots. The index is \(2^r\) times the mark plus the mask, with the first root in the lowest bit. Let \(i,j\) be the profiles of the first two positions after the roots and \(E\) their edge indicator. For each record `[a,q,v]` add
  \[
     a\big(25 E(q^2+v_i v_j)-4q^2\big)
     \qquad (a\ge0,\ q>0,\ |v_i|\le q).
  \]
  Give each target vertex an independent random sign with mean \(v_i/q\) for its profile \(i\). Every edge has distinct endpoints. Thus the expectation of this term is \(100 a q^2(\mathbb E D'-1/25)\), where \(D'\) is the uncut weight of this random cut. Since \(D'\ge D\ge1/25\), the expectation is nonnegative.
* **Squares.** When \(8-r=2\ell\), split the last positions into two groups of size \(\ell\). For each group look up the marked graph it forms with the roots in `flags`, keeping root labels and allowing any order within the group. If the indices are \(i,j\), add \(v_i v_j\) for each row \(v\) in `vectors`. Conditional on \(T\) and the roots these indices are independent and identically distributed, so each product has expectation \((\mathbb E v_i)^2\ge0\).

Consequently the sum \(Z\) over the orders has nonnegative expectation. The [checker](verify.py) evaluates \(Z\) on every triangle-free marked graph satisfying the two marking rules. There are 14,773 types, and the maximum is
\[
 -82\,281\,182\,163\,463\,430\,694\,384 < 0 .
\]
This contradicts nonnegative expectation and proves the theorem. \(\square\)

## Checking the computation

Run `python3 -B verify.py` here, with Python 3.9 or newer. This takes a few minutes and uses only the standard library. To check the separate dense range run `python3 -B ../density/verify.py`.

Starting with the empty graph, the checker adds one vertex with every possible independent neighborhood and legal mark. Deleting a position preserves all the rules, so this reaches every required graph. The canonical form groups vertices by mark, refines by neighbor counts, and checks tied choices up to exchanges of vertices with identical neighborhoods. It only relabels the graph. For each set of roots, the checker counts all matching orders. Each unordered pair of unused positions in a cut term occurs first in \(2(8-r-2)!\) orders. Each ordered split in a square term occurs \((\ell!)^2\) times. All computations use integers.

