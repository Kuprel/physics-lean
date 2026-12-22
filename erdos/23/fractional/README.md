# A fractional colouring bound for Erdős 23

**Theorem.** Let \(G\) be a finite triangle-free graph with nonnegative vertex weights \(w_i\) summing to one. If the positive-weight subgraph has fractional chromatic number at most \(17/6\), some bipartition leaves at most \(1/25\) total uncut edge weight, counting each edge \(ij\) with weight \(w_iw_j\). Equality for the best bipartition holds precisely when the positive-weight graph is a complete blow-up of a five-cycle with weight \(1/5\) in each class.

In particular the unweighted bound is \(D_2(G)\le N^2/25\). One sufficient condition is an assignment to each vertex of six colours from a palette of seventeen, with disjoint sets on adjacent vertices. Choosing a uniform colour then gives the random independent set used below.

## Proof

Discard zero-weight vertices. Write \(W_{ij}\) for adjacency and \(p=\sum_{i,j}w_iw_j W_{ij}\). The [density theorem](../density/README.md) proves the result including the equality statement for \(p\ge1/3\). We will show strict inequality in the rest of the range. Assume \(p\le1/3\) and that for every sign assignment \(\sigma\), the ordered cost satisfies
\[
 \sum_{i,j}w_iw_j W_{ij}\frac{1+\sigma_i\sigma_j}{2}\ \ge\ \frac2{25}.
 \tag{1}
\]

A fractional colouring gives nonnegative weights on independent sets whose sum is at most \(17/6\) and whose sum over sets containing any given vertex is at least one. Add weight to the empty set to make the total exactly \(17/6\), and divide by that total to obtain a probability distribution. Each vertex is included with probability \(p_i\ge6/17\). Retain each included vertex \(i\) with probability \(6/(17p_i)\). The resulting random independent set \(I\) satisfies
\[
 \Pr(i\in I)=6/17\quad\text{for every vertex }i.
 \tag{2}
\]

Draw eight independent vertices with replacement according to \(w\), independently of \(I\). Use the **same** set \(I\) to mark each position whose vertex is in \(I\). Repeated copies of a vertex are nonadjacent. The induced graph on the positions is triangle-free and its marked positions are independent in the graph.

We construct an integer \(P\) from this ordered marked sample using [the certificate](certificate.json.gz). Its terms have nonnegative expectations by the following arguments.

### One specified position

Forget all marks. Consider the isomorphism type of the graph with its first position distinguished. Let \(y\) be the signed integer given in `equality` for this type and \(M\) the mark bit of that position. Add
\[
 y(17M-6).
\]
Conditional on all eight vertex identities, this has mean zero by (2). In particular this step does not condition on the other marks or assume they are mutually independent.

### Rooted tests

Each record in `terms` specifies the labelled marked graph on the first \(r\) positions. Its contribution is zero unless that graph occurs. Condition on \(I\) and on the root vertices themselves. Remaining positions are still independent draws. The profile of any vertex is the bit pattern of its adjacencies to the roots followed by its mark bit.

* For a cut record `[c,q,v]` we have \(c\ge0,\ q>0,\ |v_j|\le q\). Let \(j,k\) be the profiles of the next two positions and \(E\) their adjacency bit. Add
  \[
   c\bigl[25E(q^2+v_jv_k)-4q^2\bigr].
  \]
  Give each original vertex an independent sign with mean \(v_j/q\) on profile \(j\). The conditional expectation of this term is \(50cq^2\) times the expected ordered cost minus \(50cq^2(2/25)\), hence nonnegative by (1). A repeated draw gives \(E=0\), so agreement of a vertex with itself causes no issue.
* For \(r=6\), the nonnegative integer `cap` multiplies \(1-3E\). This has nonnegative conditional expectation since \(p\le1/3\).
* For \(8-r=2\ell\), split the remaining positions into two consecutive groups of size \(\ell\). Each group together with the roots gives a marked graph type with roots labelled and the other positions unordered. Write \(F,F'\) for these two types. Each row \(v\) of `vectors` assigns integers to the types in `flags`. Add \(v(F)v(F')\). Given \(I\) and the roots, \(F,F'\) are independent with the same distribution. Each such term therefore has conditional expectation equal to a square.

### Integer check

For each marked graph \(H\) let \(Z(H)\) be the sum of \(P\) over the \(8!\) permutations of its positions. By exchangeability, \(\mathbb E Z=8!\,\mathbb E P\ge0\).

The [checker](verify.py) constructs all 12,154 possible marked triangle-free graph types. It starts with the empty graph and adds one vertex with any independent neighborhood, permitting a new mark whenever that neighborhood contains no mark. Deleting the last vertex proves completeness by induction. The canonical labelling starts with mark classes and refines by degrees into each cell. It tries unresolved choices up to exchanges of vertices with identical neighborhoods in a cell. These exchanges preserve all edges and marks. Keeping one copy of each resulting labelled graph only removes isomorphic duplicates.

For the first test the program sums over the distinguished position and multiplies by \(7!\). For each rooted record it chooses the root positions and counts every ordering that realizes the specified labelled marked graph. A pair test on the other \(t=8-r\) positions uses each unordered pair with multiplicity \(2(t-2)!\). For a square, each choice of the first half has multiplicity \((\ell!)^2\), and the complementary halves run in reverse lexicographic order. Integer dot products sum all rows of `vectors` at once.

The largest \(Z(H)\) is
\[
 -689137550588079792129968<0.
\]
This contradicts its nonnegative expectation, proving the theorem. \(\square\)

## Reproduction

Run the following in this directory with standard Python 3.9 or newer.

```sh
python3 -B verify.py
```

There are 2,022 pointed equalities, 2,066 cut records, 117 density terms and 11,217 square terms. No solver or floating point arithmetic is needed. Graphs use the bits of the strict lower triangle in row order, starting with the least significant bit. Marks use one bit per position. In `equality` the layout is `[graph, distinguished_position, coefficient]` with positions numbered from zero.

