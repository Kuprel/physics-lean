# A large independent set suffices in every order

**Theorem.** Let \(G\) be a finite triangle-free simple graph with nonnegative vertex weights \(w_i\) of sum one. If an independent set has weight at least \(13/30\), there is a cut of ordered cost strictly below \(2/25\).

In particular, if an \(N\)-vertex triangle-free graph has at least \(13N/30\) independent vertices, a bipartition leaves fewer than \(N^2/25\) edges inside its parts. The same follows if a single vertex has degree at least \(13N/30\), since its neighbors are independent.

This is a computer-assisted partial result on [Erdős 23](https://www.erdosproblems.com/23). A related [five-draw argument](https://itsdavis.com/solved-conjectures/results/erdos-23-vega/independence/) gives \(47/100\) as an upper bound for the independent mass of a counterexample at maximizing weights. The certificate here works for **arbitrary weights**, with no optimization over weights or external density theorem.

## Proof

Write \(W_{ij}\) for adjacency. Suppose that for every sign assignment \(\sigma\) the ordered cost
\[
 \sum_{i,j} w_i w_j W_{ij}\frac{1+\sigma_i\sigma_j}{2}
\]
is at least \(2/25\). Mark an independent set of weight **exactly** \(a/b=13/30\). If necessary split a vertex into two nonadjacent twins with identical neighbors. Moving the twins to the better of the two sides cannot increase the cut cost, so the hypothesis remains valid after splitting.

Draw eight vertices independently with replacement and record the induced graph and the marks of the eight **positions**. Two positions sampling the same vertex are nonadjacent. The resulting marked graph is triangle-free with no edge between marks. We construct an integer function of this sample with nonnegative expectation, using three kinds of summands in [the certificate](threshold-13-30.json.gz).

### Mark probabilities

For each marked isomorphism type on the first seven positions, let \(y\) be its signed integer coefficient in `equality`. Write \(I\) for the mark of position eight, equal to zero or one. The expression
\[
 y(bI-a)
\]
has expectation zero by independence of the last draw.

### Cuts

For an entry in `terms`, use the first \(r\) positions as ordered roots. Use this entry only if their **labelled** marked graph matches the entry exactly. A vertex has a profile consisting of its adjacency bits to the roots, followed by its own mark bit. This defines the profile for every vertex of the original graph, including the vertices drawn as roots.

Each cut record `[c,q,v]` has \(c\ge0\), \(q>0\) and \(-q\le v_i\le q\) on every profile \(i\). Cut records use \(r=5\) or \(6\). If the first two positions after the roots have profiles \(i,j\) and adjacency bit \(E\), add
\[
 c\big[25E(q^2+v_i v_j)-4q^2\big].
\]
To check its expectation, fix the identities of the roots. Independently give each original vertex of profile \(i\) a sign of mean \(v_i/q\). The displayed expression has conditional mean \(50cq^2\) times the expected ordered cost of this cut minus \(50cq^2(2/25)\). This is nonnegative by hypothesis. Repeated draws of the same vertex contribute zero to the edge term because \(W_{ii}=0\).

### Squares

For an entry of root size \(r=0,2,4,6\), divide the remaining \(8-r=2\ell\) positions into two ordered groups of size \(\ell\). Each group together with the roots forms a marked graph in which root labels are fixed and the additional positions may be permuted. Call these two types \(F,F'\). Each row \(v\) of `vectors` assigns integers to the types in `flags`. Add
\[
 v(F)v(F').
\]
Conditional on the actual roots, \(F,F'\) are independent and identically distributed. Their edges to the roots and within their own group suffice to determine each type. The conditional expectation is a square.

### Exact sign check

Let \(P\) be the sum of all these expressions. We have shown \(\mathbb E P\ge0\). For a marked graph \(H\) on eight positions, let \(Z(H)\) be the sum of \(P\) over all \(8!\) permutations of those positions. Exchangeability gives \(\mathbb E Z=8!\,\mathbb E P\).

The [checker](verify.py) calculates \(Z\) with integer arithmetic. It groups permutations as follows.

* For the mark term, choose the last position and multiply by \(7!\).
* For each other entry, choose the root set, then count every ordering of it giving the specified labelled graph and marks. This includes all automorphisms preserving the marks.
* For a cut, choose two positions from those left after the roots and multiply by two for their orders. There is at most one unused position. For the squares, sum over every choice of the first half and multiply by \((\ell!)^2\). In lexicographic order the complements run in reverse order. For efficiency the checker uses integer scalar products to sum over the rows of `vectors`.

Starting from the empty graph, the checker adds one vertex with each possible independent neighborhood, trying both marks whenever allowed. Deleting a vertex shows inductively that this generates every eligible marked graph. The canonical form is invariant under relabelling. Its initial cells depend on the marks. Subsequent refinement depends on degrees into each ordered cell, and all unresolved choices are tried up to exchanges of vertices with identical neighborhoods in the same cell. Grouping by isomorphism is sound since `canonical` only relabels vertices, preserving marks, and \(Z\) is invariant under relabelling.

There are 12,154 types at order eight. The largest value of \(Z\) is
\[
 -689692134646651222597620 < 0.
\]
Thus \(\mathbb E Z<0\), a contradiction. \(\square\)

At a counterexample, every vertex has degree strictly less than \(13/30\) in the weighted normalization. This follows by applying the theorem to its neighborhood. In particular, at order 30 every hypothetical counterexample has maximum degree and independence number at most 12. The threshold is a sufficient condition. An independent set in a balanced five-cycle blow-up can have weight \(2/5\), and that example attains equality.

## Reproduce

With Python 3.9 or newer, run in this directory

```sh
python3 verify.py
```

The check takes a few minutes on an Apple M3. The checker uses the standard library only. It requires no optimization solver. The numerical search that suggested the certificate is outside the proof. The compressed JSON file contains 1,568 cuts and 8,956 square terms. Its SHA-256 digest is `d43b1bfca841fddf62701a68295dc5b838183df780aa8cd91c1c6c29dc05853d`.

Vertex numbers start at zero. Edge \(ij\), where \(i>j\), occupies bit \(i(i-1)/2+j\). Mark bit \(i\) is the mark of vertex \(i\). The equality records are `[graph, mask, y]`. A flag is a pair `[graph, mask]` with roots first.


The earlier [7/16 certificate](threshold-7-16.json.gz) remains available and can be checked by passing its filename to the same script.

## Smaller example

The same checker also accepts a [shorter certificate](certificate.json) with seven positions and threshold \(179/400\). The proof above applies with one fewer position throughout. It uses five roots for the cuts, one, three or five roots for the squares, and six for the mark probabilities.

```sh
python3 verify.py certificate.json
```

This check takes a few seconds. It covers 2,022 marked graphs, with largest coefficient \(-1710183366485168400\).
