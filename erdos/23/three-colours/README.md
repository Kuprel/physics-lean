# Erdős 23 for all 3-colourable triangle-free graphs

**Theorem.** Let \(G\) be a finite triangle-free graph with a proper colouring using at most three colours. For any positive vertex weights \(w_v\) summing to one, there is a cut for which the total weight of uncut edges is at most \(1/25\), with edge \(uv\) weighted by \(w_u w_v\). Equality for the best cut holds precisely for a complete blow-up of a five-cycle in which each class weighs \(1/5\).

For equal weights this proves \(D_2(G)\le N^2/25\) at every order \(N\). The three colour classes can have arbitrary sizes. There are no degree or density assumptions. Vertices of weight zero can be discarded before applying the result.

The proof combines an elementary [lemma about five classes](../pentagon-cover.md) with an [integer certificate](certificate.json.gz) and [checker](verify.py). It does not use a density theorem for [Erdős 23](https://www.erdosproblems.com/23).

## Proof

Write \(D\) for the smallest uncut edge weight with each edge counted once. Suppose \(D\ge 1/25\), and suppose the graph is not a balanced complete blow-up of the pentagon. Fix a proper colouring with colours numbered \(0,1,2\). Draw seven vertices independently according to the weights, allowing repetitions. Record the simple graph on the seven **positions** and their colours. Two copies of a vertex are nonadjacent.

We define a sum \(P\) of integer functions of these seven positions. Every summand has nonnegative expectation. All the coefficients and sign assignments in the following description are given explicitly by the certificate.

### A pentagon test

If the first five positions induce a cycle of length five, add
\[
 c\big(200\,\mathbf1\{\text{position six has at most one neighbor among the first five}\}-1\big),
\]
where \(c\) is the nonnegative integer in `pentagon`. Otherwise add zero. Such a cycle uses five distinct vertices, since different vertices of a five-cycle have different neighborhoods within the cycle. The [five-class lemma](../pentagon-cover.md) gives conditional probability greater than \(1/200\) for the indicated event, so the expectation is nonnegative.

### Cut tests

Each entry of `terms` specifies an ordered graph on \(r\) vertices with exact colour names. Use the entry only when the first \(r\) positions, called roots, have this graph and these colours in the prescribed order.

The profile of a vertex is its adjacency mask to the ordered roots plus \(2^r\) times its colour. This definition includes the roots themselves. A cut record `[a,q,v]` has \(a\ge0,\ q>0\), with \(|v_i|\le q\) for each profile \(i\). For the first two draws after the roots, with profiles \(i,j\) and edge indicator \(E\), add
\[
 a\big(25 E(q^2+v_i v_j)-4q^2\big).
\]
Here the certificate uses \(q=1\) throughout. Conditional on the root identities, give each original vertex of profile \(i\) a random sign with mean \(v_i/q\), independently between vertices. An ordered pair of independently drawn vertices has probability at least \(2D\ge2/25\) of forming an uncut edge under any sign assignment. Averaging over the signs and multiplying the excess above \(2/25\) by \(50a q^2\) proves nonnegativity of the conditional expectation. Repeated draws of the same vertex contribute zero to the edge term.

### Square tests

For an entry with \(7-r=2\ell\), split the remaining positions into two consecutive groups of size \(\ell\). Each group together with the roots has a type, called a flag, specified by its graph and colours. Keep the roots fixed in order and allow permutations within the group. Ignore edges between groups. For each row \(v\) of `vectors`, add
\[
 v(F)v(F'),
\]
where \(F,F'\) are the two flags, indexed by `flags`. Given the root identities the two groups are independent and identically distributed, so the conditional expectation is a square. The same entry may have both cut and square tests.

### Integer verification

For a properly coloured triangle-free graph \(H\) on seven positions, let \(Z(H)\) be the sum of \(P\) over all \(7!\) orderings of the positions and all six permutations of the three colour names. For every renaming the original graph is still properly coloured. Exchangeability of the draws and the preceding tests give \(\mathbb E Z\ge0\).

The checker enumerates all 1,512 possible types of \(H\) up to vertex and colour permutations. It computes the largest value of \(Z\) as
\[
 \boxed{-4415343123766279918800}<0.
\]
This contradicts \(\mathbb E Z\ge0\). Finally a complete pentagon blow-up with the stated weights has \(D=1/25\), by [merging twins](../reductions.md) and the fact that the five-cycle requires deletion of one edge. \(\square\)

## Reproducing the calculation

Run `python3 -B verify.py` from this directory with Python 3.9 or newer. The checker needs only the standard library. It uses integer arithmetic throughout. The numerical search for coefficients is outside the proof. There are 678 cut tests and 1,263 square tests. The SHA-256 digest of the compressed certificate is `4c561ad9466f7bcca5e04bfbe6d747eceeb920673ddb985c73edca6a89d47ae8`.

For the enumeration, the checker starts with an empty graph and adds one position at a time. It tries every independent set as the neighborhood of the new position and every colour absent from that neighborhood. Deleting the last position shows this covers every allowed graph. The routine `canonical` groups outputs using only permutations of vertices and colour names, which leave \(Z\) unchanged.

To sum permutations efficiently, the checker chooses the root set and matches every ordering and colour renaming giving the required labelled type. For a cut it chooses the next two positions as an unordered pair and multiplies by \(2(7-r-2)!\). For squares it chooses the first group and multiplies by \((\ell!)^2\), using integer scalar products to sum over the vectors. For the pentagon test it chooses the five positions and the sixth one, then multiplies by \(6\cdot 5!\).

Each graph is encoded with the edge between \(i>j\) in bit \(i(i-1)/2+j\), starting from zero. Colour names are stored in two bits per vertex starting with vertex zero in the least significant bits. Each flag has the roots first.

