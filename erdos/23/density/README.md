# A density proof with eight and nine sampled vertices

**Theorem.** In a triangle-free graph with positive vertex weights summing to one, let \(p\) be the probability that two vertices drawn independently according to the weights form an edge. If \(p\ge 1/3\), some cut leaves at most \(1/25\) total edge weight uncut, with edge \(ij\) weighted by \(w_i w_j\). Equality for the best cut holds precisely on complete five-cycle blow-ups with weight \(1/5\) in each class.

For equal weights the condition is \(e(G)\ge N^2/6\), and the conclusion is \(D_2(G)\le N^2/25\). This proof uses its own certificates. [Balogh, Clemen and Lidický](https://arxiv.org/abs/2103.14179) state a wider high-density range in Theorem 2.

## Proof

Let \(D\) be the minimum total weight of the uncut edges, counting each edge once. Assume \(D\ge1/25\) and exclude the stated equality case. Draw \(n\) vertices independently with replacement. Record the graph on the positions, where repeated copies of a vertex are nonadjacent.

We will define an integer \(P\) on these ordered positions, adding several terms of nonnegative expectation. We use two certificates with different parameters.

- [Nine positions](from-third.json.gz) cover \(1/3\le p\le7/20\). This certificate does not need the exclusion of the equality case.
- [Eight positions](from-seven-twentieths.json.gz) cover \(7/20\le p\le1\). These use the [five-class lemma](../pentagon-cover.md).

### Density and cut terms

Write \([a,b]\) and \([e,f]\) for the pairs of integers specifying the lower and upper bounds \(a/b\le p\le e/f\). Both certificates use the ordered cost target \(2/25\).

Each entry in `terms` prescribes an ordered graph on the first \(r\) positions, called roots. Use the entry only when these positions induce exactly that graph in the indicated order. Let \(E\) be the indicator of the edge between the next two positions. Given the root identities, \(\mathbb E E=p\). Add
\[
  L(b E-a)+H(e-f E)
\]
where \(L,H\) are the nonnegative integer multipliers `lo` and `hi` in this entry. The expectation is nonnegative.

The profile of a vertex is the mask of its adjacencies to the roots, with the first root in bit zero. This also defines profiles for the original vertices used as roots. Let \(i,j\) be the profiles at the two positions used for \(E\). For each cut record `[c,q,v]` add
\[
 c\big(25 E(q^2+v_i v_j)-4q^2\big),
 \qquad c\ge0,\quad q>0,\quad |v_i|\le q .
\]
To see why, condition on the roots. Assign each original vertex of profile \(i\) a random sign with mean \(v_i/q\), independently across vertices. The conditional probability that the next pair forms an uncut edge, averaged over this cut, is
\[
 \mathbb E\left[E\,\frac{q^2+v_i v_j}{2q^2}\ \middle|\ \text{roots}\right]\ge 2D\ge2/25 .
\]
This counts ordered pairs. Repeated vertices have \(E=0\). Subtracting \(2/25\) and multiplying by \(50cq^2\) proves the claim.

### Squares and pentagons

When \(n-r=2\ell\), split the positions after the roots into two consecutive groups of length \(\ell\). For each group record its induced graph together with the roots, allowing arbitrary permutations within the group but keeping the roots fixed. Let \(F,F'\) be the resulting two types, indexed by `flags`. Edges between groups are ignored. For each row \(u\) of `vectors` add \(u(F)u(F')\). Conditional on the roots, independence and identical distribution of the groups make the expectation a square.

The last term uses the nonnegative multiplier \(c\) in `pentagon`. If the first five positions induce a five-cycle, add
\[
 c\big(200\,\mathbf1\{\text{position six has at most one neighbor among the five}\}-1\big).
\]
Add zero otherwise. A five-cycle has no two identical neighborhoods, so its positions use distinct vertices. Under our assumptions, the [five-class lemma](../pentagon-cover.md) guarantees that the conditional probability of the event is greater than \(1/200\). This proves nonnegativity for the last term as well.

### Integer contradiction

For each triangle-free graph \(G\) on the \(n\) positions, sum \(P\) over every permutation of these positions to obtain \(Z(G)\). Exchangeability gives \(\mathbb E Z=n!\,\mathbb E P\ge0\). The [integer checker](verify.py) computes the following maxima.

- On the 1,897 types with nine positions the maximum is \(-9876325464592787634484980\).
- On the 410 types with eight positions the maximum is \(-328638181737711505393808\).

Both maxima are strictly negative, giving a contradiction. For a complete five-cycle blow-up with equal class weights, [merging twins](../reductions.md) gives \(D=1/25\), since one edge must be deleted from a five-cycle and one suffices. \(\square\)

## Reproducing the calculation

Run `python3 -B verify.py` in this directory with Python 3.9 or later. Only the standard library is needed. The proof uses the integer coefficients in the two compressed JSON files. It does not require reproducing the numerical search for those coefficients.

The checker adds one vertex at a time with every independent set as a possible neighborhood. Deleting a vertex from any triangle-free graph proves by induction that this covers every possible input. Each canonicalization only permutes vertices, leaving \(Z\) invariant. In an integer encoding of a labelled graph the edge between \(i>j\) occupies bit \(i(i-1)/2+j\), starting at zero.

For a root set the checker matches every ordering giving the required root graph. Among the \(t=n-r\) remaining positions each unordered pair occurs first in \(2(t-2)!\) orders. Each choice of a first group for a square occurs in \((\ell!)^2\) orders. For a pentagon and sixth position the factor is \(5!(n-6)!\). These multiplicities give the full permutation sum without explicitly iterating over \(n!\) orders for every graph.

