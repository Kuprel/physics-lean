# An integer certificate for Erdős 23 on 25 vertices

**Theorem.** Every triangle-free simple graph on 25 vertices has a bipartition leaving at most 25 edges inside its two parts. The bound is sharp.

This is an independent computer-assisted proof of a finite case. The [Formal Conjectures project](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/23.lean) lists the 25-vertex case as solved by another argument using the [McKay catalogue](https://users.cecs.anu.edu.au/~bdm/data/graphs.html) and the high-density theorem of [Balogh, Clemen and Lidický](https://arxiv.org/abs/2103.14179). Neither result is needed here. [Cui Xinghui](https://certxiv.org/abs/certxiv:2612.00133v2) also gives a nine-vertex integer certificate and reports a Lean 4 formalization. The Python checker in this folder verifies its own certificate.

## Reproduce the calculation

Run the following in this directory with Python 3.9 or newer. Only the standard library is used.

~~~sh
python3 verify.py N25.json
~~~

The calculation takes about a minute on an Apple M3. The last two lines are

~~~text
Order 9 graphs 1897 largest -151997383431386585664
PASS  Every triangle-free graph on 25 vertices has a cut leaving at most 25 edges.
~~~

The SHA-256 digest of `N25.json` is `229b026515422e7fca1345fdbfce4599ca1d784a517ec70fd54e490354e9c4e0`. The file contains integer coefficients. A numerical optimization helped find them. Only the signs of exact integer expressions enter the proof.

## Proof

Suppose \(G\) has \(N=25\) vertices and every bipartition leaves at least \(D=26\) edges uncut. We form an expression \(P(G)\) which is nonnegative under this assumption. We then compute it as an average of strictly negative numbers.

Take a uniformly random **ordered** list \(R\) of \(r\) distinct vertices, called roots. Each entry of `terms` in the certificate specifies \(r\) and a labelled graph \(\tau\) on the roots. The entry contributes zero unless \(G[R]=\tau\), with labels in that order. For every other vertex \(x\), its profile is the subset of roots joined to \(x\). The following three kinds of contributions are added for each matching list. Take the expectation over \(R\) for each entry, then sum over the entries to get \(P(G)\).

### 1. Cuts

A record `[a,q,roots,outside]` specifies \(a\ge 0\), a positive integer \(q\), one number \(z_i\) for each root and one for each profile of an outside vertex. The checker requires \(-q\le z_i\le q\). Independently give each vertex a random sign of mean \(z_i/q\). The contribution is

\[
 2a\sum_{\{i,j\}\in E(G)}(q^2+z_i z_j)-4aDq^2 .
\]

An edge is uncut with probability \((1+z_i z_j/q^2)/2\), so the contribution equals \(4a q^2\) times the expected excess over \(D\). It is nonnegative by assumption. Importantly, the roots themselves have individual choices of sign.

### 2. Integer counts

For a record `[a,k,selected]` let \(C\) count the outside vertices with a selected profile. Since \(C,k\) are integers and \(a\ge0\), the contribution

\[
 a(C-k)(C-k-1)=a\big(C(C-1)-2kC+k(k+1)\big)
\]

is nonnegative. The first term uses ordered pairs of distinct outside vertices.

### 3. Squares of subgraph counts

For an entry with `vectors` let \(\ell=(9-r)/2\). For each \(\ell\)-set \(A\) outside the roots, let \(F_A\) be the isomorphism type of \(G[R\cup A]\) with all roots individually labelled and all vertices of \(A\) unlabelled. Each vector \(v\) assigns an integer to each type in `flags`. Include the nonnegative quantity

\[
 \left(\sum_{A}v(F_A)\right)^2 .
\]

When expanded, this sums over **all ordered pairs** \(A,B\), including pairs with a nonempty intersection and pairs with \(A=B\). For efficiency the checker precomputes \(\sum_v v(F)v(F')\) for each pair of types. These are scalar products of actual integer vectors, so no test of numerical positive semidefiniteness is needed.

### Reduction to nine vertices

Expand all three kinds of contributions for a fixed ordered root list. Group the summands by the **set of outside vertices used**. For example, an edge between two roots uses zero, an edge from a root to an outside vertex uses one, and the summand \(v(F_A)v(F_B)\) uses the set \(A\cup B\). No term uses more than \(9-r\) outside vertices.

For a certificate entry \(e\), write \(T_e(H,R)\) for the sum of the expanded summands whose outside set is exactly \(V(H)\setminus R\), taking zero for mismatched roots. The code computes this quantity in `Term.value`. Write \((a)_b=a(a-1)\cdots(a-b+1)\), with \((a)_0=1\).

Define \(Z(\varnothing)=0\). On a \(k\)-vertex graph \(H\) define the integer
\[
 Z(H)=
 \sum_{u\in V(H)} Z(H-u)
 +\sum_{e:\,r_e\le k}
 (N-r_e)_{k-r_e}
 \sum_{\text{ordered distinct }R\text{ in }H,\; \lvert R\rvert=r_e}
 T_e(H,R).
\]
The first sum counts repeated isomorphism types with their full multiplicity.

Let \(H_k\) be the subgraph induced on a uniformly chosen \(k\)-set of \(G\). We claim
\[
 P(G)=\frac{\mathbb E Z(H_9)}{9!}.
\]
Indeed, the expected deletion sum divided by \(k!\) equals \(\mathbb E Z(H_{k-1})/(k-1)!\). For the other sum take \(r=r_e\) and \(t=k-r\). Choosing an ordered \(r\)-tuple in \(H_k\) gives a uniform ordered root list in \(G\), followed by a uniform \(t\)-set outside it. There are \((k)_r\) choices of the tuple and
\[
 \frac{(N-r)_t (k)_r}{k!}=\binom{N-r}{t}.
\]
Thus after division by \(k!\) and averaging, this sum gives exactly the part of \(P(G)\) using \(t\) outside vertices. Sum the resulting identities over \(k=1,\ldots,9\) to prove the claim.

### Exhaustive check

Starting with the empty graph, `extensions` adds one new vertex adjacent to each possible independent subset. This generates every triangle-free graph by induction. Isomorphic graphs may be grouped because \(Z\) is invariant under relabelling. The routine `canonical` returns a relabelling of its input, so it can never identify two nonisomorphic graphs. For every root set `matches` includes each ordering yielding the prescribed labelled graph, including all its automorphisms.

The number of graphs checked at successive orders is \(1,2,3,7,14,38,107,410,1897\). The largest value of \(Z(H_9)\) is \(-151997383431386585664\). Consequently \(P(G)<0\), contradicting nonnegativity. This proves the upper bound.

For sharpness replace each vertex of a five-cycle by five independent twins and each edge by a complete bipartite graph. In a minimum cut-cost partition, each class can be moved to one side without increasing its cost, since all five twins have identical neighbors and no edges to each other. An odd cycle forces an uncut pair of adjacent classes. Exactly one such pair suffices, giving \(5\cdot5=25\) edges. \(\square\)

## File format and scope

The fields `N` and `n` give the graph order and sample order. `scale` records how the candidate coefficients were rounded and is ignored by the checker. The certificate has 129 cut records, 44 count records and 395 vectors. Vertices and bit positions start at zero. Graph bit \(i(i-1)/2+j\) represents the edge \(ij\) for \(i>j\). Profile bit \(i\) denotes adjacency to root \(i\).

The target \(D\), the number of choices of each outside set and the cut assignments depend on \(N\). This certificate gives no deduction of the bound for arbitrarily large orders.

