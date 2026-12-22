# Erdős 23 for graphs mapping to Vega graphs

**Theorem.** If a finite graph admits a homomorphism to an Andrásfai graph or a Vega graph, it has a bipartition leaving at most \(N^2/25\) uncut edges. More generally assign positive weights \(w_v\) of sum one and count each edge \(uv\) with weight \(w_u w_v\). The minimum uncut weight \(D\) is at most \(1/25\), with equality precisely for complete pentagon blow-ups of equal total weight in each class.

The class includes subgraphs of arbitrary blow-ups. No minimum degree condition is imposed. There is also a consequence for the possible structure of a counterexample [below](#a-necessary-configuration-in-any-maximal-counterexample).

## Encoding the graphs

We use the description in [Bispo, Mendonça and Mota, Section 2](https://arxiv.org/pdf/2612.17292#page=2). For index \(i\ge 2\), write the vertices of the Andrásfai graph in the order
\[
 R_0,B_0,G_0,R_1,B_1,G_1,\ldots,R_{i-2},B_{i-2},G_{i-2},R_{i-1},B_{i-1}.
\]
Two vertices in this order are adjacent precisely when the letter of the second follows that of the first in \(R\to B\to G\to R\). Thus the conditions are \(j\le k\) for \(R_jB_k\), \(k\le\ell\) for \(B_kG_\ell\) and \(\ell<j\) for \(G_\ell R_j\).

For the full Vega graph add
\[
 x_R,x_B,x_G,y_R,y_B,y_G,x,y .
\]
Both \(x_C,y_C\) join all base vertices of letter \(C\). Join \(x_C\) to \(y_D\) for \(C\ne D\), join \(x\) to all \(x_C\), join \(y\) to all \(y_C\), and join \(x\) to \(y\). These are all the additional edges. The variants delete \(y\), \(R_0\), both or neither. Every base graph is already a subgraph of a full Vega graph, and index one for the base is just an edge.

All these graphs are triangle-free. In an ordered base triple, edges from first to second and second to third rule out an edge from first to third. The additional vertices form a bipartite graph. Their neighbors in the base are independent and neighboring additional vertices have disjoint base neighborhoods.

Given a homomorphism, complete every possible edge over each target edge. The graph becomes a blow-up of the target, allowing empty classes. This can only increase \(D\). Write \(p=2\sum_{uv\in E}w_uw_v\) for this completion, counting each unordered edge once in the sum. If \(p\ge 1/3\), the [density theorem](../density/README.md) gives the result. If the completion is a balanced complete pentagon blow-up, any missing positive-weight edge makes the original bound strict. Choose a cut of the pentagon leaving only the class pair containing the missing edge uncut.

## A local condition on five positions

For the remaining range \(p\le 1/3\), use the proper colouring that assigns the values
\[
 (1,2,3,\ 0,1,1,\ 2,3,2,\ 2,1)
 \quad\text{to}\quad
 (R,B,G,\ x_R,x_B,x_G,\ y_R,y_B,y_G,\ x,y)
\]
in order. Colour zero is distinguished. The other three names may be permuted.

The following stronger statement is convenient. Suppose a triangle-free graph with a proper colouring by these four names has the following property. Every five positions, allowing repeated vertices, give a coloured induced graph obtainable by this rule.

1. Take a word of length \(j\in\{0,\ldots,5\}\) on \(R,B,G\), with edges as in the ordered base above.
2. Append a multiset of \(5-j\) additional letters from the eight added vertices, with their stated adjacencies. Copies of one added letter are independent.
3. Apply the stated colouring. Reorder the positions and optionally permute names \(1,2,3\).

Then **if \(p\le1/3\), the ordered cost \(2D\) is strictly below \(2/25\)**. The property holds for all completed Vega blow-ups. Simply put the sampled base vertices in their base order, with repetitions consecutive, then list the extra vertices. The property need not be checked on an incomplete subgraph because the completion argument already applies.

## Proof of the stronger statement

Suppose every cut has ordered cost at least \(2/25\). Sample seven vertices independently from the weights. Record their colours and the edges between positions, using no edge between copies of the same vertex.

Use the [integer certificate](certificate.json.gz) to form a sum \(P\) of functions of the sample. Each record is applied only when the first \(r\) positions have exactly the specified labelled coloured graph. In these records a profile consists of a vertex's \(r\) adjacency bits to the roots followed by its colour, with index equal to the adjacency mask plus \(2^r\) times the colour.

* **Density.** For \(r=5\), a nonnegative multiplier \(c\) in `cap` contributes \(c(1-3E)\), where \(E\) is the edge bit between the final two positions. Its conditional expectation is \(c(1-3p)\ge0\).
* **Cuts.** An entry `[a,q,v]` with \(a\ge0\), \(q>0\) and \(|v_i|\le q\) contributes
  \[
  a\big(25E(q^2+v_iv_j)-4q^2\big)
  \]
  using the first two positions after the roots, their profiles \(i,j\) and their adjacency \(E\). Conditional on the root identities, choose independent signs for all original vertices with mean \(v_i/q\) on profile \(i\). The conditional expectation of the contribution is \(50aq^2\) times the expected ordered cost minus \(50aq^2(2/25)\), which is nonnegative. Sampling a vertex twice gives edge bit zero.
* **Squares.** When \(7-r=2\ell\), split the other positions into two groups of \(\ell\). For each group take its coloured induced graph together with the roots, fixing root labels and ignoring the order within the group. Denote the resulting two indices in `flags` by \(F,F'\). For each row \(v\) in `vectors` add \(v(F)v(F')\). Conditional on the actual roots the groups give independent, identically distributed indices. Thus the conditional expectation is a square.

Consequently \(\mathbb E P\ge0\). For a possible coloured sample \(H\), sum \(P\) over its \(7!\) position orders and the six permutations of the three ordinary colour names. Call the sum \(Z(H)\). Each global colour renaming preserves the hypotheses and the preceding expectation argument, so \(\mathbb E Z\ge0\).

The [checker](verify.py) enumerates 247 five-position types by the word rule. It extends them by one position at a time, trying all independent neighborhoods and all compatible colours. An extension is retained exactly when every one-position deletion belongs to the preceding collection. This is sufficient because every five-subset of a larger sample survives in such a deletion. There are 1,095 six-position types and 5,233 seven-position types. The canonical form only relabels vertices and ordinary colours. Within each colour it refines by neighbor counts and tries the remaining choices except for interchangeable twins.

The checker groups the permutations by root set, root order and renaming. For cut terms each unordered pair outside the roots is counted in both orders, with the unused positions freely permuted. For the squares each choice of the first group contributes \((\ell!)^2\) orders. The maximum is
\[
 \max_H Z(H)=-451347931702147235638684 < 0.
\]
This contradicts \(\mathbb E Z\ge0\). The equality statement for the full theorem follows from the dense range and the [pentagon example](../reductions.md). \(\square\)

## A necessary configuration in any maximal counterexample

Call a triangle-free graph maximal if adding any missing edge creates a triangle. By [Łuczak, Polcyn and Reiher, Theorem 5.1](https://arxiv.org/pdf/2406.10745#page=37), a maximal triangle-free graph with property \(\mathcal Q_4\) is a blow-up of an Andrásfai graph or a Vega graph. Thus the result here excludes such graphs at all weights.

In particular, every maximal counterexample would have a list of **6, 9 or 12 positions**. Writing its length as \(3m\), the list must satisfy both conditions below, with repetitions counted by position.

* Every independent sublist has size at most \(m+1\).
* No vertex of the whole graph is adjacent to more than \(m\) positions of the list.

Indeed these are exactly the failure of \(\mathcal Q_4\) for that list, since every neighborhood is independent. The case \(m=1\) is impossible. Among three distinct vertices a nonadjacent pair has a common neighbor by maximality. A repeated vertex also has a neighbor in a maximal graph of order at least two.

If \(m=2\), all six vertices must be distinct. A vertex listed twice would force all four remaining positions to be neighbors of it, since otherwise a common neighbor would hit three positions. A vertex listed three times is impossible as well. The induced graph on the six vertices has maximum degree at most two and independence number at most three. It must therefore be \(C_6\), \(C_5\) plus an isolated vertex, \(P_6\), \(P_4\) plus an edge or three disjoint edges. Indeed each component is a path or a cycle, and in the absence of a five-cycle all path components must have even order.

Every counterexample can be extended to a maximal one on the same vertices, because adding edges cannot lower \(D\). The list conclusion is for the maximal extension. The existence of such a list alone gives no contradiction.

## Reproduction

Run `python3 -B verify.py` here with Python 3.9 or newer. The computation uses the standard library and integer arithmetic. The certificate contains 1,730 cuts and 4,793 squares. Its SHA-256 digest is `2411e9ec3be8ad97cb4189371a16128a682a76a89d2e8717b46809c3f001d6f4`. Run `python3 -B ../density/verify.py` as well to check the previously proved dense range.

