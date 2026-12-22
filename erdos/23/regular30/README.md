# Regular graphs of order 30

**Theorem.** Every regular triangle-free simple graph on 30 vertices has a cut leaving at most 36 edges uncut. Equality holds for the balanced blow-up of a five-cycle with six vertices in each class.

Run the following from this directory with Python 3.9 or newer. The check uses the standard library and integer arithmetic only.

~~~sh
python3 check.py
~~~

## Reduction by degree

Suppose every cut leaves at least \(37\) edges uncut. If the degree is \(d\), the graph has \(15d\) edges. The cut with one side equal to the neighbors of any vertex has \(d^2\) edges crossing, since the neighborhood is independent. For \(d\ge12\) this leaves \(15d-d^2\le36\) edges uncut. For \(d\le8\) the [gain argument](../neighborhood-gains.md) rules out a counterexample. It remains to consider three degrees.

| Degree | Assumed minimum uncut edges \(D\) | Sample size \(n\) | Number of sample types | Largest integer coefficient |
|---:|---:|---:|---:|---:|
| 9 | 37 | 8 | 410 | −155810686604335676672 |
| 10 | 38 | 7 | 107 | −581169539055065494236 |
| 11 | 37 | 7 | 107 | −11903641328152165755744 |

For degree 10 the size of each cut is even, by summing degrees over one side and subtracting twice the number of edges on that side. There are 150 edges in total, so the number uncut is also even. This explains the use of 38.

## A local bound for degree 9

Assume \(d=9\), so that each cut has at most \(135-37=98\) edges crossing. Fix a vertex \(v\), put \(I=N(v)\) and \(H=V\setminus(I\cup\{v\})\). Write \(c(v,x)=|I\cap N(x)|\). We will prove
\[
 \sum_{x\ne v} c(v,x)^2\le290. \tag{1}
\]
Vertices in \(I\) have zero common neighbors with \(v\). In \(H\) let class \(i\) consist of the \(t_i\) vertices with \(c(v,x)=i\). The cut with side \(I\) has 81 crossing edges, leaving at most 17 possible gain. Moving a vertex of class \(i\) into \(I\) gives individual gain \(g_i=9-2i\).

The [three basic tests](../neighborhood-gains.md) in this setting are
\[
 \sum_i (9-i)(g_i)_+t_i\le 20\cdot17,\qquad
 \sum_i i(g_i+2)_+t_i\le 9\cdot26,\qquad L(w)\le17,
\]
where \(w\) is the decreasing list of positive gains with multiplicities and \(L\) is the recursive lower bound there. Of the 132,021 nonnegative integer vectors satisfying \(\sum t_i=20\), \(\sum i\,t_i=72\), only 240 pass all three. Of those, 58 violate (1).

### Excluding short lists of weights

For each of the following four lists, with one digit per weight, every triangle-free graph on the list has some subset \(Q\) with
\[
 f(Q)=\sum_{x\in Q}w_x-2e(Q)>17.
\]

~~~text
5553333333333
55553333333
753333333333
755333333311111
~~~

The function `verify_forbidden` in [cap.py](cap.py) checks this directly. Insert vertices in order. Each new neighborhood must be an independent set \(M\) of earlier vertices, and every such choice preserves triangle-freeness. The new independent sets containing the inserted vertex are obtained by extending exactly the earlier independent sets disjoint from \(M\). Keep the scores of all subsets. Inserting a vertex of weight \(a\) into an old subset \(Q\) gives score \(f(Q)+a-2|Q\cap M|\). If this exceeds 17, discard the branch. We only have to test old scores greater than \(17-a\).

There is one symmetry reduction. Among all labelings preserving the weights, take one maximizing the upper triangle of the adjacency matrix in row-major lexicographic order, with 1 preferred. For consecutive vertices of equal weight, compare their adjacency rows, ignoring both of their positions. At the first difference the earlier row must have 1. Otherwise exchanging the two vertices increases the upper triangle at its first change. A difference already present in a prefix of vertices cannot be changed by adding later vertices. Thus this test preserves a representative of every potential exception.

The four searches visit 33,730, 6,914, 11,884 and 7,026 nodes respectively, including the empty prefix. None reaches the full list. If the first entries of \(w\) dominate any one of these lists term by term, the same subset works in the corresponding induced graph. This removes 42 of the 58 vectors.

### Incidence checks for the last 16 vectors

For \(u\in I\) let \(\ell_i\) be its number of neighbors in class \(i\). We have \(0\le\ell_i\le t_i\), \(\ell_0=0\), and \(\sum\ell_i=8\). Moving \(u\) out of \(I\) and then moving its profitable neighbors into \(I\) gives
\[
 \sum_i(g_i+2)_+\ell_i\le26.
\]
Let \(\mathcal U\) be the set of all vectors satisfying these requirements. It must be nonempty. Each class \(i\) sends \(it_i\) incidences to \(I\). Consequently for any function \(p\) on the class indices,
\[
 \sum_i i\,p(i)t_i \le 9\max_{\ell\in\mathcal U}\sum_i p(i)\ell_i.
\]
Use \(p(i)=\mathbf1_{i=1},(5-i)_+,(4-i)_+\) in turn.

For each occupied class \(j\), consider a vertex \(x\) in the class and let \(\ell_i\) count its neighbors in class \(i\). Enumerate the vectors \(\mathcal H_j\) meeting the following requirements.

* \(0\le\ell_i\le t_i-\mathbf1_{i=j}\) and \(\sum\ell_i=9-j\).
* If \(i+j>9\), then \(\ell_i=0\). Adjacent vertices have disjoint sets of neighbors in \(I\).
* \(\sum_i (g_i)_+\ell_i\le17\), since the neighbors of \(x\) are independent.
* When \(g_j>0\), move \(x\) into \(I\). Remove \(x\) from the gain list and reduce each of its neighbors' gains by 2. For the sorted list \(w'\) of remaining positive gains, require \(g_j+L(w')\le17\).

Each \(\mathcal H_j\) must be nonempty. Count edges between the unions of two disjoint sets of classes \(A,B\) from both ends, omitting empty classes from the outer sums. Necessarily
\[
 \sum_{i\in A}t_i\min_{\ell\in\mathcal H_i}\sum_{k\in B}\ell_k
 \ \le\
 \sum_{i\in B}t_i\max_{\ell\in\mathcal H_i}\sum_{k\in A}\ell_k.
\]
Use \(A=\{2\},\{2,3\}\) and \(B=\{6\},\{7\},\{5,6\},\{5,6,7\}\) in all combinations. No vector survives these incidence checks, proving (1).

## Exact coefficients on small induced subgraphs

Take \(N=30\) and let \(F\) be the uniformly sampled induced graph on \(n\) distinct vertices. For each degree use its own certificate and \(D,n\) from the table. Start with the integer \(Z(F)\) of the [finite proof](../finite/README.md), replacing the sample order 9 throughout by \(n\). Its expectation is nonnegative by the same proof using cuts, integer counts and squares. A square may have zero roots, in which case there is a single empty root list and no contribution with empty support. The checker uses all overlaps of the two sets in each square.

Two additional terms are used at the final sample order.

1. **Regularity.** Choose \(x\in V(F)\) and \(u\in V(F)\setminus\{x\}\) uniformly in that order. Let \(a\) be the signed coefficient of the isomorphism type of \(F-x\) with distinguished vertex \(u\), from the field `eq`. A missing coefficient is zero. Add \(n!\) times the mean over these choices of
\[
 a\big[\deg_{F-x}(u)+(N-n+1)\mathbf1_{ux\in E(F)}-d\big].
\]
Conditional on the identities of \(F-x\) and \(u\), the remaining vertex \(x\) is uniform among the \(N-n+1\) available vertices. Exactly \(d-\deg_{F-x}(u)\) of them are adjacent to \(u\). Thus this term has expectation zero. The checker marks \(u\) by a temporary loop during isomorphism tests only.

2. **Common neighbors for degree 9.** Write \(c_F(x,y)\) for the common-neighbor count in \(F\). With a nonnegative integer coefficient \(b\), add
\[
 bN\left[n!(290-d(d-1))
 -(N-1)(N-2)(N-3)(n-4)!
 \sum_{x\ne y} c_F(x,y)(c_F(x,y)-1)\right].
\]
The sum counts ordered quadruples of distinct vertices. Its expectation is \((n)_4/(N)_4\) times the corresponding sum in the whole graph, with \((s)_4=s(s-1)(s-2)(s-3)\). For each \(x\) the sum of the common-neighbor counts over \(y\ne x\) is \(d(d-1)\). Hence (1) gives nonnegative expectation for this term as well.

The [checker](check.py) enumerates every triangle-free sample type and computes the resulting integers. The table shows that each maximum is strictly negative, contradicting nonnegative expectation. This completes the three remaining degrees. Sharpness follows by grouping each independent class of six twins on one side and using the odd cycle, as in the [25-vertex proof](../finite/README.md).

This proves the regular case at order 30. The argument uses the common degree explicitly and does not settle the irregular case.
