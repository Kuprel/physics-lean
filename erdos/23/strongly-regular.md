# A direct cut for triangle-free strongly regular graphs

**Theorem.** Every triangle-free strongly regular graph on \(n\) vertices satisfies \(D_2\le n^2/25\). In the nonbipartite case with degree \(k>4n/25\), the following single rule works for **every** edge \(uv\). Put
\[
 S=(N(u)\cup N(v))\setminus\{u,v\}
\]
on one side and its complement on the other.

The cut bound in this class is also a consequence of [Razborov's sparse-half theorem for strongly regular graphs](https://arxiv.org/abs/2104.09406) and the regular-graph relation discussed by [Balogh, Clemen and Lidický](https://arxiv.org/abs/2103.14179). Here the cut and its size follow directly from the parameters. We do not assume any classification of the graphs.

## The cut

By hypothesis the graph is regular of degree \(k\) and any two distinct nonadjacent vertices have a common number \(\mu\) of neighbors. The cases of an empty graph, a matching or a complete bipartite graph are immediate. If \(\mu=0\), no vertex can have two neighbors, since those two neighbors would be nonadjacent. If \(\mu=k>0\), every pair of nonadjacent vertices has identical neighborhoods, so the graph is complete multipartite and hence bipartite. It remains to treat \(0<\mu<k\).

For an edge \(uv\), the two neighborhoods are disjoint independent sets. A vertex \(x\in N(u)\setminus\{v\}\) is nonadjacent to \(v\). Of the \(\mu\) common neighbors of \(x,v\), exactly one is \(u\), so exactly \(\mu-1\) lie in \(S\). The same count holds on the other side of the edge. Thus \(S\) has \(2(k-1)\) vertices, each with \(k+1-\mu\) neighbors outside it. This cut leaves exactly
\[
 D_{\rm edge}=\frac{nk}{2}-2(k-1)(k+1-\mu) \tag{1}
\]
uncut edges. If \(25k\le4n\), the expected number of uncut edges for independent fair signs is \(nk/4\le n^2/25\). We henceforth assume \(25k>4n\).

## Parameter restrictions

Count paths of length two starting at a fixed vertex and ending at a different one. This gives
\[
 k(k-1)=\mu(n-1-k). \tag{2}
\]
The adjacency matrix \(A\) satisfies
\[
 A^2=kI+\mu(J-I-A),
\]
where \(J\) is the all-ones matrix. On the orthogonal complement of the constant vector, the eigenvalues are roots \(r>0\) and \(s=-\mu-r<0\) of \(t^2+\mu t+\mu-k=0\).

If the roots are irrational, their multiplicities are equal by the zero trace. Then \(2k=(n-1)\mu\). Disjoint neighborhoods of adjacent vertices give \(2k\le n\), forcing \(\mu=1\). Equation (2) gives \(k=2,n=5\), for which (1) is one edge.

Otherwise \(r\) is a positive integer since the quadratic is monic with integer coefficients. The quadratic, (2) and the zero trace give
\[
 k=r^2+(r+1)\mu,\qquad
 n=1+(r+2)k+\frac{(r^2-1)k}{\mu},\qquad
 g=\frac{k+r(n-1)}{\mu+2r},
\]
where \(g\) is the multiplicity of \(s\). Since \(n>(r+2)k\) and \(25k>4n\), we have \(r\le4\).

For \(r=1\), integrality of \(g=8-12/(\mu+2)\) leaves \(\mu=1,2,4,10\). For \(2\le r\le4\), integrality of \(n\) forces \(\mu\mid r^2(r^2-1)\). The three numbers to factor are \(12,72,240\). Substituting their positive divisors, keeping only \(25k>4n\) and integral \(g\), gives the following table including the \(r=1\) rows.

| \(r\) | \(\mu\) | \(k\) | \(n\) | \(g\) | \(D_{\rm edge}\) | \(\lfloor n^2/25\rfloor\) |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 3 | 10 | 4 | 3 | 4 |
| 1 | 2 | 5 | 16 | 5 | 8 | 10 |
| 1 | 4 | 9 | 28 | 6 | 30 | 31 |
| 1 | 10 | 21 | 64 | 7 | 192 | 163 |
| 2 | 2 | 10 | 56 | 20 | 118 | 125 |
| 2 | 4 | 16 | 77 | 21 | 226 | 237 |
| 2 | 6 | 22 | 100 | 22 | 386 | 400 |
| 3 | 9 | 45 | 266 | 56 | 2729 | 2830 |
| 3 | 12 | 57 | 324 | 57 | 4082 | 4199 |

The table lists arithmetic candidates, without asserting that a graph exists in each row.

## Excluding the only bad row

For \(n=64,k=21,\mu=10\), the \(s\)-eigenspace would have dimension seven. Its orthogonal projector is
\[
 P=\frac{r I-A+(k-r)J/n}{r-s}.
\]
Indeed this acts as zero on the constant vector and on the \(r\)-eigenspace, and as the identity on the \(s\)-eigenspace. Its columns \(z_i\), in that seven-dimensional space, satisfy \(\langle z_i,z_j\rangle=P_{ij}\).

The off-diagonal entries have two possible values \(\alpha,\beta\) according to adjacency, and the common diagonal value differs from both since \(r>0\). Thus the 64 polynomials
\[
 q_i(z)=(\langle z_i,z\rangle-\alpha)(\langle z_i,z\rangle-\beta)
\]
are linearly independent, as is seen by evaluating them at all \(z_j\). But polynomials of degree at most two in seven variables have dimension \(1+7+28=36\). This contradiction rules out the row. Formula (1) works in every remaining row, completing the proof. \(\square\)

As before, each result transfers to equal-size blow-ups and to subgraphs on the same vertex set.

