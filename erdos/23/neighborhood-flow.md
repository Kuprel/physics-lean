# An exact flow test for two neighborhoods

Use the notation of [the reductions](reductions.md), with vertex weights \(w_i\), ordered edge density \(p\), degrees \(d_i\), and target \(b=2/25\).

**Lemma.** For vertices \(u,v\), let \(S=N(u)\cup N(v)\) and set \(L=N(u)\setminus N(v)\), \(R=N(v)\setminus N(u)\). Build a network with arcs

* from the source to \(x\in L\), of capacity \(w_x d_x\),
* from \(x\in L\) to \(y\in R\) if \(xy\) is an edge, of capacity \(2w_xw_y\),
* from \(y\in R\) to the sink, of capacity \(w_y d_y\).

Write \(\Phi(u,v)\) for its maximum flow. The largest **unordered** weight of crossing edges in a cut with one side contained in \(S\) is
\[
 \sum_{x\in S}w_xd_x-\Phi(u,v).
\]

**Proof.** There are no edges inside a neighborhood. Vertices of \(N(u)\cap N(v)\) are therefore isolated in \(G[S]\) and can all be included in our chosen side \(T\subseteq S\). Its crossing weight is
\[
 \sum_{x\in T}w_x d_x-2\sum_{x\in T\cap L,\ y\in T\cap R}w_xw_y A_{xy}.
\]
Subtract this from \(\sum_{x\in S} w_xd_x\). The result is the capacity of the network cut with \(x\in L\) on the source side exactly when \(x\in T\), and \(y\in R\) on the sink side exactly when \(y\in T\). All network cuts occur. The max-flow min-cut theorem proves the identity. \(\square\)

In particular, if \(m>b\), then for **every** pair \(u,v\)
\[
 \Phi(u,v)>\sum_{x\in S}w_xd_x-(p-b)/2.
\]
This permits the two neighborhoods to be split individually, down to the level of single vertices.

## Consequences for counting inequalities

Take maximum flows for all pairs, reversing the network for the reversed pair. Write the flow across \(xy\) as \(2w_xw_y M(u,v,x,y)\), using zero when there is no such arc or a weight vanishes. Then
\[
\begin{aligned}
 M(u,v,x,y)&=M(v,u,y,x),\\
 0\le M(u,v,x,y)&\le A_{ux} A_{xy} A_{yv},\\
 \sum_y w_y M(u,v,x,y)&\le d_x/2,\\
 2\sum_{x,y} w_x w_y M(u,v,x,y)
 &> \sum_x w_x(A_{ux}+A_{vx}-A_{ux} A_{vx})d_x-(p-b)/2 .
\end{aligned}
\]
The last line assumes a counterexample. The other lines hold in every triangle-free graph. Multiplying these inequalities by any nonnegative function of the unsummed vertices and averaging preserves the inequalities. In particular we can use squares of linear combinations of conditional subgraph probabilities.

**Remaining step.** It would suffice to rule out a simultaneous solution of these necessary constraints and the other constraints of a triangle-free graph of the relevant density. The lemma alone does not prove that step.

