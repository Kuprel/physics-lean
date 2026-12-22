# A neighborhood majority cut

**Theorem.** Every triangle-free graph containing no four-cycle satisfies Erdős 23. More generally, let \(G\) be any triangle-free simple graph of order \(n\ge 10\). If the number \(C_4\) of unoriented four-cycles satisfies
\[
 C_4\ \le\ \frac{n(n-10)(7n-30)}{1600},
\]
then some cut leaves at most \(n^2/25\) edges uncut.

The proof below uses a random cut and elementary counting. It applies to irregular graphs. A related result on the distinct sparse-half problem is [Razborov, Theorem 3.8](https://arxiv.org/abs/2104.09406).

## A cut for any chosen set of vertices

Write \(e\) for the number of edges, \(d(v)\) for a degree and \(D\) for the minimum number of uncut edges. Put \(R(k)=\mathbb E|\varepsilon_1+\cdots+\varepsilon_k|\), using independent fair signs. In particular \(R(0)=0\).

Choose any set \(S\) of vertices. Give its members independent fair signs. Assign each remaining vertex the sign opposite the majority of its neighbors in \(S\), breaking each tie with a fresh independent fair sign.

Each sign is unbiased. If two vertices outside \(S\) are adjacent, their sets of neighbors in \(S\) are disjoint by triangle-freeness. Their signs are therefore independent, so each edge outside \(S\) is uncut with probability \(1/2\). The same holds for each edge inside \(S\). At a vertex \(x\) outside \(S\) with \(k\) neighbors in \(S\), the expected number of uncut edges into \(S\) is \((k-R(k))/2\). Summing proves
\[
 D\ \le\ \frac e2-\frac12\sum_{x\notin S}R(|N(x)\cap S|). \tag{1}
\]

Choose \(S=N(v)\), then average over a uniformly random \(v\). The common-neighbor count \(c_{xv}=|N(x)\cap N(v)|\) is zero if \(x\in S\). We may therefore include every \(x\) in the sum, including \(x=v\), which contributes \(R(d(v))\). This gives the useful test
\[
 D\ \le\ \frac e2-\frac1{2n}\sum_{v,x} R(c_{xv}). \tag{2}
\]

## Counting the loss from four-cycles

The recurrence \(R(k+1)=R(k)+\Pr(\varepsilon_1+\cdots+\varepsilon_k=0)\) follows by averaging over the last sign. Hence \(R(k)\ge 1\) for \(k\ge1\) and \(R(k)\ge3/2\) for \(k\ge3\). Also
\[
 R(k)\ge k-\binom{k}{2}.
\]
This holds with equality for \(k=0,1,2\), and the right side is nonpositive thereafter. Off the diagonal,
\[
 \sum_{v\ne x} c_{xv}=\sum_u d(u)(d(u)-1),\qquad
 \sum_{v\ne x}\binom{c_{xv}}2=4 C_4.
\]
Indeed a four-cycle has two choices of an opposite pair and two orders for that pair.

Let \(d=2e/n\), \(V=n^{-1}\sum_u(d(u)-d)^2\), and \(L=n^{-1}\sum_u R(d(u))\). Keeping the diagonal separately in (2) gives
\[
\begin{aligned}
 D&\le\frac{nd}{4}-\frac{d^2-d+V+L}{2}+\frac{2C_4}{n}\\
  &=\frac{(n+2)^2}{32}-\frac12\left(d-\frac{n+2}{4}\right)^2
       -\frac{V+L}{2}+\frac{2C_4}{n}. \tag{3}
\end{aligned}
\]

If \(d\ge1\) then \(V+L\ge1\). Every nonisolated vertex contributes at least one to \(nL\), and every isolated vertex contributes \(d^2\ge1\) to \(nV\). Therefore
\[
 D\ \le\ \frac{(n+2)^2}{32}-\frac12+\frac{2C_4}{n}.
\]
Since
\[
 \frac{n^2}{25}-\frac{(n+2)^2}{32}+\frac12
 =\frac{(n-10)(7n-30)}{800},
\]
the claimed four-cycle condition suffices. For \(d<1\) and \(n\ge10\), independent fair signs already give \(D\le e/2<n/4\le n^2/25\).

## Orders below ten with no four-cycle

A vertex of degree at most one can be removed and its sign chosen last at zero extra cost. It suffices by induction to treat minimum degree at least two, so \(n\ge5\). When \(C_4=0\), rounding the preceding bound down gives \(D\le1,1,2,3\) for \(n=5,6,8,9\), respectively.

At \(n=7\), the bound before rounding is \(65/32\). If any vertex has degree at least three then \(L\ge1+1/14\), so (3) gives \(D\le65/32-1/28<2\). Otherwise every degree is two and the graph is a seven-cycle, with \(D=1\). This finishes the proof. \(\square\)

By the [twin argument](reductions.md), the conclusion also holds for every equal-size blow-up of any graph satisfying the theorem, even when the blow-up has many four-cycles.

