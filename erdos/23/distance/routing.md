# Routing uncut edges through the crossing graph

**Nothing in this note proves the squared-distance inequality or Erdős 23.** It records three inequalities that hold for every maximum cut, a routing criterion that implies the [squared-distance inequality](README.md), and examples that show exactly where each form of the criterion stops. The work dates from December 21, 2026.

Use the notation of the [distance note](README.md). Give the vertices of a simple triangle-free graph positive weights \(w_x\) of total \(N\). An edge \(xy\) has weight \(w_xw_y\), and \(w(\cdot)\) is the total weight of a set of vertices or of edges. For counting take all weights equal to one, so \(N=n\). Fix a cut that is maximum for these weights, with crossing graph \(B\), uncut graph \(M\) and distance \(d\) in \(B\). The cut inequality
\[
 w(\delta_M(S))\le w(\delta_B(S))
\]
holds for every vertex set \(S\). For \(e=uv\in M\) write \(w_e=w_uw_v\) and \(q_e=d(u,v)+1\ge5\), the number of vertices on a shortest crossing path between the endpoints. The weighted squared-distance sum is \(\Gamma=\sum_{e\in M}w_eq_e^2\).

## Five layers around a set

**Lemma 1.** Let \(Z\) be a nonempty set of vertices. For \(j=0,1,2,3\) let \(X_j\) consist of the vertices at crossing distance exactly \(j\) from \(Z\), and let \(X_4\) consist of all remaining vertices. Let \(m_Z\) be the weight of the uncut edges joining \(X_0\) and \(X_4\). Then
\[
 m_Z\le w(X_j)\,w(X_{j+1})\quad(0\le j\le3),\qquad m_Z\le w(X_0)\,w(X_4),
\]
and consequently
\[
 m_Z\le\Big(\prod_{j=0}^4 w(X_j)\Big)^{2/5}\le\frac{N^2}{25}.
\]

**Proof.** Put \(S_j=X_0\cup\cdots\cup X_j\). Every edge counted by \(m_Z\) has exactly one endpoint in \(S_j\). A crossing edge leaving \(S_j\) joins a vertex at distance at most \(j\) to a vertex at distance at least \(j+1\). Distances from \(Z\) change by at most one along a crossing edge, so this edge joins \(X_j\) and \(X_{j+1}\). The cut inequality for \(S_j\) gives the first four bounds. The fifth counts pairs. In the product of the five bounds every set occurs twice on the right. The five sets partition the vertices, and the arithmetic-geometric mean inequality gives the last step. \(\square\)

The proof does not use triangle-freeness. Equality throughout requires five sets of equal weight with complete joins. For a vertex \(v\) take \(Z=N_M(v)\). Every uncut edge at \(v\) is then counted, since \(d(u,v)\ge4\) for each \(u\in Z\). In a balanced pentagon blow-up this \(Z\) is a whole class and \(m_Z=w(M)\).

If a single set \(Z\) accounts for every uncut edge, the lemma gives \(w(M)\le N^2/25\). This is the one-function case of the [criterion in the distance note](README.md), obtained here without separating the dense range.

**Lemma 2.** Let \(h\) be an integer-valued function on the vertices that changes by at most one along every crossing edge. For an integer \(t\) let \(m_t\) be the weight of the uncut edges with one endpoint in \(\{h\le t\}\) and the other in \(\{h>t\}\). Then
\[
 \sum_t\sqrt{m_t}\le N .
\]

**Proof.** The crossing edges leaving \(\{h\le t\}\) join the levels \(h=t\) and \(h=t+1\). The cut inequality bounds \(m_t\) by the product of the two level weights, so \(\sqrt{m_t}\) is at most half their sum. Each level occurs for at most two values of \(t\). \(\square\)

## Balls of radius two

For a vertex \(x\) let \(T(x)\) consist of \(x\) and the vertices at crossing distance exactly two from \(x\). Write \(t_x=w(T(x))\), \(b_x=w(N_B(x))\) and \(\deg x=w(N(x))\).

**Lemma 3.**
\[
 \sum_{uv\in M}w_uw_v\,w\big(T(u)\,\triangle\,T(v)\big)\ \le\ \sum_x w_x\,b_x\,(t_x-\deg x).
\]

**Proof.** Apply the cut inequality to the ball of crossing radius two around each vertex \(z\), multiply by \(w_z\) and add. The ball around \(z\) separates \(x\) from \(y\) exactly when \(z\) lies in one of the balls around \(x\) and \(y\) and outside the other. For an uncut edge \(uv\) the crossing neighborhoods of \(u\) and \(v\) are disjoint, since a common neighbor would close a triangle. They lie on the far side, while \(T(u)\) and \(T(v)\) lie on the near side. The uncut edges therefore contribute
\[
 \sum_{uv\in M}w_uw_v\big(b_u+b_v+w(T(u)\triangle T(v))\big).
\]
For a crossing edge \(xy\) we have \(N_B(y)\subseteq T(x)\) and \(N_B(x)\subseteq T(y)\), so the two balls differ by weight \(t_x-b_y+t_y-b_x\). The crossing edges contribute \(\sum_xw_xb_x(t_x-b_x)\). Finally \(\sum_{uv\in M}w_uw_v(b_u+b_v)=\sum_xw_xb_x(\deg x-b_x)\). \(\square\)

Both sides equal \(2k^3\) in the pentagon blow-up with \(k\) vertices in each class.

## The routing criterion

For each \(e=uv\in M\) choose a probability distribution \(P_e\) on crossing paths from \(u\) to \(v\) and a multiplier \(\theta_e>0\). Every such path has at least \(q_e\) vertices. Define the load and the price of a vertex by
\[
 L(x)=\sum_{e\in M}w_e\theta_e\,P_e[x\in P],\qquad c(x)=\frac{w_x}{L(x)}\quad\text{when }L(x)>0,
\]
and the value of an uncut edge by
\[
 \nu_e=\mathbb E_{P\sim P_e}\sum_{x\in P}c(x).
\]
Each vertex pays its weight, shared among the uncut edges in proportion to their flow through it. The quantity \(w_e\theta_e\nu_e\) is what the edge \(e\) collects.

**Lemma 4.** For every \(T\subseteq M\),
\[
 \sum_{e\in T}w_e\theta_e\nu_e\le w(V_T),
\]
where \(V_T\) is the set of vertices on the paths used by the edges of \(T\). If \(\nu_e\ge q_e^2/(N\theta_e)\) for every \(e\in M\), then
\[
 \sum_{e\in T}w_eq_e^2\le N\,w(V_T)\quad\text{for every }T\subseteq M, \tag{1}
\]
and in particular \(\Gamma\le N^2\).

**Proof.** Exchange the sums. The left side equals \(\sum_xc(x)\sum_{e\in T}w_e\theta_eP_e[x\in P]\). The inner sum vanishes outside \(V_T\) and is at most \(L(x)\). \(\square\)

Call a routing with \(\nu_e\ge q_e^2/(N\theta_e)\) for all \(e\) a **certificate**. A pointwise condition gives one. Take \(\theta=1\) and \(\kappa(x)=L(x)/w_x\). Suppose
\[
 \sum_{x\in P}\kappa(x)\le N \tag{2}
\]
for every used path \(P\). Cauchy-Schwarz gives \(\sum_{x\in P}1/\kappa(x)\ge|P|^2/N\ge q_e^2/N\).

* **Odd cycle blow-ups.** Let the classes have weights \(a_i\) and let the uncut join have weight \(m=\min_ia_ia_{i+1}\). Spread each uncut edge over each class in proportion to the weights. Then \(\kappa=m/a_i\le a_{i+1}\) on class \(i\), and (2) holds.
* **Forests.** If \(B\) is a forest, the paths are unique and pairwise edge-disjoint by the distance note. Fix one path \(P\). Every other path through a vertex \(x\) of \(P\) contains a neighbor of \(x\) outside \(P\). These neighbors are distinct for distinct choices of the other path and of \(x\), since \(B\) has no cycle. Hence \(\sum_{x\in P}\kappa(x)\le n\). This reproves the forest case of the squared-distance inequality.
* **Capacities.** Suppose every \(q_e\) is five, the routing uses paths with five vertices, and the total flow through each crossing edge \(xy\) is at most \(w_xw_y\). Each path through \(x\) uses two edges at \(x\), counting the uncut edge at an endpoint. Thus \(\kappa(x)\le\deg(x)/2\). A used path and its uncut edge form a pentagon, and every vertex has at most two neighbors on a pentagon. Hence \(\sum_{x\in P}\deg x\le2N\) and (2) holds.

## Where the criterion stops

### The pointwise condition fails at order nine

Take vertices \(0,\ldots,8\) and the twelve edges
\[
 05,\ 06,\ 16,\ 26,\ 17,\ 27,\ 37,\ 47,\ 38,\ 48,\ 58,\ 68 .
\]
The edge 68 lies on every pentagon and no other edge does. After its removal seven-cycles remain. So two edges must be left uncut, and the cut with sides \(\{0,1,2,3,4\}\) and \(\{5,6,7,8\}\) is maximum with uncut edges 58 and 68. The crossing paths from 5 to 8 are \(5,0,6,i,7,j,8\) and those from 6 to 8 are \(6,i,7,j,8\), where \(i\in\{1,2\}\) and \(j\in\{3,4\}\). There are no other crossing paths between these endpoints.

In every routing the loads at 5, 0, 6, 7, 8 are 1, 1, 2, 2, 2. If the two uncut edges use \(i\) with probabilities \(p_i\) and \(r_i\), the long path meets expected load \(\sum_ip_i(p_i+r_i)\ge7/8\) at that position, and likewise at \(j\). The long paths have average cost at least \(8+7/4\), which exceeds nine. So (2) fails for every routing. Here \(\Gamma=74\le81\). The uniform routing is a certificate, since \(5.5\ge49/9\) and \(3.5\ge25/9\).

### Shortest paths fail at order 24

The program [routing.cpp](routing.cpp) searches for a certificate along shortest crossing paths. It finds one for **every** maximum cut of every triangle-free graph through order 12. At order 12 there are 1,262,180 graphs and 2,920,513 optimum cuts of nonbipartite graphs with the last sign fixed. The search succeeds with unit multipliers for all but seven of these cuts, and with \(\theta_e=q_e\) for those seven. Through order 11 the uniform routing over shortest paths is already a certificate. The arithmetic is floating point with tolerance \(10^{-9}\), so this is a test.

The pattern does not continue. Take seven classes \(C_0,\ldots,C_6\) of three vertices each and join consecutive classes completely, with indices modulo seven. Add a path \(a,b,c\), join \(a\) to all of \(C_0\) and join \(c\) to all of \(C_6\). The graph has 24 vertices and no triangle. Put \(C_0,C_2,C_4,C_6\) and \(b\) on one side. The nine edges between \(C_6\) and \(C_0\) are the only uncut edges, and nine uncut edges are already necessary for the seven classes alone. So the cut is maximum.

Each uncut edge \(uv\) has the unique shortest crossing path \(u,a,b,c,v\). Thus \(q=5\) and \(\Gamma=225\le576\). These paths meet only the nine vertices of \(C_0\cup C_6\cup\{a,b,c\}\), and (1) with \(T=M\) would require \(225\le24\cdot9=216\). **No routing along shortest paths is a certificate, for any multipliers.** The crossing paths around the seven classes have seven vertices and load three at every vertex. They form a certificate, since \(7/3\ge25/24\).

The lesson for finite tests is that agreement through order 12 said nothing about order 24.

### Arbitrary paths restate the inequality

**Proposition.** Suppose \(B\) is 2-connected. A certificate along arbitrary crossing paths exists if and only if \(\Gamma\le N^2\).

**Proof.** Lemma 4 gives one direction. For the other, recall that in a 2-connected graph any two vertices are joined by a path through any third vertex. Choose each \(P_e\) with \(a_{xe}=P_e[x\in P]>0\) for every vertex \(x\). Put \(r_e=Nw_eq_e^2/\Gamma\), so \(\sum_er_e=N\). On the simplex \(\sum_e\varphi_e=1\) consider
\[
 F(\varphi)=\sum_er_e\log\varphi_e-\sum_xw_x\log\sum_ea_{xe}\varphi_e .
\]
The second sum is bounded because all \(a_{xe}\) are positive, and the first tends to \(-\infty\) at the boundary. So \(F\) has an interior maximum. The Lagrange multiplier vanishes, as one sees by multiplying the stationarity equations by \(\varphi_e\) and adding. The equations then read
\[
 r_e=\sum_xw_x\frac{\varphi_ea_{xe}}{\sum_{e'}a_{xe'}\varphi_{e'}} .
\]
With \(\theta_e=\varphi_e/w_e\) the right side is \(w_e\theta_e\nu_e\). Hence \(\nu_e\ge q_e^2/(N\theta_e)\) exactly when \(\Gamma\le N^2\). \(\square\)

So the criterion with arbitrary paths is a reformulation of the squared-distance inequality and does not reduce it to a statement about single edges. With shortest paths it is false. No intermediate family of paths was found that is both valid in the examples and easier than the inequality.

## An averaged form

The following statement implies Erdős 23 and has survived the tests made so far. **It is unproved.**

*There is a routing with unit multipliers along crossing paths such that*
\[
 \sum_x\frac{L(x)^2}{w_x}\le N\,w(M). \tag{3}
\]

Indeed \(\sum_xL(x)\ge\sum_ew_eq_e\ge5\,w(M)\). Cauchy-Schwarz and (3) give \(\big(\sum_ew_eq_e\big)^2\le N^2\,w(M)\) and then \(w(M)\le N^2/25\). Minimizing the left side of (3) over routings is a convex problem. By duality (3) is equivalent to
\[
 \sum_{uv\in M}w_uw_v\operatorname{dist}_\ell(u,v)\le\sqrt{N\,w(M)}\,\Big(\sum_xw_x\ell_x^2\Big)^{1/2}
\]
for all nonnegative vertex lengths \(\ell\), where \(\operatorname{dist}_\ell\) is the least total length of the vertices on a crossing path. Equality holds in (3) for odd cycles and their balanced blow-ups.

With unit weights (3) holds along shortest paths at every maximum cut through order 10, by a numerical minimization. A search over weights on random graphs of orders 8 to 10, using all crossing paths, reached ratios up to 0.992 without a violation. Shortest paths alone do not suffice in general. In the order 24 example they give 297 on the left against 216, while the paths around the seven classes give 189.

## Flipping balls

One might hope that every cut with \(25|M|>n^2\) is improved by flipping a ball of its own crossing graph, with any centre and any radius. The program [ballflip.cpp](ballflip.cpp) tests this. It holds for all triangle-free graphs through order 10. At order 11 it fails for 46 of the 99,854,082 cuts above the threshold. The Clebsch graph has 40 cuts with twelve uncut edges that no single flip improves, counted up to complementation. No ball improves any of them. Each is improved by flipping a vertex together with two of its crossing neighbors.

## What this means for the open range

Lemma 1 and the criterion (2) are sharp on blow-ups of the pentagon, where the edge density is \(2/5\). The squared-distance inequality says more than Erdős 23 only through uncut edges of crossing distance greater than four. When every crossing distance is four, as in the Clebsch graph, it is Erdős 23 itself. A counterexample with fewer than \(n^2/5\) edges would have \(4|M|>|B|\). Its uncut edges could not be routed within the capacities of the crossing edges, and the capacity example above does not apply. For graphs such as the Clebsch graph every vertex \(v\) has its own direction, the family counted by Lemma 1 for \(Z=N_M(v)\) is small, and the layer bounds are far from tight. A proof for the open range needs a different mechanism from the ones in this note.

## Reproduction

Run from this directory with C++17.

```sh
c++ -O3 -std=c++17 routing.cpp -o /tmp/erdos23-routing
/tmp/erdos23-routing 11        # certificates along shortest paths
/tmp/erdos23-routing 11 0      # uniform routing alone
c++ -O3 -std=c++17 ballflip.cpp -o /tmp/erdos23-ballflip
/tmp/erdos23-ballflip 11
/tmp/erdos23-ballflip clebsch
```

Order 12 of the routing test needs about 4 GB of memory for the graph generator and reports 2,920,506 certificates with unit multipliers and seven with length multipliers. The statements about the examples of orders 9 and 24 are proved above and need no program.
