# Abelian groups with large prime divisors

**Theorem.** Let \(V\) be a finite abelian group of order \(N\) with every prime divisor of \(N\) greater than \(150\). Every triangle-free Cayley graph \(G\) on \(V\) satisfies
\[
 D_2(G)<N^2/25.
\]
This includes every triangle-free circulant of prime order at least \(151\). Together with the [finite check](small-primes.md) this proves the conjecture for **every prime-order circulant**, with equality only for the five-cycle.

There are two parts to the computation. The first bounds the eigenvalues from the assumption that no cut is good enough. The second checks an incompatible set of inequalities on nine independent random vertices. The number of checks is independent of \(N\).

Run from this directory with Python 3.9 or newer. Both programs use only the standard library.

```sh
python3 -B angular.py
python3 -B verify.py
```

## Setup

Let \(S=-S\subseteq V\setminus\{0\}\) be the connection set. It is sum-free, since a relation \(s+t=u\) in \(S\) gives a triangle with vertices \(0,s,u\). Write \(W(x,y)=1_S(y-x)\), \(p=|S|/N\), and use uniform probability measure throughout. For a cut, its ordered cost is the probability that two independent uniform vertices are adjacent and have the same sign. Its minimum is \(2D_2(G)/N^2\).

Assume every cut has ordered cost at least \(2/25\). Independent random signs give \(p\ge4/25\). For \(p\ge1/3\) the [density theorem](../density/README.md) gives the desired bound, which must be strict since \(5\) does not divide \(N\). It suffices to reach a contradiction for \(4/25\le p\le1/3\).

For a character \(\xi:V\to\mathbb R/\mathbb Z\), put
\[
 X_\xi=\mathbb E_{s\in V}1_S(s)\cos(2\pi\xi(s)).
\]
These are the eigenvalues of the operator \(Af(x)=\mathbb E_y W(x,y)f(y)\), by the orthogonality of characters and \(S=-S\). In particular \(X_0=p\) and \(X_{-\xi}=X_\xi\).

## 1. An angular bound

We prove
\[
 X_\xi \ \ge\ -\tau,\qquad \tau=\tfrac{117}{100}p-\tfrac{167}{1000}.
 \tag{1}
\]
The trivial character satisfies (1). For every other character its order \(q\) divides \(N\), so \(q\ge100\). The angular argument only needs this weaker threshold. Write \(\|x\|\) for distance to the nearest integer. A randomly rotated semicircle on the unit circle gives a cut by the phase of \(\xi\). Its expected ordered cost is
\[
 \mathbb E_s 1_S(s)(1-2\|\xi(s)\|)\ge 2/25.
\]

For \(\lambda\ge0\) put
\[
 F(x)=-\cos(2\pi x)-117/100+\lambda(1-2\|x\|).
\]
Write \(m=200\). We select one of the following cases.

* If the smallest \(\|\xi(s)\|\) on \(S\) is at most \(20/m\), choose \(s_0\) attaining it and change its sign if necessary. Put \(d=\xi(s_0)\in[k/m,(k+1)/m]\) for some \(0\le k<20\). Every occupied phase has norm at least \(k/m\).
* Otherwise, if any occupied norm is at least \(52/m\), take the least such norm \(d\) and again choose \(s_0\in S\) with \(\xi(s_0)=d\). Use \(52\le k<100\) with \(d\in[k/m,(k+1)/m]\). All occupied norms lie in \([20/m,52/m]\cup[k/m,1/2]\).
* In the remaining case all occupied norms lie in \([20/m,52/m]\). Use \(k=-1\), with the function \(h\) below identically zero.

The [angular checker](angular.py) reads one rational \(\lambda\) and two periodic piecewise linear functions \(v\ge h\ge0\) on the grid \(i/m\) for each case. The stored values all have the common denominator `S` in the file. It verifies
\[
 F(x)\le v(x)+h(x+d)
\]
on the allowed intervals. To see why the grid test works, replace \(F\) by its linear interpolant plus \(5/m^2\). The error bound follows from \(4\pi^2/(8m^2)<5/m^2\), since the corners of \(1-2\|x\|\) are grid points. For a grid interval of \(x\) and one of \(d\), the line where \(x+d\) crosses a grid point divides the rectangle into two triangles. The comparison is affine on each triangle. It therefore suffices to check the grid corners. The program bounds the cosine using rational Taylor bounds, with bounds on \(\pi\) from Machin's formula.

Since \(S+s_0\) and \(S\) are disjoint, translating the term with \(h\) gives
\[
 \mathbb E_s1_S(s)F(\xi(s))
 \le \mathbb E_s v(\xi(s))=\frac1q\sum_{j=0}^{q-1}v(j/q).
\]
Indeed \(v-h\) on \(S\) costs at most its full integral, and \(h\) on the two disjoint sets costs at most its full integral. When \(h=0\) no shift is needed.

The last average is at most
\[
 \int_0^1 v(x)\,dx+
 \frac{m}{8\cdot100^2}\sum_{i=0}^{m-1}(v_{i-1}+v_{i+1}-2v_i)_+.
\]
Here \(v_i=v(i/m)\) with periodic indices. On an interval \([a,b]\) of the \(q\)-point trapezoidal rule, a slope jump \(J\) at \(u\) adds \(J(u-a)(b-u)/2\) to the trapezoidal sum minus the integral. Summing the positive contributions proves the bound. For each of the 69 cases the checker verifies that this upper bound is strictly less than \(2\lambda/25-167/1000\). Together with the random semicircle cut this proves (1).

## 2. Growth of sets of similar neighborhoods

Put
\[
 c(h)=\frac{|S\cap(S+h)|}{N},\qquad
 D_a=\{h:p-c(h)\le ap\},\qquad L(a)=|D_a|/N.
\]
Twice \(N(p-c(h))\) is the size of the symmetric difference of \(S\) and \(S+h\). The triangle inequality gives \(D_a+D_b\subseteq D_{a+b}\). For \(a,b\ge0\), \(a+b<1\), this sumset misses \(S\), since \(c(h)=0\) there. It contains zero. Its stabilizer is a proper subgroup and therefore has index greater than \(150\). By [Kneser's addition theorem](https://arxiv.org/abs/1303.3539),
\[
 L(a)+L(b)-L(a+b)\le1/150. \tag{2}
\]

Each growth row specifies a degree \(r\), a polynomial \(P\), and a nonnegative combination of (2) with weights \(w\) at pairs \(a=i/m,\ b=j/m\). The program verifies
\[
 P(1-s)\le\sum w\big(1_{s\le a}+1_{s\le b}-1_{s\le a+b}\big),
 \qquad 0\le s\le1.
\]
On each interval the right side is constant. Nonnegative Bernstein coefficients of the difference suffice, since the Bernstein basis functions are nonnegative. The checker subdivides if needed and checks both one-sided limits at every jump. It also checks that the integer \(B\) in the row satisfies \(150B\ge\sum w\).

Substitute \(s=1-c(h)/p\) and average over \(V\setminus S\), retaining the denominator \(N\). Elements of \(S\) contribute zero to the step functions. Thus
\[
 Bp^r-\mathbb E_h 1_{h\notin S}\sum_{j=0}^r P_j c(h)^j p^{r-j}\ge0. \tag{3}
\]
The second term is measured using an ordered nonadjacent pair \(x,y\) and \(r\) more independent samples. Require all \(r\) to be adjacent to \(x\) and \(j\) specified ones also to \(y\). If \(k\) of the \(r\) are adjacent to \(y\), the fraction of choices for the latter test is \(\binom{k}{j}/\binom{r}{j}\). This is the count in `Growth.value`.


## 3. A second spectral inequality

For \(4/25\le p\le1/3\), every nontrivial eigenvalue is less than \(3/20\). Indeed,
\[
 \sum_{\xi\ne0} X_\xi^2(X_\xi+\tau)
   =p(1-p)\tau-p^3,
\]
by the traces of \(A^2,A^3\), which are \(p,0\). All terms are nonnegative by (1). A value at least \(3/20\) occurs at least twice because \(\xi\ne-\xi\). It would follow that
\[
 0\le (p(1-p)-9/200)\tau-p^3-27/4000.
\]
This is impossible. Substituting \(p=4/25+(1/3-4/25)t\) in the right side gives a cubic with Bernstein coefficients
\[
 -\frac{226003}{25000000},\quad
 -\frac{298817}{45000000},\quad
 -\frac{34621}{27000000},\quad
 -\frac{23039}{5400000}.
\]
All four are negative. The basis functions \(\binom3j t^j(1-t)^{3-j}\) are nonnegative on the unit interval and sum to one.

For a positive integer \(d\), define
\[
 u_j=\frac{(-1)^j}{2j+1}\binom{2d+1}{d-j},\qquad
 f(\theta)=\frac{\sum_{j=0}^d u_j\cos((2j+1)\theta)}{\sum_{j=0}^d u_j}.
\]
The derivative of the numerator is \(-2^{2d}\sin^{2d+1}\theta\), by the binomial expansion. The numerator decreases from a positive value at zero to its negative at \(\pi\), so \(|f|\le1\). Write
\[
 b_j=\frac{u_j^2}{2(\sum_i u_i)^2},\qquad a=b_0,\qquad b=\sum_{j=1}^d b_j.
\]
Given a phase shift \(\phi\) uniform on a full turn, choose independent vertex signs with means \(f(2\pi\xi(x)+\phi)\). Averaging their products over the shift gives a sum of cosines with coefficients \(b_j\). The assumed cut bound implies
\[
 4/25-p-aX_\xi\le\sum_{j=1}^d b_j X_{(2j+1)\xi}.
\]
For every \(v>0\), subtract \(bv\), take positive parts, and sum over \(\xi\ne0\). When \(2d+1<150\), multiplication by each \(2j+1\) permutes the nonzero characters. Thus
\[
 \sum_{\xi\ne0} H(p,X_\xi)\le0,\qquad
 H(p,x)=(4/25-p-ax-bv)_+-b(x-v)_+. \tag{4}
\]

Each row of `hinge` in either certificate gives \(d,v\), a positive integer \(M\), and a polynomial \(Q(p,x)\) of total degree at most six. The program proves \(x^2Q(p,x)\le M H(p,x)\) throughout the required region. For each \(p\), it checks the three intervals between the successive endpoints \(-\tau,(4/25-p-bv)/a,v,3/20\) using Bernstein coefficients. When the second endpoint is below the first, the second and third intervals already cover the required range. The extra comparison on the reversed interval is harmless. On the middle strip it checks \(Q\le0\). Linear interpolation between the affine boundaries makes each test a polynomial of degree at most eight in each of two parameters. Values at \(0,1/8,\ldots,1\) in each parameter determine the exact coefficients. Subdivision uses repeated averaging of adjacent Bernstein coefficients.

Writing \(Q=\sum q_{ij}p^i x^j\), (4) proves nonnegativity of
\[
 \sum_{i,j}q_{ij}\big(p^{i+j+2}-p^i\operatorname{tr}A^{j+2}\big). \tag{5}
\]
A trace of order \(k\) is the probability that \(k\) independent samples have all consecutive cyclic edges, including the last to the first. For \(k=2\) this requires just one edge. Each additional factor \(p\) can be realized using one extra vertex and testing its adjacency to a uniformly selected earlier vertex. Regularity ensures the conditional expectation is \(p\). The same construction gives pure powers of \(p\) starting with one vertex. Function `trace_power` sums these tests over all sample orders, with an extra factor of \(8!\) for divisibility, canceled in `Hinge`.

## 4. The nine-sample contradiction

The [main checker](verify.py) uses `middle.json.gz` for \(6/25\le p\le1/3\) and `lower.json.gz` for \(4/25\le p\le6/25\). Both use (1), (3) and (5).

Sample nine independent uniform vertices with replacement. The graph on the nine positions is a simple triangle-free graph, including when some samples coincide. In addition to the preceding inequalities, the following are used.

* On the first eight positions, specify an induced graph type with one position marked. Let \(I\) be its indicator, \(e\) the adjacency of the mark to position nine, and \(D\) the number of adjacencies of position nine to the first eight. For degree range \([l,h]\) the expectations of \(I(e-l)\) and \(I(h-e)\) are nonnegative. Also \(\mathbb E I(8e-D)=0\). These are the three weights per marked type in `PointWeights`.
* Fix the labeled graph on \(r\) root positions. Conditional on their vertices, evaluate an integer function on the graph of these roots and \((9-r)/2\) additional positions. Use two disjoint sets of additional positions and multiply the values. Its conditional expectation is a square. Each row of `vectors` is such a function. The tests are set to zero if the specified root graph does not occur.
* In `spectral` the function has one distinguished position \(x\) besides the roots and \((7-r)/2\) further positions. Write \(g(x)\) for the average over those further positions with the roots fixed. By (1),
  \[
   1000\mathbb E_{x,y} W(x,y)g(x)g(y)+
   \mathbb E_{x,y}(1170W(x,y)-167)g(x)^2\ge0.
  \]
  This is \(1000\langle g,(A+\tau I)g\rangle\), since each row of \(W\) averages to \(p\). To measure the products use two disjoint sets of further positions. In the second term both evaluations have distinguished position \(x\).
* For completeness, a cut conditional on the root graph may assign independent signs of mean \(z_i/q\) to each vertex with adjacency pattern \(i\) to the roots. Here \(|z_i|\le q\). The expected ordered cost minus \(2/25\) is nonnegative. The two supplied certificates use no such cuts.

The integer encoding of an induced graph reads its strict lower triangle by rows, beginning at the least significant bit. The rooted graph functions are given by their values on listed flags, meaning graphs with labeled root positions and unordered additional positions, with the special position distinguished where applicable. The program checks consistency under reordering the unordered positions. It evaluates products by taking the Gram matrix of each list of functions.

To enumerate the types, start with the empty graph. Add one vertex at a time with an arbitrary independent set as its neighbors. Every triangle-free graph arises by this construction. Relabeling by `canonical` and retaining one copy of each equal graph only removes isomorphic duplicates. The checker sums every test over the \(9!\) orders of the positions. This makes its coefficient depend only on the isomorphism type. In particular the verifier includes every matching assignment of the root labels and both orders of the distinguished pair.

All coefficients are strictly negative on all 1,897 types in both ranges. The maximum is \(-15519486923250867012485184\) for the middle certificate and \(-84761847835153644382382880\) for the lower certificate. Their expectation must be negative. Each summand has nonnegative expectation, a contradiction. This proves the theorem.

