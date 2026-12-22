# A strict bound for Cayley graphs over the field of seven elements

**Theorem.** Let \(V=\mathbb F_7^r\) have \(N\) elements. Fix \(S=-S\subset V\setminus\{0\}\), and join \(u,v\) when \(v-u\in S\). If the graph is triangle-free then
\[
 D_2(G)<N^2/25 .
\]
Here \(D_2\) is the minimum number of unordered edges left uncut by a bipartition.

The proof counts short additive relations in two ways. One uses cuts into two sides built from seven equal parts. The other uses a plane and a translate of that plane. The computer calculation has the same size for every dimension \(r\).

To check it, run the following in this directory with Python 3.9 or newer and a C++17 compiler.

~~~sh
python3 -B verify.py
~~~

The [checker](verify.py) reads [integer coefficients](weights7.json) and compiles the [independent set search](planecheck.cpp) in a temporary directory. All sign checks use integer or rational arithmetic.

## 1. A plane and its translate

Write \(f=1_S,\ p=|S|/N,\ m=2D_2(G)/N^2\). Both \(p\) and \(m\) count ordered pairs. Triangle-freeness says exactly that \(S\) is sum-free. Indeed, a relation \(x+y=z\) in \(S\) gives a triangle on \(0,x,z\), and conversely translate a triangle to put one vertex at zero.

Choose a uniformly random linear map \(L:E=\mathbb F_7^2\to V\), allowing singular maps. Independently choose a uniform \(s\in V\). Put
\[
 T=L^{-1}(S),\qquad U=\{x\in E:s+Lx\in S\}.
\]
Then \(T\) is symmetric, avoids zero and is sum-free. Also \((U-U)\cap T=\varnothing\), so \(U\) is an independent set in the Cayley graph defined by \(T\). Conditional on \(L\), the mean of \(|U|/49\) is \(p\).

Each one-dimensional subspace contains at most one opposite pair from \(T\). Indeed, if it contains \(u\in T\), then \(2u\notin T\) and \(3u\notin T\) since \(3u+3u=-u\). The checker tries all \(4^8\) choices on the eight directions. Exactly 10,171 sets are valid, forming 24 orbits under invertible linear maps. Each has \(k=|T|\le14\).

Define
\[
 L_1=k/48,\qquad L_2=k(k-2)/2016.
\]
These have expectations \(p,p^2\). The plane has \(48\cdot42=2016\) ordered bases, and \(k(k-2)\) have both vectors in \(T\). For any fixed basis \(i,j\), the vectors \(Li,Lj\) are independent and uniform. Since \(k\le14\), we have \(p^2\le(2/7)p\). The same reasoning applies to every subspace of \(V\) with the connection set restricted to it.

Assume for contradiction that \(m\ge 2/25\). A fair random cut gives \(m\le p/2\), so
\[
 4/25\le p\le2/7. \tag{1}
\]

## 2. Cuts using seven fibers

Fix a nonzero linear form \(\xi:V\to\mathbb F_7\). Let \(a,b,c,d\) be the proportions of the fibers at \(0,\pm1,\pm2,\pm3\) occupied by \(S\). Opposite fibers have equal proportions. We have
\[
 a+2b+2c+2d=7p,\qquad 0\le a\le2/7.
\]
If \(a>0\), choose \(u\in S\cap\ker\xi\). Each fiber splits into seven-point lines of step \(u\). At most three members of each line belong to \(S\). Thus \(b,c,d\le3/7\).

If \(a=0\) and all three other entries are positive, each is at most \(1/2\). For each nonzero \(j\), choose \(v\in S\) in fiber \(2j\). The involution \(x\mapsto v-x\) of fiber \(j\) sends its members in \(S\) into the complement. If exactly two entries are positive we may cycle \(b,c,d\) so \(d=0\). We still have \(b\le1/2\), and adding an element in \(S\) from fiber 1 gives \(b+c\le1\). If only one is positive, the graph lies along a seven-cycle of fibers. An alternating cut leaves just one consecutive pair uncut, of ordered cost \(p/7<2/25\).

For any cyclic permutation \((x,y,z)\) of \((b,c,d)\), order the fibers by the step corresponding to \(x\). Differences at distances \(1,2,3\) now have densities \(x,y,z\). Use signs
\[
 +,+,-,+,-,+,- .
\]
Of the seven pairs of parts at each of those distances, respectively \(1,5,3\) are uncut. Thus 98 times the ordered cost equals \(14a+4x+20y+12z\). Replace the signs of the first part by independent fair signs. This part saw one of each sign at each distance, so its expected external cost stays the same and its internal contribution is halved. Consequently
\[
 13a+4x+20y+12z\ge196/25. \tag{2}
\]

There is another improvement. Each vertex in either of the first two parts originally has excess of same-sign over opposite-sign neighbors equal to \(aN/7\). Flip vertices of these parts lying in one neighborhood. They are independent, so the gains add. The neighborhood of a vertex in the first part flips \((a+x)N/7\) vertices. The neighborhood of a vertex in the part at distance three from both flips \(2zN/7\). With \(Q=14a+4x+20y+12z-196/25\) this gives
\[
 Q\ge4(a^2+ax),\qquad Q\ge8az. \tag{3}
\]
For \(t\le a\le h\) with \(a>0\), put \(C=3/7\). In (3) use the linear lower bounds
\[
\begin{aligned}
 a^2&\ge 2ta-t^2,& ax&\ge tx,\\
 a^2&\ge 2ha-h^2,& ax&\ge hx+C(a-h)
\end{aligned}
\]
and the analogous product bounds for \(az\). These follow by completing a square and using \(0\le x,z\le C\). Each row gives one refinement.

## 3. Counting identities

Let \(\omega=\exp(2\pi\mathrm i/7)\). For each form including zero put
\[
 X_\xi=N^{-1}\sum_{u\in S}\omega^{\xi(u)}.
\]
These numbers are real by symmetry. For a list of nonzero residues \(w=(w_1,\ldots,w_j)\) let
\[
 M_w=\sum_\xi\prod_{\ell=1}^j X_{w_\ell\xi}.
\]
This counts tuples in \(S^j\) satisfying \(\sum_\ell w_\ell u_\ell=0\), divided by \(N^{j-1}\). Indeed the sum of all characters at a vector is \(N\) at zero and otherwise vanishes by the geometric series. The zero form contributes \(p^j\).

We concatenate entries in subscripts. Then \(M_{11}=p\), \(M_{12}=0\), \(M_{111}=0\) by counting opposite pairs, excluding doubles, and sum-freeness.

Write \(\langle H\rangle\) for \(1/2016\) times the sum of \(H(i,j)\) over ordered bases contained in \(T\). Define
\[
 R_1=\langle1_T(3i+3j)\rangle,\quad
 R_2=\langle1_T(2i+2j)\rangle,\quad
 R_3=\langle1_T(2i+4j)\rangle.
\]
Their expectations are \(M_{112}, M_{114}, M_{124}\), respectively. Solve the corresponding equation for its third entry and use symmetry.

For \(g\in E\) and nonzero residues \(u,v\) define
\[
 e(g)=|U\cap(U+g)|/49,\qquad B_{uv}=\langle e(ui+vj)\rangle .
\]
Then \(\mathbb E B_{uv}=M_{11uv}\). In fact, conditional on \(L\), the expectation of \(e(g)\) is the probability that a uniform point and its translate by \(Lg\) both belong to \(S\). Now average over \(L\) for each fixed basis and use symmetry. In particular \(\mathbb E(B_{22}-B_{44})=0\), by multiplying all four coefficients by 2 and permuting them.

Let \(J\) be the mean of \(e(g)\) over \(g\ne0\) in \(E\), and \(J_i\) the mean of \(1_T(ig)e(g)\) over the same 48 vectors. Then
\[
 \mathbb E J=p^2,\quad J_1=0,\quad
 \mathbb E J_2=\mathbb E R_2,\quad \mathbb E J_4=\mathbb E R_1 .
\]
For the last two identities, a uniform point independent of \(L\) and its translate by \(Lg\) are independent uniform points. Applying \(i\) to their difference has the same distribution in this count as applying \(i\) to their sum.

## 4. The contradiction

Each certificate specifies endpoints in units of \(1/100000\), a subdivision count (0 or 2), integers \(y_1,\ldots,y_{18}\), and an integer \(\beta_T\) for each plane orbit. The 42 intervals cover (1). Choose an interval containing the actual \(p\).

First put \(X=X_\xi,\ Y=X_{2\xi},\ Z=X_{4\xi}\). A bar means the average over the three cyclic permutations of these variables. For every nonzero \(\xi\) the first check gives
\[
\begin{aligned}
 H={}&\overline{y_3 X^2+y_4 XY+y_5 X^3-y_6 X^2Y-y_7 X^2 Z-y_8 XYZ}\\
 &-\overline{y_9 X^4+y_{10}X^3Y+y_{11}X^2Y^2+
                   y_{12}X^3Z+y_{13}X^2YZ}\ \ge0. \tag{4}
\end{aligned}
\]
The average makes the polynomial invariant under changing the generator of the direction and preserves its sum over nonzero forms.

Next put \(R=(R_1,R_2,R_3)\) and \(D=(B_{11},B_{21},B_{22},B_{41},B_{42})\). The second check gives
\[
\begin{aligned}
 P={}&y_1(L_1-p)+y_2(L_2-p^2)-y_3(p-p^2)+y_4p^2+y_5p^3\\
 &+\sum_{j=1}^3 y_{5+j}(R_j-p^3)+\sum_{j=1}^5 y_{8+j}(D_j-p^4)\\
 &+y_{14}(J-p^2)+y_{15}(B_{22}-B_{44})+y_{16}J_1\\
 &+y_{17}(J_2-R_2)+y_{18}(J_4-R_1)+\beta_T(|U|/49-p)>0. \tag{5}
\end{aligned}
\]
This holds for the entire interval, every admissible \(T\), and every independent \(U\).

The counting identities, including subtraction of the zero form, give
\[
 \mathbb E P=-\sum_{\xi\ne0} H .
\]
By (4) the right hand side is nonpositive. By (5) the left hand side is positive. This contradiction proves the theorem. \(\square\)

## 5. How to verify the two inequalities

### Fourier polynomial

Let \(u_1=b-p,\ u_2=c-p,\ u_3=d-p\), so that \(a-p=-2\sum_j u_j\). The constant part cancels in a nonzero Fourier coefficient. For \(k=1,2,4\),
\[
 7X_{k\xi}=\sum_{j=1}^3 u_j(\omega^{kj}+\omega^{-kj}-2).
\]
By symmetry the cyclic average is also the average over the six nonzero multipliers. For a word of length \(s\) expand the \(s\) factors on the right. In each factor the exponents \(kj,-kj,0\) carry weights \(1,1,-2\). We may include multiplier zero in the sum because the right hand side vanishes there. Summing over all seven multipliers kills every term whose total exponent is nonzero modulo seven. The surviving terms get a factor of seven. Thus `polynomial` computes \(6\cdot7^3\) times the cyclic average by multiplying each surviving weight by \(7^{4-s}\).

In `regions`, substitute the \(u_j\) into the necessary linear inequalities in Section 2. For \(a>0\) the checker uses either (2) alone with the basic bounds, or (2) with both linear refinements of (3) on each of \([0,1/7]\) and \([1/7,2/7]\). The other two regions cover the \(a=0\) cases, up to cyclic rotation. In each inequality written with right side zero and left side nonnegative, maximize the term involving \(p\) over the two endpoints. This can only enlarge the region.

Each resulting polytope in three variables is bounded. In `triangles`, intersect all independent triples of bounding planes and keep the feasible intersections. This gives every vertex. To see which faces suffice, take any nonzero point of the polytope and extend the ray from the origin through that point up to the last point of the polytope. A constraint that stops the ray decreases to zero, so its constant term is positive. Every such face is covered by triangles from one vertex to the boundary edges. Edges of a polygonal face come from intersections with other bounding planes. Points and segments are included by repeating vertices. This works even when the origin lies outside the polytope.

For a triangle with rational vertices \(V_i/g_i\) and \(g_i>0\), write
\[
 z=\frac{\sum_i t_i V_i}{\sum_i t_i g_i},\qquad t_i\ge0,\qquad \sum_i t_i>0 .
\]
This parametrizes the whole triangle. Substitute \(qz\) into the scaled polynomial, where \(0\le q\le1\). Multiply by the positive fourth power of the denominator and factor out \(q^2\). What remains is homogeneous of degree four in the \(t_i\), with coefficients of degree at most two in \(q\). The checker tests these coefficients for nonnegativity at both endpoints and any interior minimum. This suffices since the \(t_i\) are nonnegative. When this test is inconclusive it bisects the longest edge at its rational midpoint and checks both smaller triangles. Failure to certify a piece by depth 38 stops verification with an error. The origin has value zero. The 42 intervals require 12,017 final triangular sectors.

### Plane inequality

Multiply (5) by \(49\cdot2016\). For fixed \(T\) and certificate the result is a polynomial in \(p\) of degree at most four, plus an integer multiple of \(|U|\) and a sum of weights over unordered pairs in \(U\). Each weight depends only on the difference up to sign. Indeed, \(49e(g)\) counts each pair of difference \(\pm g\) once for a fixed nonzero \(g\).

For empty \(T\) the weights are all equal, so it suffices to try the 50 possible sizes. For a single opposite pair the graph consists of seven disjoint seven-cycles. Enumerate independent subsets on one cycle, recording their size and the correction of their pair score relative to the common weight for pairs in different cycles. Combine seven such choices allowing repetitions.

For all other \(T\) the C++ program starts with the score of the empty set. Every nonempty set has a translate containing zero. Starting there, add points in increasing order, excluding neighbors of each chosen point. We can skip scoring a set if an invertible linear map preserving \(T\) followed by a translation gives a smaller binary encoding containing zero. These transformations preserve independence and the score, and the search still visits the descendants of a skipped set. The Python checker bounds the absolute sum of all contributions before using signed 64-bit arithmetic.

Finally add the exact minimum over \(U\) to the remaining polynomial. On each interval \([l,h]\) the checker tests positivity of all five degree-four Bernstein coefficients. Equivalently, substitute \(p=(l+hs)/(1+s)\), multiply by \((1+s)^4\), and check that all five ordinary coefficients are positive. The leading coefficient gives the value at \(h\). Across all 24 orbits and 42 intervals, the smallest Bernstein coefficient after the scaling above is \(1671030144/5>0\).
