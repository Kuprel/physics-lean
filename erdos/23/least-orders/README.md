# Least characters of orders seven, eight and nine

**Theorem.** Suppose a triangle-free Cayley graph on a finite abelian group of size \(N\) has a least adjacency eigenvalue realized by a character of order \(7\), \(8\) or \(9\). Then
\[
 D_2(G)<N^2/25,
\]
where \(D_2\) counts the fewest unordered edges left uncut by a bipartition.

In particular, the [sign case](../signed-eigenvector.md) and the [cube-root case](../third-roots.md) together with this theorem give a strict bound for every such graph on a group of exponent dividing \(8\) or \(9\). A similar result for groups of exponent seven has a [separate proof](../mod-seven/README.md).

The argument extends the [order-five method](../order-five/README.md). It uses only finite character orthogonality, explicit cuts and rational polynomial identities. The independent [checker](verify.py) needs only the Python standard library. Run the following in this directory.

~~~sh
python3 -B verify.py
~~~

## Set-up

Let \(S=-S\) be the set of connection steps, with \(0\notin S\). Vertices \(x,y\) are adjacent when \(y-x\in S\). Triangle-freeness means that no three members of \(S\) sum to zero, even allowing repeats. Indeed a triangle gives three such steps, and steps \(s,t,u\) summing to zero give the triangle \(0,s,s+t\).

Fix the specified character \(\xi\) of order \(q\). Its \(q\) fibers \(V_j\), indexed by the character value \(\exp(2\pi\mathrm i j/q)\), each have size \(M=N/q\). Put
\[
 S_j=S\cap V_j,\qquad d_j=|S_j|/M.
\]
Indices are taken modulo \(q\), with \(d_{-j}=d_j\). Write \(a,b,c,d,e\) for \(d_0,d_1,d_2,d_3,d_4\) when applicable.

For each \(i\), we have \(d_i+d_{2i}\le 1\). If \(S_i\) is nonempty, translate it by any of its members into \(V_{2i}\) and use disjointness from \(S_{2i}\). This also gives \(a\le 1/2\). More generally, if \(d_i+d_j>1\), the sum \(S_i+S_j\) fills \(V_{i+j}\) by intersection after reflection and translation, so \(d_{i+j}=0\).

Assume for a contradiction that \(m=2D_2(G)/N^2\ge 2/25\). We count ordered pairs for this normalization.

## The cuts

Give the first \(\lceil q/2\rceil\) classes positive signs and all others negative signs in the cyclic order. A step at distance \(i\le q/2\) leaves \(q-2i\) of the \(q\) starting classes with the same sign at both ends.

**Seven.** The cost of this cut times \(98\) is
\[
 C=14a+20b+12c+4d .
\]
We first deduce \(d\le13/25\). If \(d>1/2\), then \(S_3-S_3\) and \(S_3+S_3\) fill their fibers, so \(a=b=0\). Now \(c+d\le1\) from \(d_2+d_4\le1\). Hence \(196/25\le C\le12-8d\), as required.

In the original cut, a vertex of class \(0\) or \(3\) sees equally many vertices of each sign outside its own class among its neighbors. Giving the vertices in class \(0\) independent fair signs saves \(a\) in expectation in this scale. Alternatively, flipping any independent set of vertices of these two classes saves \(aM\) unordered uncut edges per vertex. For such a set, use the neighbors in those classes of a fixed vertex of class \(0\) or \(4\). Their numbers are \((a+d)M\) or \((b+d)M\). Consequently
\[
 C-a,\qquad C-4a(a+d),\qquad C-4a(b+d)
 \quad\text{are all at least }196/25 .
\]

**Eight.** The consecutive-class cut, the parity cut and the repeating pattern \(+,+,-,-\) respectively show that
\[
 a+\tfrac32 b+c+\tfrac12 d,\qquad a+2c+e,\qquad a+b+d+e
 \quad\text{are all at least }16/25 .
\]
Each expression equals eight times the corresponding ordered cost.

**Nine.** The consecutive-class cut has cost times \(162\) equal to
\[
 C=18a+28b+20c+12d+4e.
\]
We have \(d\le1/2\) because \(2\cdot 3=-3\bmod9\). Also \(d+e\le1\). Otherwise \(e>1/2\), which forces \(a=b=0\) by taking differences and sums in \(S_4\). Also \(S_3+S_4\) fills \(V_7\), so \(c=0\). This gives \(C\le 10<324/25\), a contradiction.

The two externally tied classes now have indices \(0,4\). As before, flip their vertices in the neighborhood of a fixed vertex. Choosing this vertex in classes \(0,5,6\) gives respectively \((a+e)M,(b+e)M,(c+d)M\) vertices. Thus
\[
 C,\qquad C-4a(a+e),\qquad C-4a(b+e),\qquad C-4a(c+d)
 \quad\text{are all at least }324/25 .
\]

## The spectral variables

Let \(\eta\) range over the characters of the group. Use
\[
 f_j(\eta)=M^{-1}\sum_{s\in S_j}\eta(s),
 \qquad \mathcal L(P)=q^{-1}\sum_{\eta\notin\langle\xi\rangle} P(\eta).
\]
Then \(f_{-j}=\overline{f_j}\), \(|f_j|\le d_j\). For a product of these functions the functional \(\mathcal L\) vanishes unless the indices sum to zero modulo \(q\), by invariance under multiplying \(\eta\) by \(\xi\). For indices summing to zero,
\[
 \mathcal L(f_i f_{-i})=d_i(1-d_i),\qquad
 \mathcal L(f_i f_j f_k)=-d_i d_j d_k .
\]
In fact the sum over all characters divided by \(q\) counts opposite pairs with the first normalization, giving \(d_i\), and counts forbidden triples with the second, giving zero. The removed \(q\) characters contribute the products of densities. Products and their conjugates have the same sum by replacing \(\eta\) by its inverse.

A character is an adjacency eigenvector with eigenvalue given by its sum over \(S\). Write \(L_r\) for \(10/M\) times the eigenvalue at \(\xi^r\). Put \(U_i=10d_i\) and \(h=\lfloor q/2\rfloor\). Then
\[
 L_r=U_0+\sum_{i=1}^{h}\nu_i \cos(2\pi r i/q)U_i,\qquad
 \nu_i=\begin{cases}1&2i=q,\\2&2i\ne q.\end{cases}
\]
The checker uses a rational linear upper bound \(T\) on \(-L_1\), and upper bounds \(P_r\) on \(L_r\) for \(2\le r\le h\). Hence the least eigenvalue hypothesis gives
\[
 T+P_r\ge0,\qquad E(\eta)=T+10\sum_{j=0}^{q-1} f_j(\eta)\ge0 .
\]
All coefficients in these upper bounds are rounded upwards in units of \(10^{-6}\). Some exact integers are increased by one such unit.

For clarity the nonintegral values of \(2\cos(2\pi i/q)\) can be checked without evaluating trigonometric functions. For \(q=7\), the three values in descending order are roots of \(z^3+z^2-2z-1\), by grouping inverse terms in the geometric sum of seventh roots. The three intervals, in millionths, have left endpoints \(1246979,-445042,-1801938\), each of length one. For \(q=8\) the two values are \(\pm\sqrt2\), with \(1414213<10^6\sqrt2<1414214\). For \(q=9\) the values at \(i=1,2,4\) are the roots of \(z^3-3z+1\) by the triple-angle identity. Their intervals in millionths have left endpoints \(1532088,347296,-1879386\), again of length one. In each cubic the signs at opposite ends of each interval differ, giving all three roots.

## The rational certificates

The checker uses the following scales for \(i=0,\ldots,h\), extended by reflection to all indices.
\[
 s^{(7)}=(1,1,3,4),\qquad s^{(8)}=(2,1,2,4,2),\qquad
 s^{(9)}=(1,1,1,4,4).
\]
Put \(X_j=10 f_j/s_j\), and let \(u_i=U_i-s_i\). Three compressed files, [order seven](order7.json.gz), [order eight](order8.json.gz) and [order nine](order9.json.gz), supply integer polynomials in these variables.

Each term is either \(P|F|^2\) in density variables alone, or \(\mathcal L(P|F|^2)\). In the first case \(P\) is 1 or a nonnegative expression from the bounds above. The checker expresses the cuts in the \(U_i\) variables and multiplies the inequalities by positive constants to clear some denominators. In the second case \(P\) is 1, \(E\), a bound
\[
 U_i\pm s_i X_i \quad(2i=0\bmod q),\qquad
 U_i^2/s_i^2-X_i X_{-i}\quad(2i\ne0\bmod q),
\]
or \(E\) times one of these bounds. These expressions are nonnegative by the absolute value bounds on \(f_i\).

A record gives the summation flag, the name of \(P\), a monomial basis and the integer coefficient vectors of the polynomials \(F\). The symbols begin with \(0,1,\ldots,9\) and continue with the lowercase alphabet. The first \(q\) symbols denote the \(X_j\), followed by the \(h+1\) variables \(u_i\). A word is a product, with the empty word equal to 1. Every monomial of a summed \(F\) has at least one character variable.

After expanding squares, the checker substitutes the moment identities for character degrees two and three. For higher degrees it only discards terms with nonzero index sum and identifies conjugate terms. Every remaining monomial has total degree at most five. In absolute value it is at most \(10^5\). For ordinary monomials this follows from the variable bounds. For summed ones use Cauchy-Schwarz on two character factors, since \(\mathcal L(|X_j|^2)\le25\), and bound any other factors by 10 each.

Writing \(K\) for the resulting constant coefficient and \(e_i\) for all the others, the exact check gives
\[
 K+10^5\sum_i|e_i|<0
\]
for each order. This contradicts nonnegativity of the sum. The checks use 33, 50 and 58 squares respectively. \(\square\)

