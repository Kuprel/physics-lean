# A least character of order five

**Theorem.** Let \(V\) be any finite abelian group of order \(N\), and let \(G\) be a triangle-free Cayley graph on \(V\). Suppose a character of order five realizes the least eigenvalue of the adjacency matrix. Then
\[
 D_2(G)\le N^2/25.
\]
Equality occurs exactly for the balanced complete blow-up of a five-cycle.

In particular the group may have factors of orders other than five. On \(\mathbb F_5^r\) the hypothesis on the character is automatic for a nonempty Cayley graph. The [separate proof for those groups](../mod-five/README.md) takes a different approach.

The proof here uses [Kneser's addition theorem](https://arxiv.org/abs/1303.3539) and a small rational certificate. The [checker](verify.py) needs only the Python standard library. From this directory run

```sh
python3 -B verify.py
```

## Cuts on the five fibers

Write \(S=-S\subseteq V\setminus\{0\}\) for the connection set, so vertex \(x\) has neighbors \(x+s\) for \(s\in S\). Triangle-freeness is equivalent to no triple in \(S\) summing to zero, allowing repeated entries. This follows by translating one vertex of a triangle to zero. We may assume \(S\ne\varnothing\).

Set \(\omega=\exp(2\pi\mathrm i/5)\). Let \(\xi\) be the specified character and let \(V_j\) consist of the vertices on which \(\xi\) takes value \(\omega^j\). Write \(H=V_0\) and \(M=|H|=N/5\). The sets
\[
 A=S\cap V_0,\qquad B=S\cap V_1,\qquad C=S\cap V_2
\]
have sizes \(aM,bM,cM\), respectively. The remaining sets in \(V_3,V_4\) are \(-C,-B\).

Put \(g=(\sqrt5-1)/2\). The eigenvalues at \(\xi,\xi^2\), divided by \(M\), are
\(a+gb-(1+g)c\) and \(a-(1+g)b+gc\). Indeed a character is an eigenfunction with eigenvalue equal to its sum on \(S\). Minimality gives \(c\ge b\). Also \(a\le 1/2\), since if \(A\) is nonempty its translate by any of its elements is disjoint from \(A\).

If \(a=b=0\), every edge joins consecutive classes in cyclic order \(0,2,4,1,3\). Alternating signs leaves just one pair of consecutive classes uncut, at cost \(cM^2\). Equality requires \(c=1\) and then follows by [merging twins](../reductions.md). Henceforth \(a+b>0\). In this case \(c\le1/2\). An element of \(A\) translates \(C\) into its complement in \(V_2\). If \(B\) is nonempty, any \(x\in B\) gives the same conclusion by the bijection \(y\mapsto -x-y\) of \(V_2\).

Suppose for contradiction that \(m=2D_2(G)/N^2\ge2/25\). In the cyclic order above use signs \(+,-,+,-,+\). The ordered cost multiplied by 50 is \(10a+12b+4c\). Each of the first and last classes has a tie among its external neighbors, with equal numbers of each sign. Giving independent fair signs to the first class instead saves \(a\) in this scale. Thus
\[
 9a+12b+4c\ge4. \tag{1}
\]
Alternatively, in the original cut flip any independent subset of the union of these two classes. Each flipped vertex saves \(aM\) uncut edges because of the tie, and there is no double counting. Intersect the two classes with the neighborhood of a vertex of \(V_0\) or \(V_2\). These neighborhoods are independent and give \((a+c)M\) or \((b+c)M\) vertices, respectively. Consequently
\[
 10a+12b+4c-4a(c+d)\ge4 \qquad(d=a,b). \tag{2}
\]

## Moments of the other characters

For any character \(\eta\) define
\[
 f_j(\eta)=M^{-1}\sum_{s\in S\cap V_j}\eta(s),\qquad
 (d_0,d_1,d_2,d_3,d_4)=(a,b,c,c,b).
\]
We have \(f_{-j}=\overline{f_j}\) and \(|f_j|\le d_j\). Use the linear functional
\[
 \mathcal L(P)=\frac15\sum_{\eta\notin\langle\xi\rangle}P(\eta).
\]
For a product of the \(f_j\)'s the functional vanishes unless the indices sum to zero modulo five. Multiplying \(\eta\) by \(\xi\) proves this by invariance. For zero total index,
\[
 \mathcal L(f_i f_{-i})=d_i(1-d_i),\qquad
 \mathcal L(f_i f_j f_k)=-d_i d_j d_k. \tag{3}
\]
Indeed first sum over all characters and divide by five. Orthogonality makes the pair sum \(d_i\) by counting opposite pairs, and the triple sum zero by triangle-freeness. Removing the five powers of \(\xi\) subtracts the corresponding products of densities. Replacing \(\eta\) by its inverse also shows that conjugate products have the same value under \(\mathcal L\).

We will use variables
\[
 u=10a,\qquad v=10b,\qquad w=10c,\qquad
 X=10f_0,\quad Y=10f_1,\quad Z=10f_2/4.
\]
Put \(\gamma=15451/25000>g\), which follows by squaring \(1+2\gamma>\sqrt5\). Since \(w\ge v\), minimality of the eigenvalue at \(\xi\) implies
\[
 E=w+\gamma(w-v)-u+X+Y+\overline Y+4(Z+\overline Z)\ge0. \tag{4}
\]
In fact the inequality with \(g\) is the comparison of the eigenvalue at \(\eta\) with that at \(\xi\), multiplied by \(10/M\).

## What the certificate proves

The two blocks in [certificate.json.gz](certificate.json.gz) rule out the following two ranges under our assumption \(m\ge2/25\).

* **Main block.** Here \(a\ge1/5000\). We use \(u\ge1/500\), \(v\ge0\), \(w\ge v\), \(w\le5\), (1) and (2).
* **Small block.** Here \(a\le1/5000\) and \(c\le889/2000\). Drop the zeroth fiber from the calculation. Set \(u=X=0\) in the polynomials, retaining only \(v,w,Y,Z\). Inequality (4) is still valid since this adds \(10a-10f_0\ge0\) to its left side. We use \(v\ge0,\ w\ge v,\ w\le5,\ w\le889/200\), and \(12v+4w+9/500\ge40\) from (1). The identities (3) still hold for the retained indices.

Every term checked is of one of two forms
\[
 P\,|F|^2\qquad\text{or}\qquad \mathcal L(P\,|F|^2).
\]
In the first form \(P,F\) involve only density parameters, with \(P=1\) or a nonnegative left side from the listed inequalities written with right side zero. The checker multiplies (1) and (2) by 10 when using the scaled variables. In the second form \(P\) may also be \(E\), one of
\[
 u+X,\quad u-X,\quad u^2-X^2,\quad v^2-Y\overline Y,\quad
 w^2/16-Z\overline Z,
\]
or the product of \(E\) with one of these. The bounds on the \(f_j\)'s show that these factors are nonnegative. Each monomial of a summed \(F\) has at least one character variable. Therefore every term under \(\mathcal L\) has at least two such variables.

Here are full details of the encoding and the final estimate. Each record specifies whether the term is summed, the name of the factor, a monomial basis and rows of integer coefficients. Each row gives one polynomial \(F\). A basis string is the product of its digits, which stand in order from 0 through 7 for
\[
 X,\ Y,\ Z,\ \overline Z,\ \overline Y,\ r,\ s,\ t .
\]
For the main block \((r,s,t)=(u-1,v-1,w-4)\). For the small block \((r,s)=(v-7/4,w-9/2)\) and digits 0 and 7 are absent. The empty string is 1.

The checker expands the squares, deletes terms whose indices do not sum to zero under \(\mathcal L\), and substitutes (3) for character degrees two and three. For degrees four and higher it only identifies conjugate terms. Every remaining monomial has total degree at most six and absolute value at most \(5^6\). For an ordinary monomial all variables are bounded by 5 in absolute value. For a summed monomial take two of its character factors. Each has squared norm under \(\mathcal L\) at most 25 by (3), so their absolute product sums to at most 25 by Cauchy-Schwarz. Bound the other factors by 5 each.

If the remaining constant is \(K\) and the coefficients of all other monomials are \(e_i\), the checker verifies exactly that
\[
 K+5^6\sum_i |e_i|<0 .
\]
This contradicts nonnegativity of the sum of squares with their factors. The main block uses 51 squares and the small block uses 29. No numerical optimization is used in verification.

## Very few steps in the kernel

It remains to consider \(a<1/5000,\ c>889/2000\). By (1),
\[
 3b+c\ge19991/20000,\qquad 2c+b>1+1/14 .
\]
Let \(K\) now denote the stabilizer of \(C+C\). This is a subgroup of \(H\) because \(C+C\) is nonempty and lies in \(V_4\). Put \(h=|H/K|\) and let \(\ell\) be the size of the image \(C'\) of \(C\) in \(V/K\). By Kneser's theorem \(C+C\) consists of at least \(2\ell-1\) cosets of \(K\). It avoids \(-B\), so the image \(B'\) has size at most \(j=h+1-2\ell\). Thus
\[
 ch\le\ell,\qquad bh\le |B'|\le j,\qquad 2c+b\le1+1/h.
\]
In particular \(h\le14\), and \(\ell\le h/2\) since \(b>0\).

The function `check_quotients` checks the integers \(1\le\ell\le h/2\) with \(\ell>889h/2000\) and
\(3j+\ell\ge19991h/20000\). The pairs \((h,\ell)\) are
\[
 (2,1),\quad (4,2),\quad (6,3),\quad (11,5).
\]
For each pair, set \(b_*=(19991h/20000-\ell)/3\). The checker verifies
\[
 b_*>j-1,\qquad b_*-(j-1)+889h/2000-(\ell-1)>1.
\]
The first inequality forces \(|B'|=j\), so \(-B'\) fills the complement of \(C'+C'\) in the fourth fiber of the quotient. The second inequality ensures that \(B'+B'\) avoids \(C'\). Indeed, the relative density of \(B\) in each occupied coset is at least \(bh-(j-1)\), and the analogous bound for \(C\) is \(ch-(\ell-1)\). If two occupied \(B\)-cosets summed to an occupied \(C\)-coset, translating the second by any point of \(B\) in the first would force an intersection with \(C\).

The group \(H/K\) is cyclic. The only other possibility at these orders is the four-element binary group, where a two-element set has sumset of size two, whereas the required size is three. Since \(5\) and \(h\) are coprime, \(V/K\) is cyclic of order \(n=5h\), with coordinates modulo 5 and modulo \(h\). We choose the first coordinate to agree with the original fiber index. For example, the subgroup of elements of order dividing \(h\) is \(H/K\), and a generator of the subgroup of order five can be chosen to have fiber index one.

Enumerate all \(\ell\)-subsets of the second coordinate for \(C'\). The set \(B'\) is then determined by the complement rule. Keep the choices meeting the size and sum restrictions above. There are 32 choices across the four orders.

For any retained choice let \(J\subset\mathbb Z/n\mathbb Z\) be the steps in fibers 1 and 2 with second coordinate in \(B'\) and \(C'\), respectively. Complete these steps and their negatives to whole cosets in \(V\). This covers every original edge from \(S\setminus A\). On quotient vertex \(x\) use the sign of \(\sin(2\pi r x/n+\theta)\), with uniform random angle \(\theta\), and pull the cut back to \(V\). At step \(y\) the two signs agree with probability \(|n-2[ry]_n|/n\), where brackets give the residue in \(\{0,\ldots,n-1\}\). Counting all edges from \(A\) as uncut costs at most \(a/5\) in ordered density. The checker verifies for every choice that
\[
 m\le \frac1{25000}+
 \frac{2}{n^2}\min_{1\le r<n}\sum_{y\in J}|n-2[ry]_n|<\frac2{25}.
\]
This last contradiction proves the theorem. \(\square\)

