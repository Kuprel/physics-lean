# Least characters of order three or six

**Theorem.** Let \(V\) be a finite abelian group of order \(N\). Let \(S=-S\subset V\setminus\{0\}\). If the graph joining \(x\) to \(x+u\) for \(u\in S\) is triangle-free and has a least adjacency eigenvalue realized by a character of order three or six, then
\[
 D_2(G)<N^2/25 .
\]
Here \(D_2(G)\) counts the minimum number of unordered edges left uncut by a bipartition. The same conclusion holds for a least character of order two. This covers all finite abelian groups of exponent dividing six.

The argument uses the [signless Laplacian bound of Cai, Chen and Zhang, Theorem 1](https://arxiv.org/abs/2610.14503) and [Kneser's addition theorem](https://arxiv.org/abs/1303.3539). The order-three case is independent of both results. The [finite check](order6.py) for the order-six argument can be repeated with `python3 -B order6.py`.

Write \(p=|S|/N\) and \(m=2D_2(G)/N^2\). Thus \(m\) is the minimum uncut edge density counting ordered pairs. We may assume \(S\ne\varnothing\). The triangle-free condition says that \(S\) is sum-free, since a relation \(x+y=z\) in \(S\) gives the triangle \(0,x,z\), and any triangle translates to one containing zero.

## A least character

Use additive notation for character indices, so that \(\chi_{\eta+\xi}=\chi_\eta\chi_\xi\). For each character put
\[
 x_\eta=\frac1N\sum_{u\in S}\chi_\eta(u).
\]
Symmetry makes these numbers real. The characters form an orthogonal eigenbasis for the adjacency matrix divided by \(N\), with eigenvalues \(x_\eta\). Indeed, translating a character by \(u\) multiplies it by \(\chi_\eta(u)\). The trivial character has eigenvalue \(p>0\) and the trace is zero, so choose \(\xi\) with \(x_\xi=-t<0\) minimum.

For a regular graph the signless Laplacian is the adjacency matrix plus the degree times the identity. Thus the bound of Cai, Chen and Zhang gives
\[
 p-t\le 7/50. \tag{1}
\]
Take \(\xi\) of order two, three or six as appropriate. In order two the character itself gives signs, with ordered uncut cost \((p-t)/2\le7/100\).

## Order three

This section only requires that a finite abelian group has a least character of order three. Use its three fibers as parts. Let \(a,b,b\) be the respective densities of \(S\) in the fibers indexed by \(0,1,2\). From the character values,
\[
 p=(a+2b)/3,\qquad -t=(a-b)/3,\qquad a=p-2t,\quad b=p+t .
\]
Give two parts opposite constant signs, and each vertex of the third part an independent fair sign. The expected ordered cost gives
\[
 m\le \frac{5a+4b}{18}=\frac b2-\frac{5t}{6}. \tag{2}
\]

We claim
\[
 b^2\le t. \tag{3}
\]
Partition the character indices into triples \(\{\eta,\eta+\xi,\eta+2\xi\}\). For one triple denote its three eigenvalues by \(x_1,x_2,x_3\) and put
\[
 L=x_1+x_2+x_3,\qquad z_i=x_i-L/3,\qquad
 U=\sum_i z_i^2,\qquad W=\sum_i z_i^3 .
\]
Use \(\sum_T\) for a sum over triples. The following global identities follow from orthogonality and sum-freeness.
\[
 \sum_\eta x_\eta^2=p,\quad
 \sum_T L^2=a,\quad
 \sum_\eta x_\eta^3=0,\quad
 \sum_T L^3=0,\quad
 \sum_T L\sum_i x_i^2=0.
\]
For the two identities involving only \(L\), note that \(L\) is the normalized Fourier coefficient of \(S\) restricted to the kernel of \(\xi\). Summing the three characters cancels the other two fibers, and every character on the kernel occurs once after restriction of the triples. The square identities count opposite pairs. The cube identities count triples of elements of the symmetric set summing to zero, which cannot occur. For the last identity, expand it as
\(\sum_{\eta}\sum_{j=0}^2 x_\eta^2 x_{\eta+j\xi}\).
Each term after summing over \(\eta\) counts the same forbidden triples, with the third entry weighted by a character value.

Expanding the centered powers now gives
\[
 \sum_T U=p-a/3=2b/3,\qquad \sum_T LU=0,\qquad \sum_T W=0.
\]
For each triple,
\[
 W\ge -\tfrac12(t+L/3)U. \tag{4}
\]
In fact \(z_i\ge -t-L/3\) and \(W=3z_1z_2z_3\) since the \(z_i\) sum to zero. If \(W<0\), write the three numbers as \(-h,u,v\) with \(u,v>0\), \(h=u+v\). Then \(U=2(h^2-uv)\) and \(3huv\le hU/2\) by \(4uv\le h^2\). Since \(h\le t+L/3\), this proves (4). The case \(W\ge0\) is immediate.

The triple containing the trivial character is \((p,-t,-t)\). For this triple \(L=a\), \(U=2b^2/3\) and \(W=2b^3/9\). Summing (4) over all other triples gives
\[
 \frac{2b^3}{9}\le\frac12\left(\frac{2tb}3-
                       (t+a/3)\frac{2b^2}3\right).
\]
Now \(t+a/3=b/3\), so \(2b^3/3\le2tb/3\). Since \(b>0\), this proves (3). Combining (2) and (3) gives
\[
 m\le \frac b2-\frac{5b^2}{6}
 =\frac{3}{40}-\frac56\left(b-\frac3{10}\right)^2<\frac2{25}.
\]

## Order six

Here \(V\) can be any finite abelian group. Write the least character as
\((-1)^\alpha\omega^\beta\) with \(\omega=\exp(2\pi\mathrm i/3)\). The homomorphisms \(\alpha,\beta\) to the groups of order two and three are both onto, so the combined map is onto. With the ternary coordinate in order \(0,1,2\), write \(a_0,a_1,a_1\) for the densities of \(S\) in the three fibers with \(\alpha=0\), and \(b_0,b_1,b_1\) for the densities with \(\alpha=1\). In particular
\[
 6p=a_0+2a_1+b_0+2b_1,\qquad
 -6t=a_0-a_1-b_0+b_1.
\]
By (1),
\[
 2a_0+a_1+3b_1\le21/25. \tag{5}
\]

Use the sign \((-1)^\alpha\) times a ternary sign pattern with one minus and two pluses. At a nonzero ternary difference, one third of starting positions have equal ternary signs. This gives
\[
 m\le(3a_0+2a_1+4b_1)/18.
\]
Assume \(m\ge2/25\). Then \(3a_0+2a_1+4b_1\ge36/25\). Subtracting \(3/2\) times (5) gives \(a_1-b_1\ge9/25\). Write \(A=(a_0+2a_1)/3\). The same inequalities give
\[
 a_1\ge9/25,\qquad b_1\le a_1-9/25,\qquad
 8/25\le A\le 7/50+(a_1-b_1)/2. \tag{6}
\]
For the lower bound on \(A\), the cut bound is also \(4(p-t)/9+A/18\).

### A quotient of the kernel

Let \(H=\ker\alpha\cap\ker\beta\), \(L=\ker\alpha\), and \(U=S\cap\{\alpha=0,\beta=1\}\). No three elements of \(U\) sum to zero. Take the stabilizer \(K\) of \(U+U\), necessarily contained in \(H\). Put \(Q=H/K,\ q=|Q|\), and let \(D\) be the image of \(U\) in \(L/K\).

Since \(U+U\) consists of entire \(K\)-cosets, \(D+D\) avoids \(-D\). Both are contained in the same fiber of size \(q\). Kneser's theorem gives \(|D+D|\ge2|D|-1\). Thus
\[
 q<3a_1q\le3|D|\le q+1.
\]
It follows that \(3|D|=q+1\) and \(q\le25/2\), by \(a_1\ge9/25\). Hence \(q=2,5,8\) or \(11\).

The groups of orders \(q\) and three have coprime orders. Write \(L/K\) as \(\mathbb Z/3\mathbb Z\times Q\) with the first coordinate given by \(\beta\). For example, multiplying a lift of \(1\) by a multiple of \(q\) congruent to \(1\bmod 3\) gives an element of order three lifting \(1\). Write \(D=\{1\}\times T\). Then \(0\notin T+T+T\). Every occupied coset has relative density at least
\[
 a_1q-(|T|-1)\ge (9/25)q-(q-2)/3 >1/2.
\]
Consequently \(U-U\) fills all cosets with second coordinate in \(T-T\) and first coordinate zero. Indeed any two subsets of relative density above half intersect after translation into the same coset. These differences avoid \(S\). The image of \(S\cap L\) is therefore contained in
\[
 (\{0\}\times(Q\setminus(T-T)))\ \cup\
 (\{1\}\times T)\ \cup\ (\{2\}\times(-T)). \tag{7}
\]

Let \(m_L\) be the minimum ordered uncut density on \(L\) normalized by \(|L|^2\). Use translated copies of a best cut on the two cosets of \(L\), orienting them independently. We obtain
\[
 m\le m_L/2+(b_0+2b_1)/12. \tag{8}
\]

### The four possible orders

**Order two.** Here \(T\) consists of the nonzero element. All steps in (7) change the binary coordinate, so \(m_L=0\). Also \(a_1\le1/2\) and \(b_1\le7/50\). If \(a_0>0\), translation by an element of \(S\cap H\) gives \(b_0\le1/2\). If \(b_1>0\), subtract \(U\) from an element of \(S\) in the \((1,1)\) fiber. The resulting elements avoid \(S\) in the \((1,0)\) fiber, giving \(b_0\le1-a_1\le16/25\). Either bound gives \(m\le(16/25+7/25)/12<2/25\). If \(a_0=b_1=0\), the original cut gives \(m\le a_1/9\le1/18\).

In particular this already suffices when the exponent divides six. In that case \(Q\) is a binary vector space because \(q\) is coprime to three. If \(q=8\), the set \(T\) has size three. A three-element subset of a binary vector space has a sumset of size at most four, in contradiction to \(|D+D|\ge5\).

**Order five.** In \(\mathbb Z/5\mathbb Z\) the two-element sets with no zero triple are the pairs \(\{x,-x\}\) with \(x\ne0\). Indeed neither entry can vanish, and any pair of nonzero entries which are not opposites has one equal to minus twice the other. Here \(Q\setminus(T-T)=T\). Thus all steps in (7) have second coordinate \(x\) or \(-x\), and alternating signs around this five-cycle gives \(m_L\le A/5\). The five consecutive pairs have equal edge weight by translation.

We have \(a_1\le2/5\), so (6) gives \(A\le17/50,\ a_0\ge4/25,\ b_1\le1/25\). If \(b_1=0\), use \(b_0\le1/2\) by translation with an element of \(S\cap H\). If \(b_1>0\), subtract \(U\) from a fixed element of \(S\) in the \((1,1)\) fiber. In the \((1,0)\) fiber this excludes \(a_1|H|\) points from \(S\) in two \(K\)-cosets. The total contribution of these two cosets to \(b_0\) is at most \(2/5-a_1\). The other three cosets contain two consecutive ones in the cyclic order with step \(x\). Translating by an element of \(S\cap H\), or its negative, maps one onto the other and takes points of \(S\) outside \(S\). Hence their two relative densities sum to at most one. The three cosets together contribute at most \(2/5\). This gives \(b_0\le4/5-a_1\le11/25\) when \(b_1>0\). In both cases \(b_0+2b_1\le13/25\). Thus (8) gives
\[
 m\le 17/500+13/300 < 2/25 .
\]

**Orders eight and eleven.** Now \(a_1\le3/8\), so \(b_1\le3/200\) and \(a_0\ge21/100>0\). In particular \(b_0\le1/2\). We check that (7) gives \(m_L\le1/15\).

The [short checker](order6.py) tries all \((q+1)/3\)-subsets \(T\) with \(0\notin T+T+T\) in each abelian group of these orders, 57 sets in total. It takes all the steps in (7) and tries every character of \(\mathbb Z/3\mathbb Z\times Q\). Give a point the sign of the imaginary part of its character value after multiplying by a uniformly random unit complex number. For \(n=3q\), a step of character value \(\exp(2\pi\mathrm i r/n)\), \(0\le r<n\), leaves its ends with equal signs with probability \(|n-2r|/n\). The checker verifies that some character has \(\sum |n-2r|\le n^2/15\) over the steps. Pulling the cut back gives the claimed bound, since all the quotient fibers have equal size and completing the steps to full cosets only increases cost.

Thus (8) gives \(m\le1/30+53/1200<2/25\), the last contradiction. This proves the theorem. \(\square\)

