# Erdős 23 for all Cayley graphs of vector spaces over the field of five elements

**Theorem.** Let \(V=\mathbb F_5^r\) and let \(S=-S\subset V\setminus\{0\}\). Join \(u,v\) when \(u-v\in S\). If the resulting graph is triangle-free and \(N=5^r\), then
\[
 D_2(G)\le N^2/25 .
\]
Equality holds exactly when \(S\) is the union of two opposite nonzero cosets of a hyperplane. The resulting graph is a balanced complete blow-up of the five-cycle.

The proof uses a Fourier estimate and an [integer calculation](verify.cpp) in dimension **three**, regardless of the dimension \(r\) in the theorem. It gives a direct choice of cuts from linear maps to \(\mathbb F_5\).

The non-strict bound also follows from the sparse range of [Balogh, Clemen and Lidický, Theorem 2](https://arxiv.org/abs/2103.14179) and the structure result of [Reiher and Zotova](https://arxiv.org/abs/2604.02894) for large sum-free sets. The argument below is independent of both results and characterizes equality.

## Fourier notation

Write \(f=1_S\), \(p=|S|/N\), \(m=2D_2(G)/N^2\). Thus \(p\) and \(m\) both count ordered pairs. The triangle-free condition is equivalent to there being no \(x,y,z\in S\) with \(x+y=z\), including the possibility \(x=y\). A sum relation gives a triangle on \(0,x,z\), and translating any triangle to have one vertex zero gives a sum relation. Assume \(S\ne\varnothing\). On each affine line in the direction of a fixed element of \(S\), no two consecutive points can lie in \(S\). In particular \(p\le2/5\).

For each linear form \(\xi\) on \(V\) put
\[
 x_\xi=\frac1N\sum_{u\in V} f(u)\exp(2\pi\mathrm i\,\xi(u)/5),
 \qquad y_\xi=x_{2\xi}.
\]
These are real since \(S=-S\). We use \(x,y\) as shorthand within sums over \(\xi\). The zero form gives \(x=y=p\). Orthogonality gives
\[
 \sum_\xi x^2=p,\qquad \sum_\xi x^3=0. \tag{1}
\]
Indeed the sum of all characters at a vector is \(N\) if it is zero and vanishes otherwise, by the geometric series in one nonzero coordinate. The first sum counts opposite pairs and the second counts triples summing to zero.

For a nonzero \(\xi\), let \(a,b,c\) be the relative densities of \(S\) in the fibers of \(\xi\) with values \(0,\pm1,\pm2\), respectively. Opposite fibers have equal density. With \(g=(\sqrt5-1)/2\), \(h=(\sqrt5+1)/2\), Fourier inversion on the five fibers gives
\[
 5p=a+2b+2c,\qquad 5x=a+g b-h c,
\]
\[
 a=p+2x+2y,\quad b=p+g x-h y,\quad c=p-h x+g y .
\]

If \(a>0\), we may choose the direction of our affine lines in \(S\cap\ker\xi\), giving \(a,b,c\le2/5\). Then \(x\le 2h/25<13/100\), and also \(x\ge-2h/25\). If \(a=0\), then \(x\le g p/2<13/100\). In particular, for every nonzero form,
\[
 x\le s=13/100. \tag{2}
\]

## A cut for each form

Order the fibers cyclically in steps of two, so that consecutive fibers correspond to differences \(\pm2\). Give them signs \(+,+,-,+,-\), and replace the signs in the first fiber by independent fair signs. This fiber sees one of each sign at distance one and one of each at distance two in the cyclic order. Its external contribution therefore stays the same in expectation. Among the five consecutive pairs one was uncut, and among the five distance-two pairs three were uncut. Within the randomized fiber half the edges remain uncut in expectation. Thus
\[
 \begin{aligned}
 m&\le (9a+12b+4c)/50\\
  &=p/2+\left(\frac15+\frac{2\sqrt5}{25}\right)x
           +\left(\frac15-\frac{2\sqrt5}{25}\right)y.
 \end{aligned}
\]
Applying the same argument to \(2\xi\) interchanges \(x,y\). The convex combinations of the two bounds include
\[
 m\le p/2+\frac{2}{185}(35x+2y), \tag{3}
\]
since \(1/5<14/37<1/5+2\sqrt5/25\).

Assume \(m\ge 2/25\). The fair random cut implies \(p\ge4/25\). By (3),
\[
 35x+2y+d\ge0,\qquad d=185p/4-37/5 .
\]
Multiply by \(x^2(s-x)\), nonnegative for every nonzero form by (2). Sum over the nonzero forms, insert the term at zero explicitly, and use (1). This gives
\[
 35\sum_\xi x^4+2\sum_\xi x^3y-2s\sum_\xi x^2 y
 \ \le\ s d p-(37p+d)(s-p)p^2. \tag{4}
\]

## A lower bound from three dimensions

We claim the strict reverse of (4) for \(4/25\le p\le61/200\). The key finite inequality, valid for every \(p\) in this family, is
\[
 35\sum_\xi x^4+2\sum_\xi x^3 y-\frac{13}{50}\sum_\xi x^2y
 > -\frac{2}{125}+\frac{29p}{50}-\frac{99p^2}{10}+\frac{93p^3}{2}. \tag{5}
\]

Take a uniformly random linear map \(L:\mathbb F_5^3\to V\), allowing noninjective maps. The set \(T=L^{-1}(S)\) is symmetric, avoids zero and is sum-free. Independently choose an ordered basis \(u,v,w\) of \(\mathbb F_5^3\). Conditional on this basis, the images \(Lu,Lv,Lw\) are independent uniform vectors in \(V\).

For a fixed \(T\) count the following events among the \(D=124\cdot120\cdot100=1,488,000\) bases.

- \(B_i\) counts bases whose first \(i\) vectors belong to \(T\), for \(i=1,2,3\).
- \(R\) counts bases with \(u,v,2(u+v)\in T\).
- \(E\) counts bases with \(u,v,w,u+v+w\in T\).
- \(F\) counts bases with \(u,v,w,2(u+v+w)\in T\).

The [checker](verify.cpp) verifies that over all allowed \(T\), the minimum of
\[
 17500 E+1000 F-130 R+8D-290 B_1+4950 B_2-23250 B_3 \tag{6}
\]
is **276,000**. Divide by \(500D\) and take expectations. The expectations of \(B_i/D\) are \(p^i\). Character orthogonality gives
\[
 \mathbb E(E/D)=\sum_\xi x^4,\quad
 \mathbb E(F/D)=\sum_\xi x^3y,\quad
 \mathbb E(R/D)=\sum_\xi x^2y .
\]
For instance the middle sum counts solutions in \(S\) to \(a+b+c+2e=0\), divided by \(N^3\). In \(\mathbb F_5\), \(-1/2=2\), so the fourth vector is \(2(a+b+c)\). The same identity gives the last probability. This proves (5).

The difference between the right sides of (5) and (4), multiplied by 2000, is
\[
 W(p)=-166500p^4+129445p^3-33749p^2+3084p-32 .
\]
It is positive on \([32/200,61/200]\). For a short exact check, substitute \(p=(u+vt)/(200(1+t))\) and multiply by \(200^4(1+t)^4\). For \((u,v)=(32,44)\) the coefficients in increasing degree are
\[
 29687808000,\ 70536192000,\ 49668480000,\ 14388672000,\ 2116032000 .
\]
For \((u,v)=(44,61)\) they are
\[
 2116032000,\ 71024000,\ 26047516000,\ 43568193000,\ 1569422500 .
\]
All are positive, covering both closed intervals by \(0\le t\le\infty\). This contradicts (4) in the asserted range.

## The dense range and equality

Suppose \(p>61/200\). By (1) the \(x^2\)-weighted average of \(x\) over nonzero forms is \(-p^2/(1-p)<-13/100\). Choose a form with \(x<-13/100\). The two-sided estimate when \(a>0\) forces \(a=0\), and \(c>0\) follows from \(x<0\).

If \(b>0\), choose a point of \(S\) in fiber \(-1\). The involution taking a point in fiber \(2\) to its difference from this chosen point, namely \(u\mapsto z-u\) with \(\xi(z)=-1\), maps fiber \(2\) onto itself. It sends its intersection with \(S\) into the complement by sum-freeness. Thus \(c\le1/2\), and
\[
 -x=\frac{\sqrt5}{5}c-\frac g2p
 \le\frac{\sqrt5}{10}-\frac{61g}{400}<\frac{13}{100},
\]
a contradiction. Therefore \(S\) lies in the two fibers \(\pm2\). The graph is contained in a five-cycle blow-up on equal parts. Alternating the signs of the parts leaves just one consecutive pair uncut, so \(m\le p/5\le2/25\). Under our assumption \(m\ge2/25\), this forces \(p=2/5\) and both fibers are full. Conversely such graphs attain equality by [merging twins](../reductions.md). \(\square\)

## Verifying the finite inequality

From this directory run the following commands with a standard C++17 compiler.

```sh
c++ -std=c++17 -O3 verify.cpp -o /tmp/check-erdos23-f5
/tmp/check-erdos23-f5
```

The checker uses only integer operations and no certificate file or solver. It starts with the empty set, adds each possible opposite pair, and tests every sum for membership in the enlarged set. Deleting any opposite pair from an allowed set produces another allowed set. Induction therefore includes every allowed set up to changes of basis.

To reduce repetition, `representative` expresses each candidate in selected bases using Cramer's rule. Each basis is invertible and preserves (6). Omitting some bases from this reduction could only leave more sets to check. The program obtains 4,833 representatives across all sizes, including the empty set. It counts ordered pairs with a factor of 100 for the possible remaining basis vector and tests independence of triples by their determinants.

