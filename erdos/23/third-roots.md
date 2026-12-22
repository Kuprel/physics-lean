# Least eigenvectors with three phases

**Theorem.** Let \(G\) be a regular triangle-free graph with \(N\) vertices. Suppose a least adjacency eigenvector has all its entries in \(\{1,\omega,\omega^2\}\), where \(\omega=\exp(2\pi\mathrm i/3)\). Then
\[
 D_2(G)\le \frac{3N^2}{80}<\frac{N^2}{25}.
\]
The proof allows edges within each phase class. It requires no group action on the graph.

The main step is a trace inequality for three positive semidefinite matrices. A shorter [Fourier proof](mod-six.md#order-three) works in the special case of an abelian Cayley graph with a least character of order three.

## A matrix inequality

For real symmetric positive semidefinite matrices \(P_1,P_2,P_3\) of the same size,
\[
 F=\sum_{i\ne j}\operatorname{tr}(P_i^2P_j)
     +12\operatorname{tr}(P_1P_2P_3)\ge0. \tag{1}
\]
The coefficient 12 is sharp. Take \(P_i\) to be the three rank-one orthogonal projections onto lines through unit vectors in the plane with pairwise inner products \(-1/2\). The first sum equals \(6/4\) and the triple trace equals \(-1/8\).

**Proof.** Write \(P=P_1,Q=P_2,R=P_3\) and set \(S=P+Q,\ D=P-Q\). By continuity assume \(S\) is positive definite. Expanding and using invariance of trace under cyclic permutations and transpose gives
\[
 4F=\operatorname{tr}\big(S^3+4SR^2+14S^2R-(S+10R)D^2\big).
 \tag{2}
\]
For fixed \(S,R\) this is concave in the symmetric matrix \(D\), since
\(\operatorname{tr}((S+10R)D^2)\) is a squared Frobenius norm. The constraints on \(D\) are exactly \(-S\preceq D\preceq S\). Consequently it suffices to prove (2) is nonnegative when
\[
 D=S^{1/2}J S^{1/2},\qquad J=J^{\mathsf T},\quad J^2=I.
\]
Indeed the eigenvalues of \(S^{-1/2}DS^{-1/2}\) lie in \([-1,1]\). In an orthonormal eigenbasis replace each eigenvalue by a random sign with that mean. This writes \(D\) as a convex combination of the displayed matrices.

Put
\[
 T=JSJ,\quad Y=T-S,\quad Z=T+S,\quad X=S^{1/2}RS^{1/2}.
\]
Conjugation by \(J\) interchanges \(S,T\), so \(\operatorname{tr}(ST^2)=\operatorname{tr}(S^2T)\). Hence
\[
 B=\operatorname{tr}(SY^2)=\operatorname{tr}(S^3-S^2T)\ge0 .
\]
Substitution into (2) gives
\[
 4F=B+4\operatorname{tr}(S^{-1}X^2)
           -2\operatorname{tr}((5T-7S)X). \tag{3}
\]

Let \(L\) be the unique symmetric solution of
\[
 ZL+LZ=2Y^2.
\]
For positive definite \(Z\) the equation \(ZM+MZ=K\) has a unique solution, as is seen by diagonalizing \(Z\). It is
\(\int_0^\infty e^{-uZ}K e^{-uZ}\,du\), by differentiation. Thus \(K\succeq0\) implies \(M\succeq0\). Apply this to
\[
 Z(L-Y+Z/4)+(L-Y+Z/4)Z=2(Y-Z/2)^2\succeq0.
\]
It follows that \(H=Y+2L\) satisfies \(2H\succeq 6Y-Z=5T-7S\).

We also have
\[
 \operatorname{tr}(SH^2)=B. \tag{4}
\]
To verify this, conjugation by \(J\) fixes \(Z,L\) and negates \(Y\). Here invariance of \(L\) follows from uniqueness. In particular terms with an odd number of factors \(Y\) among products of \(Z,L,Y\) have trace zero. Substituting \(S=(Z-Y)/2\) gives
\[
 \operatorname{tr}(SH^2)-B
 =-2\operatorname{tr}(Y^2 L)+2\operatorname{tr}(ZL^2)=0,
\]
where the last equality follows by multiplying the equation for \(L\) by \(L\) and taking traces.

Finally \(X\succeq0\). Write \(h^2=\operatorname{tr}(S^{-1}X^2)\) with \(h\ge0\). Using (4) and Frobenius Cauchy-Schwarz on \(HS^{1/2}\) and \(XS^{-1/2}\),
\[
 \operatorname{tr}((5T-7S)X)\le2\operatorname{tr}(HX)\le2h\sqrt B.
\]
Thus (3) is at least \((2h-\sqrt B)^2\), proving (1). \(\square\)

**Block formulation.** Suppose a positive semidefinite matrix is partitioned into three diagonal blocks. Let \(D\) retain only these blocks and \(O\) retain the off-diagonal blocks. Then
\[
 \operatorname{tr}(DO^2)+2\operatorname{tr}(O^3)\ge0. \tag{5}
\]
Indeed write the block in position \(i,j\) as \(X_i^{\mathsf T}X_j\) using a Gram factorization. With \(P_i=X_iX_i^{\mathsf T}\), the first trace in (5) is \(\sum_{i\ne j}\operatorname{tr}(P_i^2P_j)\). The second trace before multiplication by two is \(6\operatorname{tr}(P_1P_2P_3)\).

## Applying the inequality to a graph

The empty graph is immediate. Otherwise let \(M\) be the adjacency matrix divided by \(N\), put \(p=d/N\) for the common degree \(d\), and let \(-t<0\) be the least eigenvalue of \(M\). Orthogonality to the constant vector implies the three phase classes have the same size, since the counts satisfy \(n_0+\omega n_1+\omega^2n_2=0\).

At any vertex divide the eigenvector equation by its own phase. The imaginary part says that the numbers of neighbors in the other two classes are equal. The real part and regularity now show that every vertex has \(aN/3\) neighbors in its own class and \(bN/3\) in each of the others, where
\[
 a=p-2t,\qquad b=p+t .
\]

Apply the block notation to \(M+tI=D+O\succeq0\), with the phase classes as blocks. By triangle-freeness,
\[
 \operatorname{tr}O^3=\operatorname{tr}((D-tI)O^2)=0,\qquad
 \operatorname{tr}O^2=2b/3.
\]
The last identity counts the ordered edges between classes.

Both \(D,O\) preserve the subspace of vectors constant on each class and its orthogonal complement. On the three-dimensional subspace, \(D\) is \((t+a/3)I=(b/3)I\), and \(O\) has eigenvalues \(2b/3,-b/3,-b/3\). Thus this subspace contributes \(2b^3/9\) to each of \(\operatorname{tr}(DO^2)\) and \(\operatorname{tr}(O^3)\). Apply (5) on the orthogonal complement, which is the direct sum of the three within-class zero-sum spaces. Subtracting the above contributions gives
\[
 0\le\frac{2tb}{3}-\frac{2b^3}{9}-2\cdot\frac{2b^3}{9},
 \qquad\text{so}\qquad t\ge b^2.
\]

Give the first two classes opposite constant signs. Assign independent fair signs to the vertices of the last class. The first two classes retain all their internal edges, and the last retains half in expectation. Of the three pairs of classes one is completely cut and each other pair retains half in expectation. Accordingly
\[
 \frac{2D_2(G)}{N^2}\le
 \frac{5a+4b}{18}=\frac b2-\frac{5t}{6}
 \le\frac3{40}-\frac56\left(b-\frac3{10}\right)^2
 \le\frac3{40}.
\]
This proves the theorem. \(\square\)
