# A spectral cut leaving at most one twenty-seventh of the squared order

**Theorem.** Let \(G\) be a triangle-free \(d\)-regular simple graph of order \(N\). Suppose its adjacency matrix has a least eigenvector with all coordinates in \(\{-1,1\}\). The signs of this vector give a maximum cut and
\[
 D_2(G)\le \frac{N^2}{27}.
\]
In particular this proves Erdős 23 for every triangle-free Cayley graph on a finite product of cyclic groups of orders two and four.

The assumption means that the spectral upper bound on the maximum cut is attained. Regularity alone does not imply it. For example, the five-cycle has odd order, so no sign vector is orthogonal to the constant vector.

## The two sides

The empty graph is immediate. Otherwise the least eigenvalue \(\lambda\) is negative, since the adjacency matrix has trace zero and positive eigenvalue \(d\). The given sign vector is orthogonal to the constant vector, so the two parts each have size \(m=N/2\). For each vertex its degree on its own side minus its degree on the other side is \(\lambda\). The two degrees are therefore constant. Let
\[
 a=\frac{d+\lambda}{N},\qquad b=\frac{d-\lambda}{N},\qquad r=b-a.
\]
These are the internal and crossing degrees divided by \(m\), followed by their difference. The cut leaves \(N^2a/4\) edges uncut. It is optimal because its sign vector minimizes the adjacency quadratic form on the sphere of radius \(\sqrt N\), which contains every sign vector.

We prove the stronger inequality
\[
 a\le b(1-b)^2. \tag{1}
\]
Assume \(a>0\), since otherwise (1) is immediate. Then \(b>a\). Two adjacent vertices on one side have disjoint sets of neighbors on the other, so \(b\le1/2\).

Divide the adjacency matrix by \(m\) and write it as
\[
 M=\begin{pmatrix} A&B\\ B^{\mathsf T}&C \end{pmatrix}.
\]
The symmetric matrices \(A,C\) have row sum \(a\). The row and column sums of \(B\) equal \(b\). We have \(M+rI\succeq0\), since \(\lambda/m=-r\).

## A trace bound

Choose orthonormal left and right singular bases \(u_i,v_i\) of \(B\), with \(Bv_i=s_i u_i\) and \(B^{\mathsf T}u_i=s_i v_i\). Take \(u_0=v_0=\mathbf1/\sqrt m\) and \(s_0=b\). Define
\[
 h_i=-\frac{u_i^{\mathsf T}Au_i+v_i^{\mathsf T}Cv_i}{2}.
\]
Testing \(M+rI\) on \((u_i,-v_i)\) gives
\[
 s_i\le r-h_i. \tag{2}
\]
The squared entries of \(B\) sum to \(b\), so \(\sum_{i>0}s_i^2=b(1-b)\). Also
\[
 \operatorname{tr}(ABB^{\mathsf T})=\operatorname{tr}(CB^{\mathsf T}B)=0
\]
because each product counts triangles meeting both sides. Since \(h_0=-a\), the two identities give
\[
 \sum_{i>0}h_i s_i^2=ab^2. \tag{3}
\]

Put \(t_+=\max(t,0)\). The function \(\phi(t)=(a+t)t_+^2\) is convex. All eigenvalues of \(A,C\) belong to \([-a,a]\) by their absolute row sums. For any unit vector \(u\), Jensen's inequality applied in an eigenbasis of \(A\) gives
\[
 \phi(-u^{\mathsf T}Au)
 \le u^{\mathsf T}\phi(-A)u
 \le u^{\mathsf T}(aI-A)A^2u.
\]
The second inequality holds on each eigenvalue \(x\) because \((a-x)(-x)_+^2\le(a-x)x^2\). The analogous statement holds for \(C\). Applying convexity also to the two terms defining \(h_i\), then summing over the bases, gives
\[
 \sum_i\phi(h_i)
 \le \tfrac12\operatorname{tr}\big((aI-A)A^2+(aI-C)C^2\big)=a^2. \tag{4}
\]
Here \(\operatorname{tr} A^2=\operatorname{tr} C^2=a\) by counting internal edges and \(\operatorname{tr} A^3=\operatorname{tr} C^3=0\) by triangle-freeness.

## Combining the bounds

On \(t<r\) the function \(\psi(t)=\phi(t)/(r-t)^2\) is convex. For \(0\le t<r\) it is the product of nonnegative, nondecreasing convex functions. It is zero on the negative half-line and has derivative zero at zero.

Use only indices \(i>0\) with \(s_i>0\). By (2), all their \(h_i\) are strictly below \(r\). With weights proportional to \(s_i^2\), their mean by (3) is
\[
 u=\frac{ab}{1-b}<r.
\]
Equations (2) and (4), followed by Jensen's inequality, imply
\[
 a^2\ge\sum_i\phi(h_i)
 \ge\sum_{\substack{i>0\\s_i>0}}s_i^2\psi(h_i)
 \ge b(1-b)\psi(u)
 =\frac{a^3 b^3}{(b(1-b)-a)^2}.
\]
The denominator before squaring is positive because \(u<r\). Thus
\[
 0\le b(1-b)-a-\sqrt{ab^3}
    =\big(\sqrt b(1-b)-\sqrt a\big)\big(\sqrt b+\sqrt a\big).
\]
This proves (1). The maximum of \(b(1-b)^2\) for \(0\le b\le1\) is \(4/27\), attained at \(b=1/3\). Consequently \(D_2(G)=N^2a/4\le N^2/27\). \(\square\)

## Cubelike graphs

Let the vertices be the binary vectors in \(\mathbb F_2^k\), with \(x\) joined to \(x+s\) for each \(s\) in a fixed set \(S\) of nonzero vectors. The graph is triangle-free precisely when no sum of two elements of \(S\) belongs to \(S\). The functions
\[
 \chi_t(x)=(-1)^{t\cdot x},\qquad t\in\mathbb F_2^k,
\]
are an orthogonal basis. For \(t\ne u\), pair each \(x\) with \(x+e_i\) at a coordinate where \(t_i\ne u_i\) to see cancellation in the inner product. Each function is a sign eigenvector with eigenvalue \(\sum_{s\in S}\chi_t(s)\). Choosing the smallest such sum supplies exactly the vector required by the theorem. In particular the two classes of an optimal cut can be obtained from one linear equation over \(\mathbb F_2\).

## Adding factors of order four

For a product \(\mathbb F_2^k\times(\mathbb Z/4\mathbb Z)^\ell\), the analogous functions are
\[
 \chi_{t,u}(x,y)=(-1)^{t\cdot x}\,\mathrm i^{u\cdot y}.
\]
They again form an orthogonal basis over the complex numbers. The inner product of two distinct functions factors into coordinate sums, at least one of which is a sum of all powers from zero to one or zero to three of a nontrivial root of unity of the corresponding order.

For an undirected Cayley graph the connection set satisfies \(S=-S\), so the eigenvalue \(\sum_{s\in S}\chi_{t,u}(s)\) is real. Choose a character realizing the least eigenvalue. The sum of its real and imaginary parts is a real eigenvector for the same eigenvalue. At every vertex the character takes one of \(1,\mathrm i,-1,-\mathrm i\), making this sum a sign as required.
