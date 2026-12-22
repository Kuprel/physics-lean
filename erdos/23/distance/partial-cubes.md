# Squared distances for partial cubes

**Theorem.** Let \(B\) and \(M\) be the crossing and uncut graphs of a maximum cut in a simple triangle-free graph of order \(n\). Suppose each connected component of \(B\) is a partial cube, meaning its vertices can be labelled by distinct binary strings so that graph distance equals Hamming distance. Then
\[
 \sum_{uv\in M}(d_B(u,v)+1)^2\le n^2 .
\]
In particular \(|M|\le n^2/25\). The hypothesis allows distinct distances on different uncut edges.

By [cut domination](README.md), every edge of \(M\) lies in a component of \(B\), and each of its distances is even and at least four. It suffices to prove the inequality within one component and sum. So take \(B\) connected. Discard constant coordinates from its isometric embedding. Write \(q\) for the remaining dimension, and suppose \(M\ne\varnothing\), so \(q\ge4\).

## A bound from the coordinate cuts

Identify the strings with subsets of \(\{1,\ldots,q\}\). Count the edges of \(B\) that change coordinate \(i\). This count is positive by connectivity. It bounds the number of edges of \(M\) that change coordinate \(i\), by flipping the coordinate cut.

Compress the vertex family in each coordinate until it is closed under taking subsets. In direction \(i\), replace a set containing \(i\) by the set with \(i\) removed whenever that set is absent. This preserves the count of pairs differing only at \(i\). It cannot decrease the count in any direction \(j\ne i\). Indeed, in each square of directions \(i,j\) the matching between the two \(i\)-fibres has size at most the smaller fibre size, attained after compression. Each nontrivial compression decreases the total size of the sets. We only use this operation for counting.

Let \(e_i\) be the final count in direction \(i\), ordered so \(e_1\ge\cdots\ge e_q\ge1\). In the compressed family \(\mathcal F\) it is the number of sets containing \(i\). For the original uncut edges let \(T_i\) be those whose endpoints differ at \(i\). Thus \(|T_i|\le e_i\). Expanding the squared distances and using \(|T_i\cap T_j|\le\min(e_i,e_j)\) gives
\[
 \Gamma \le |M|+\sum_{i=1}^q (2i+1)e_i.
\]
To bound the constant term, the \(T_i\) cover \(M\), but such a cover alone need not give \(|M|\le e_1\). We use the following convexity argument instead.

Arrange the distances \(d_j\) in decreasing order and put \(h_j=\#\{i:e_i\ge j\}\), padding both lists with zeros. For every \(s\),
\[
 \sum_{j=1}^s d_j\le\sum_i\min(s,e_i)=\sum_{j=1}^s h_j .
\]
Indeed any \(s\) edges use coordinate \(i\) at most \(\min(s,e_i)\) times. Hence for \(t\ge0\), \(\sum_j(d_j-t)_+\le\sum_j(h_j-t)_+\), by maximizing the prefix sum minus \(st\) over \(s\). The function \(F(0)=0,\ F(a)=(a+1)^2\) for positive integers \(a\) has nonnegative increasing successive differences \(4,5,7,9,\ldots\). It is a nonnegative combination of the functions \((a-t)_+\) on this finite integer range. Consequently
\[
 \Gamma\le\sum_j F(h_j)=e_1+\sum_{i=1}^q (2i+1)e_i. \tag{1}
\]

## Charging vertices to coordinates

Count each nonempty set of \(\mathcal F\) once by distributing a unit equally among its elements. For coordinate \(i\), the share is
\[
 b_i=\sum_{S\in\mathcal F:\ i\in S}\frac1{|S|},\qquad
 n=1+\sum_i b_i.
\]
It is one if \(e_i=1\) and at least \(3/2\) if \(e_i\ge2\). We will use
\[
 e_i\le 2+\frac94 z_i+\frac14 z_i^2,\qquad
 z_i=b_i-\frac32,\quad e_i\ge2. \tag{2}
\]

To prove this, consider the family \(\mathcal D\) obtained by removing \(i\) from the sets containing it. It is closed under subsets and has size \(m=e_i\). For \(0<x<1\) put \(\alpha=\log_2(1+x)\). Then
\[
 \sum_{S\in\mathcal D}x^{|S|}\ge m^\alpha .
\]
Induct on the ground set, splitting into sections of sizes \(a\ge c\) at one coordinate. The induction step is \(a^\alpha+x c^\alpha\ge(a+c)^\alpha\), since for \(c>0\) the difference \((u+1)^\alpha-u^\alpha\) decreases for \(u=a/c\ge1\) and is \(x\) at one. The empty family and the family consisting of the empty set give the starting cases. Integration from zero to one yields
\[
 b_i\ge g(m):=\frac{2m-1}{1+\log_2 m}.
\]
The integral formula shows \(g\) is increasing. For \(z\ge0\) let \(m_0=2+9z/4+z^2/4\). Then \(g(m_0)\ge3/2+z\). In detail, the equivalent log estimate is
\[
 \log(1+9z/8+z^2/8)
 \le(\log 2)\frac{5z/2+z^2/2}{3/2+z}.
\]
Replace \(\log 2\) on the right by the smaller \(69/100\), justified by the first two terms of \(2\sum_{j\ge0}(1/3)^{2j+1}/(2j+1)\). The difference of right and left vanishes at zero and has derivative
\[
 \frac{138z^4+856z^3-135z^2+27z+180}
 {100(z+1)(z+8)(2z+3)^2}>0 .
\]
For \(z\le1\) the constant covers the negative term, and for \(z\ge1\) the cubic does. Now \(g(e_i)\le b_i=3/2+z_i\le g(m_0)\), proving (2).

## Combining the counts

Write \(r=\#\{i:e_i\ge2\}\). When \(r=0\), (1) gives \((q+1)^2=n^2\) as an upper bound. Otherwise in (2) replace each \(z_i\) by the smallest nonnegative number for which (2) holds. These new numbers are nonincreasing with \(i\). Put \(Z=\sum_{i=1}^r z_i\) and \(L=q+1+r/2\), so \(n\ge L+Z\).

Set \(a_1=4,\ a_i=2i+1\) for \(i\ge2\). Then \(\sum_{i\le s}a_i=(s+1)^2\). The \(a_i\) are increasing, so \(\sum_{i\le r}a_i z_i\le (r+1)^2 Z/r\) by opposite ordering. Also \(a_i/4\le 2i-1\) and \(Z^2\ge\sum_{i\le r}(2i-1)z_i^2\), by expanding the cross terms and using the ordering. From (1) and (2),
\[
 \Gamma \le (q+1)^2+(r+1)^2+\frac{9(r+1)^2}{4r}Z+Z^2.
\]
This is at most \((L+Z)^2\) whenever
\[
 r(q+1)+r^2/4\ge (r+1)^2,\qquad
 2q+2+r\ge 9(r+1)^2/(4r).
\]
For \(r=1,2,3\) use \(q\ge4\), and for \(r=4\) use \(q\ge5\). For \(r\ge5\) both follow by substituting \(q=r\) and expanding.

It remains to handle \(q=r=4\). Each edge of \(M\) has antipodal labels, so \(|M|\le e_4\). We have \(n\ge7\). If \(|M|\ge3\), the original shares \(b_i\) are at least two, since each section of size at least three contains the empty set and two singletons. Use \(z=\min_i b_i-3/2\ge1/2\) in (2) at a minimizing coordinate. Then
\[
 n^2-25|M|\ge (7+4z)^2-25(2+9z/4+z^2/4)
 =39z^2/4-z/4-1>0.
\]
If \(|M|\le2\), only \(n=7,\ |M|=2\) could fail. But two distinct antipodal pairs in an isometric four-cube subgraph require at least eight vertices. Write one pair as \(\varnothing,[4]\) by toggling coordinates, and the other as \(S,[4]\setminus S\). Concatenate shortest paths from \(\varnothing\) to \([4]\) through each of these two nonempty proper sets. Each path is an increasing chain of length four. The chains intersect only at their endpoints, since a common intermediate set would have to be comparable by inclusion with both complementary sets. This proves the last case. \(\square\)

