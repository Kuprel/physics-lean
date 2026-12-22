# When five classes cover almost all the weight

Give a finite triangle-free graph vertex weights \(w_v>0\) summing to one. The weight of an edge \(uv\) is \(w_u w_v\). Let \(D\) be the smallest total weight of **unordered** edges left uncut.

**Lemma.** Suppose there are disjoint vertex sets \(A_0,\ldots,A_4\) with at least \(199/200\) of the total weight between them. Suppose that every edge within their union joins two consecutive sets, with indices taken modulo five. Then
\[
 D\le 1/25.
\]
Equality requires a complete blow-up of the five-cycle with each class of weight \(1/5\).

The lemma places no restriction on the chromatic number of the full graph. Edges may be missing between consecutive sets, and the vertices outside the five sets can have arbitrary neighbors consistent with triangle-freeness.

## Initial cuts and class weights

Assume \(D\ge 1/25\). Denote the weights of the sets by \(a_i\), and write \(R\) for the remaining vertices and \(r=w(R)\le1/200\). Put
\[
 x_i=\sqrt{a_i a_{i+1}},\qquad
 m_i=a_i a_{i+1}-e(A_i,A_{i+1}),\qquad M=\sum_i m_i ,
\]
where \(e(U,V)\) is the weight of edges between disjoint sets. Thus \(M\) is the total missing weight between consecutive sets.

For each \(i\), give the five sets signs alternating around the cycle except at \(i,i+1\), which receive the same sign. Assign independent fair signs to \(R\). The total weight of edges touching \(R\) is at most \(r\), so
\[
 1/25\le x_i^2-m_i+r/2 .
\]
Consequently \(x_i>\ell=193/1000\). The arithmetic-geometric mean inequality gives \(\sum_i x_i\le 1-r\), and
\[
 a_i=\frac{x_i x_{i+2} x_{i+4}}{x_{i+1} x_{i+3}}
 \le\frac{(1-2\ell)^3}{27\ell^2}<\frac{6}{25}.
\]
Set \(\theta=3/25\), so each class weighs less than \(2\theta\).

## Assigning more vertices to classes

For \(v\in R\) let \(b_j=w(N(v)\cap A_j)\). Triangle-freeness implies
\[
 b_j b_{j+1}\le m_j. \tag{1}
\]
In fact all pairs in this product are missing edges.

Whenever \(b_{j-1},b_{j+1}>\theta\), assign \(v\) to class \(j\), breaking any ties arbitrarily. Use the original sets \(A_i\) for all these decisions. Write \(Z\) for the unassigned vertices and \(z=w(Z)\).

Two newly assigned vertices in equal or nonconsecutive classes must share a neighbor. Their two specified pairs of original classes have a class in common, and each is adjacent to more than \(\theta\) of its weight, while the entire class weighs less than \(2\theta\). Thus such vertices cannot be adjacent.

For a vertex assigned to \(j\), every index outside \(\{j-1,j+1\}\) is consecutive to at least one of these two indices. Use (1) with one such index for each of the three outside indices. The three missing-edge terms used are distinct, so the total weight of this vertex's neighbors in the three outside classes is at most \(M/\theta\). Thus all edges of the enlarged classes that violate the consecutive-class rule have total weight at most \(rM/\theta\).

## The remaining vertices

Use the same five sign patterns on the enlarged classes. For \(v\in Z\), choose \(k\) maximizing \(b_k\) and give \(v\) the opposite sign to class \(k\) in each pattern.

The signs of consecutive classes differ in four patterns. Those of classes at distance two differ in two patterns. Hence the total over the five cuts of the uncut neighbor weight of \(v\) in the original classes is
\[
 4(b_{k-1}+b_{k+1})+2(b_{k-2}+b_{k+2}).
\]
Both \(b_{k-2}\) and \(b_{k+2}\) are at most \(\theta\). Otherwise one of them and \(b_k\) would have allowed an assignment. Also, from (1) and the maximality of \(b_k\),
\[
 b_{k-1}^2+b_{k+1}^2+\min(b_{k-2},b_{k+2})^2\le M .
\]
Indeed the first two squares are bounded by the products with \(b_k\), and the last square by the product \(b_{k-2}b_{k+2}\) of consecutive entries. Cauchy-Schwarz with coefficients \(4,4,2\) bounds the five-cut total by \(2\theta+6\sqrt M\).

## Combining the five cuts

Let \(a'_i\) be the enlarged class weights and \(y_i=\sqrt{a'_i a'_{i+1}}\). Then
\[
 \ell\le y_i\le L=1-4\ell,\qquad \sum_i y_i\le1-z .
\]
For cut \(i\), the uncut edges between consecutive classes have weight at most \(y_i^2-m_i\), since the original missing edges are still missing. Write \(\sigma_i\ge0\) for the remaining uncut weight. The bounds above, together with the crude bound \(zr\) for edges between \(Z\) and \(R\) including those internal to \(Z\), give
\[
 \sum_i \sigma_i \le 5rM/\theta+z(2\theta+6\sqrt M+5r). \tag{2}
\]
Since \(1/25\le y_i^2-m_i+\sigma_i\), completing the square gives
\[
 \frac15\le y_i+\frac{\sigma_i-m_i}{2y_i}.
\]
Summing, using the bounds on \(y_i\), and applying (2) yields
\[
 (2\ell-2\theta-5r)z+(\ell/L-5r/\theta)M\le6z\sqrt M .
\]
For \(r\le1/200\) the two coefficients on the left are at least \(3/25\) and \(3/5\), respectively. Thus
\[
 \frac{3z}{25}+\frac{3M}{5}\le6z\sqrt M
 \le\frac{3M}{5}+15z^2.
\]
As \(z\le1/200\), this forces \(z=0\), and the preceding inequality then forces \(M=0\).

We have assigned all vertices and there are no edges violating the consecutive-class rule. Each consecutive pair must carry at least \(1/25\) edge weight, since it is the only pair left uncut by one of the five patterns. Hence \(y_i\ge1/5\) for every \(i\), and equality holds throughout \(\sum y_i\le1\). Successive class weights are equal, and every possible edge between consecutive classes is present. This proves the lemma. \(\square\)

## Application to a pentagon

Given any five-cycle \(v_0\ldots v_4 v_0\), a vertex has at most two neighbors on it, and if it has two they are \(v_{i-1},v_{i+1}\) for a unique \(i\). Put that vertex in \(A_i\). Vertices placed in equal or nonconsecutive classes share a cycle neighbor, so these sets meet the edge requirement of the lemma.

Consequently a graph with \(D\ge1/25\) that is not a balanced complete five-cycle blow-up must, for **every** pentagon, have more than \(1/200\) of its weight on vertices with at most one neighbor on the pentagon.

