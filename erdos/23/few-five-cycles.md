# Bounding the cut cost by the number of pentagons

Let \(G\) be a triangle-free graph of order \(n>0\) with \(e\) edges. Let \(C_5\) count unoriented cycles of length five, and put
\[
 p=\frac{2e}{n^2},\qquad q=\frac{10 C_5}{n^5},\qquad
 V=\frac1n\sum_x\left(\frac{d(x)}n-p\right)^2 .
\]
For the smallest possible number \(D\) of uncut edges,
\[
 \frac{2D}{n^2}
 \ \le\ \frac p2-p^2-V+\frac38\big(4(1-p)^2q\big)^{1/3}. \tag{1}
\]
In particular, graphs without pentagons satisfy \(D\le n^2/32\). More generally **Erdős 23 holds whenever \(C_5\le n^5/224000\)**. The bound depends on no regularity or minimum-degree assumption.

## A two-step neighborhood cut

Choose a uniformly random vertex \(v\), and put its whole neighborhood on the negative side. Write \(A\) for the adjacency matrix and
\[
 c_{vx}=\frac{|N(v)\cap N(x)|}{n}.
\]
Fix a positive real number \(t\). Independently put each \(x\notin N(v)\) on the positive side with probability \((1+f_{vx})/2\), where \(f_{vx}=\min(1,c_{vx}/t)\). Thus vertices with many two-step walks to \(v\) are assigned opposite its neighbors. In the absence of pentagons all endpoints of these walks form an independent set, and one can simply put all of them on the positive side.

Triangle-freeness gives \(c_{vx}=f_{vx}=0\) for \(x\in N(v)\), and \(N(v)\) is independent. Conditional on \(v\), the expected contribution above the fair-coin baseline to the uncut probability of an edge from \(N(v)\) to \(x\) is \(-f_{vx}/2\). On an edge \(xy\) outside \(N(v)\) it is \(f_{vx} f_{vy}/2\). Consequently, writing expectations over independent uniform vertices,
\[
 \frac{2D}{n^2}\le \frac p2-\mathbb E_{v,x} c_{vx} f_{vx}
      +\frac12\mathbb E_{v,x,y} A_{xy} f_{vx} f_{vy}.
\]
The middle term uses both orientations of each edge incident to \(N(v)\).

Counting two-step walks at their middle vertices gives
\(\mathbb E c_{vx}=p^2+V\). Also \(c_{vx}(1-f_{vx})\le t/4\), by maximizing \(c-c^2/t\) for \(0\le c\le t\), and the loss vanishes when \(vx\) is an edge. Finally
\[
 \mathbb E A_{xy} f_{vx}f_{vy}
 \le \frac{\mathbb E A_{xy}c_{vx}c_{vy}}{t^2}
 =\frac{q}{t^2}.
\]
The numerator counts closed walks of length five, normalized by \(n^5\). A repeated vertex would yield a shorter odd closed walk, impossible in a simple triangle-free graph. Each pentagon is counted ten times.

We obtain, for every \(t>0\),
\[
 \frac{2D}{n^2}\le \frac p2-p^2-V+\frac{(1-p)t}{4}+\frac{q}{2t^2}. \tag{2}
\]
For \(q>0\) choose \(t=(4q/(1-p))^{1/3}\), and for \(q=0\) take the limit as \(t\) decreases to zero. This gives (1). When \(q=0\), \(p/2-p^2\le 1/16\) gives the stated bound.

## A uniform threshold

For a simple rational check, use \(t=1/16\) in (2). Completing the square gives
\[
 \frac{2D}{n^2}
 \le \frac{2}{25}
     -\left(p-\frac{31}{128}\right)^2 - V
     +128\left(q-\frac{2343}{52428800}\right).
\]
If \(C_5\le n^5/224000\), then \(q\le1/22400<2343/52428800\), proving the assertion. \(\square\)

