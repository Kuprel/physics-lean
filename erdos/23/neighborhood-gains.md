# Improving a cut by moving several vertices

**Result.** Every regular triangle-free graph on 30 vertices with degree at most 8 satisfies Erdős 23. The recursion below applies more broadly, including to irregular graphs. The finite check uses only integer counts and the recursion.

## A lower bound for the gain

For any initial cut, moving a vertex \(x\) alone increases the number of crossing edges by
\[
 g_x=\#\{\text{neighbors on the same side}\}
       -\#\{\text{neighbors on the other side}\}.
\]
If \(Q\) lies on one side, moving all its vertices together gives the gain
\[
 \sum_{x\in Q} g_x-2e(Q). \tag{1}
\]
An internal edge of \(Q\) contributes twice to the sum and does not change status. If sets are moved on both sides, the gains from (1) add, with a further bonus of two for every edge between the moved sets.

Here is a recursive lower bound \(L(w)\) on the maximum of (1) that needs only the list \(w\) of positive gains on one side. In fact it works for any triangle-free graph with vertex weights given by that list. We may ignore nonpositive weights. Put \(L(\varnothing)=0\). Mark a vertex with weight \(a\), and remove its entry from the list to get \(u\). For every submultiset \(B\) of \(u\), form \(u_B\) by subtracting 2 from each selected entry and discarding nonpositive results. Then the following is a lower bound.
\[
 \min_{B\subseteq u}
 \max\left\{\sum_{b\in B} b,\quad a+L(u_B)\right\}. \tag{2}
\]
Indeed, take the actual neighbors of the marked vertex for \(B\). Those neighbors form an independent set, giving the first term. Alternatively include the marked vertex, paying two for every neighbor also selected, and use induction on the remaining list. This gives the second term. The minimum over all possible \(B\) only weakens the bound.

Define \(L(w)\) to be the maximum of (2) over all distinct choices of \(a\), the largest weight, and \(L\) of the list with a smallest entry removed. The last two bounds come from choosing one vertex or ignoring one. This proves the recursion by induction on the length of the list. The early exits in [gains.py](gains.py) omit values that cannot affect this maximum of minima.

## Applying the bound to a neighborhood

Let \(G\) be a triangle-free \(d\)-regular graph on \(n\) vertices. If the conjecture fails, every cut has at most
\[
 C=nd/2-\lfloor n^2/25\rfloor-1
\]
crossing edges. When \(d\) is even we can round \(C\) down to the nearest even integer, since every cut has size \(d|S|-2e(S)\) for one side \(S\).

Fix a vertex \(v\), let \(I=N(v)\), and put \(H=V(G)\setminus(I\cup\{v\})\). The cut with side \(I\) has \(d^2\) crossing edges, so the gain from any change is at most \(T=C-d^2\). For each \(x\in H\), let \(i_x=|N(x)\cap I|\), and write \(t_i\) for the number with \(i_x=i\). Counting vertices and edges between \(I\) and \(H\) gives
\[
 \sum_{i=0}^d t_i=n-d-1,\qquad
 \sum_{i=0}^d i\,t_i=d(d-1).
\]
Zero common neighbors and identical neighborhoods are both allowed.

Use \(z_+=\max(z,0)\). Three additional tests now follow.

1. For each \(y\in H\), move the vertices of \(N(y)\cap H\) with \(d-2i_x>0\) to the side \(I\). They are independent. Summing their gains over \(y\) gives
\[
 \sum_i (d-i)(d-2i)_+ t_i\le (n-d-1)T.
\]
2. For each \(u\in I\), first move \(u\) out of \(I\), losing \(d\) crossing edges. Among its neighbors in \(H\), each single-vertex gain rises by 2. These neighbors are independent. Move all with positive new gain, and sum over \(u\), obtaining
\[
 \sum_i i(d+2-2i)_+ t_i\le d(T+d).
\]
3. Take \(t_i\) copies of \(d-2i\) for each \(i<d/2\) to form \(w\). By (1) and (2), \(L(w)\le T\).

## Exact finite check

Run `python3 gains.py` in this directory. The checker enumerates all nonnegative integer count vectors with the specified sum and first moment by choosing the final entry in every possible way and recurring on the rest. These are the numbers remaining after each test at \(n=30\).

| Degree | All count vectors | After 1 | After 2 | After 3 |
|---:|---:|---:|---:|---:|
| 5 | 192 | 0 | 0 | 0 |
| 6 | 1,177 | 0 | 0 | 0 |
| 7 | 6,802 | 168 | 117 | 0 |
| 8 | 33,990 | 493 | 238 | 0 |

No count vector survives. Degrees at most 4 follow by independent random signs, with expected uncut count \(30d/4\le30\). This proves the result. Separately, the neighborhood cut gives \(15d-d^2\le36\) for \(d\ge12\).

The three tests by themselves leave possibilities for \(d=9,10,11\). A surviving count vector gives necessary conditions only. It does not construct a graph. The [regular case at order 30](regular30/README.md) handles these three degrees with additional constraints.
