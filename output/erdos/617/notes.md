# Erdős #617: attempt notes (2026-12-19)

**Outcome: no proof for all r.** The attempt produced a reduction to a single lemma, explained why the standard
counting routes cannot finish it, and checked the reduction at r = 3 and r = 4. It does not prove #617 for any r
that was not already proved.

**Problem.** For r ≥ 3, every r-colouring of the edges of K_{r²+1} has r+1 vertices whose edges miss a colour.
Equivalently, the edge set of K_{r²+1} cannot be split into r graphs G_1, …, G_r that all have independence number at
most r. Call such a split *balanced*.

**Notation.** F(a_1, …, a_r) is the largest N for which some r-colouring of K_N has α(G_c) ≤ a_c for every colour c.
#617 says F(r, …, r) = r² for r ≥ 3, and F(2, 2) = 5 shows that r = 2 is a real exception.

## 1. The reduction

**Lemma A.** F(r−1, r, …, r) ≤ r(r−1).

**Lemma B.** F(r−1, r−1, r, …, r) ≤ (r−1)².

Both bounds are attained when r is a prime power. Take the affine plane AG(2, r), whose r+1 parallel classes become
r colours once two classes are merged into one colour. Lemma A is attained by deleting one line, and Lemma B by
deleting two lines from different classes.

### Lemma A implies #617

1. Take a balanced colouring of K_{r²+1}. Fix a vertex v and a colour c, and let d_c(v) be the number of c-edges at v.
2. Let X_c(v) be the set of vertices joined to v by a colour other than c, so |X_c(v)| = r² − d_c(v). On X_c(v), colour
   c has independence number at most r − 1, because adding v to a c-independent set inside X_c(v) keeps it
   c-independent.
3. By Lemma A, |X_c(v)| ≤ r(r−1), so d_c(v) ≥ r. Since Σ_c d_c(v) = r², every colour class is r-regular.
4. Each class has clique number at most r, since a monochromatic K_{r+1} would miss the other colours. Take r ≥ 3 and
   apply Brooks to each component: it is r-colourable unless it is K_{r+1}, which is excluded. Odd cycles need only 3
   colours, and 3 ≤ r.
5. So χ(G_c) ≤ r, which gives α(G_c) ≥ (r²+1)/r > r. That contradicts balance.

For r = 2 this breaks exactly at Brooks's odd-cycle exception, which is the 5-cycle.

### Lemma B implies Lemma A

1. Take K_M with M = r² − r + 1 and the vector (r−1, r, …, r).
2. For c ≥ 2, the set X_c(v) has vector (r−1, r−1, r, …), so Lemma B gives d_c(v) ≥ M − 1 − (r−1)² = r − 1.
3. Hence d_1(v) ≤ (r² − r) − (r−1)² = r − 1, so the maximum degree of G_1 is at most r − 1.
4. Each component of G_1 is either K_r or (r−1)-colourable, by Brooks; for r = 3, see the check below. With t ≤ r−1
   copies of K_r, α(G_1) ≥ (M − t)/(r−1) ≥ (r² − 2r + 2)/(r−1) > r − 1. That contradicts α(G_1) ≤ r − 1.

The r = 3 case is checked directly: on 7 vertices of maximum degree 2, the independence number is always at least 3.

So **#617 for all r ≥ 3 follows from Lemma B for all r ≥ 3**. This reduction appears to be new. Plain degree counting
leaves no room: each lemma is exactly tight, and the counting step one level down has slack 1.

## 2. Why the chain stops at Lemma B

The one-vertex recursion is (r−1)(N−1) ≤ Σ_c F(a − e_c), which holds because every w ≠ v lies in exactly r−1 of the
sets X_c(v).

- **The recursion would need too strong a bound.** To prove Lemma B it needs F(r−1, r−1, r−1, r, …, r) ≤ r² − 3r + 3,
  which is the value that AG(2, r) minus three lines in a triangle would give.
- **That bound is false whenever r − 1 is a prime power.** AG(2, r−1) has exactly r parallel classes, so it gives
  F(r−1, …, r−1) ≥ (r−1)². So F does not drop between (r−1, r−1, r, …) and (r−1, …, r−1), and the recursion cannot
  close at any level.
- **The SAT check confirms this at r = 4:** F(3,3,3,4) = F(3,3,3,3) = 9, where the affine-plane guesses were 7 and 6.
- **Brooks at the next level also fails.** Running the same Brooks step at (r−1, r−1, r−1, r, …) gives only
  α ≥ r − 1, so it does not reach a contradiction.

Proving Lemma B needs an idea that uses colours 1 and 2 together, like the rows and columns of the grid in the extremal
examples. The one-vertex recursion cannot do it.

## 3. Counting one colour at a time cannot work for r = 7, 9 or 11–25

The 2026 proof for r = 5 (Silverstein) shows that every colour class has more than r(r²+1)/2 edges. It uses only two
facts about the class:
- its independence number is at most r;
- every (r+1)-set spans at most C(r+1,2) − (r−1) of its edges.

No such lemma holds for all r. Take G = (r−2)K_r together with the complement of a blow-up of the 5-cycle on 2r+1
vertices.
- For r = 7, with parts (3,3,3,3,3), G has 50 vertices, α = 7 and ω = 7.
- Every 8-set has at least 6 non-edges.
- G has 165 edges, below the 175 the lemma needs.

Blow-ups that work also exist for r = 9 and for r = 11 to 25 (`c5blow.py`). So any proof for all r has to use the way
the colours fit together, as the reduction above does.

## 4. Other routes that fail

- **Turán with Brouwer's bound for graphs that are not r-partite.** It gives no contradiction for any N. Plain Turán
  leaves r²(r−1)/2 edges to spare, and Brouwer recovers only r(r−1).
- **Caro–Wei.** No contradiction, with or without the clique bound.
- **Motzkin–Straus.** Balance is exactly the statement that the matrices A_c + I − J/r are copositive and sum to
  (r−1)I. No obstruction to this was found.
- **Kostochka–Yancey bounds on (r+1)-critical subgraphs.** These fail for every r from 3 to 15 (`ky.py`).
- **Merging colours to induct on r.** Merging colours 1 and 3 turns Lemma B at r into a bound for r−1 colours,
  F(r−1, r−1, r, …, r) ≤ (r−1)². That bound is already false for 3 colours: F(3,3,4) ≥ 10 (SAT).
- **de Bruijn–Erdős.** It only rules out classes that are disjoint unions of cliques, and even that follows from
  counting alone.

## 5. Computation

The checks used CaDiCaL through pysat, with the star of vertex 0 sorted for symmetry breaking (`fsat2.py`).

| r | values |
|---|---|
| 3 | F(3,3,3) = 9; F(2,3,3) = 6; F(2,2,3) = 4 |
| 4 | F(3,4,4,4) = 12 (Lemma A holds; 43 s); F(3,3,4,4) = 9 (Lemma B holds); F(3,3,3,4) = 9; F(3,3,3,3) = 9; F(2,4,4,4) = 8; F(2,3,4,4) = 6; F(2,3,3,4) = 6 |

Lemma B at r = 5 (17 vertices, vector (4,4,5,5,5)) was not settled: CaDiCaL ran 25 minutes without an answer, and
the run was stopped when work moved to #389.

Without symmetry breaking, the direct r = 3 case (no balanced colouring of K_10) took 211 s. Lemma A at r = 3 takes
under 0.1 s.

The scripts sit next to this file: `fsat.py`, `fsat2.py`, `c5blow.py` and `ky.py`. The SAT scripts need
`pip install python-sat`. Run them as `python fsat2.py N a_1 … a_r`, which prints SAT if a colouring exists.

## 6. If this is resumed

- Attack Lemma B directly. Its extremal examples are AG(2, r) minus two lines and AG(2, r−1). Both are grids or nets.
  At (r−1)² + 1 points, colours 1 and 2 cannot both be unions of r−1 cliques of size r−1, so the argument has to
  control classes that are not unions of cliques.
- A SAT check of Lemma B at r = 5 (K_17) and r = 6 (K_26, where no affine plane exists) would test the reduction
  further. But computation for fixed r is not a proof for all r.
