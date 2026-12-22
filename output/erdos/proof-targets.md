# Erdős proof targets (2026-12-19)

These are open Erdős problems whose resolution would be a real proof, not a counterexample or a finite search. They
are ranked by how plausible a general proof looks. Status comes from erdosproblems.com via the plasma-ai claim index
(github.com/plasma-ai/erdos, `wiki/problems/<area>/E0NNN/_index.md`). Recheck a problem's status before starting it.

## 1. #617: balanced colourings (attempted 2026-12-19, no proof for all r)

**Attempt.** No proof for all r. #617 reduces to one lemma, F(r−1, r−1, r, …, r) ≤ (r−1)², which says two colours
with independence number at most r−1 force at most (r−1)² vertices. The standard counting routes cannot prove that
lemma. Details, SAT checks for r = 3, 4 and scripts are in `617/notes.md`.

**Statement.** For r ≥ 3, every colouring of the edges of K_{r²+1} with r colours has r+1 vertices whose edges miss a
colour. Equivalently, the edges of K_{r²+1} cannot be split into r graphs that each have independence number at most
r. The case r = 2 fails: K_5 is two 5-cycles.

**Status.**
- Erdős and Gyárfás proved r = 3 and r = 4 (Discrete Math. 200 (1999) 79–86).
- Cases r = 5 to 11 were claimed in 2026, one at a time, through SAT certificates, preprints and a Lean development.
  None of these is refereed.
- There is no proof for all r.

**Plan.**
- Turán's theorem gives each colour class at least r(r²−r+2)/2 edges. The classes share C(r²+1, 2) edges, so only
  r²(r−1)/2 are spare.
- If every class were exactly a disjoint union of cliques, the classes would form a linear space with at most r² lines
  on r²+1 points. That contradicts de Bruijn–Erdős.
- The proof has to handle classes that are not unions of cliques. For r = 2 this is where the 5-cycle lives.

**Lean.** Mathlib has Turán's theorem (`Combinatorics/SimpleGraph/Extremal/Turan.lean`).

## 2. #389: products of consecutive integers (attempted 2026-12-19, no proof for all n)

**Attempt.** No proof for all n. #389 at n is equivalent to C(2T, n−1) | C(2T, T) for some T ≥ n, with
k = T − n + 1. Up to congruences on T, this reduces to a condition on the large prime factors of ⌈(n−1)/2⌉
consecutive integers below T. That is the open core of #396, beyond known methods. See `389/notes.md`.

**Statement.** Every n ≥ 1 has a k with n(n+1)⋯(n+k−1) dividing (n+k)⋯(n+2k−1).

**Reformulation.** This is the same as C(n+k−1, k) dividing C(n+2k−1, k), which is Kummer carry counting one prime at
a time.

**What a proof needs.** A construction of k for every n. The smallest k is erratic: 1, 5, 4, 207, 206 for n = 1..5
(rechecked).

**Difficulty.** For k > n, two conditions apply:
- There is no prime in ((n+2k−1)/2, n+k−1], an interval of length about n/2 just below n+k.
- The small primes impose carry inequalities.

The obvious ways to meet these two conditions push k in opposite directions.

**Crowding.** Low. The tracker's scouting page ranks it third.

## 3. #677: equal lcm of disjoint blocks (attempted 2026-12-19, no proof for all k)

**Attempt.** No proof for all k. Several facts about a hypothetical solution are proved:
- m < 2.83(n+k).
- The upper block contains no prime, so k ≤ m^0.525.
- Every prime power in the lower block doubles into the upper block.
- At most half the lower block can have a very large prime factor.

These lemmas would finish the problem only if every short block had a prime, or a typical share of large prime factors.
Both are beyond current methods. Small k are separate curve problems: k = 3 is the integral points of
y³ − y = 2(x³ − x), with none besides (4, 5) for x ≤ 10⁹ or among convergents of 2^{1/3} up to 1525 digits. See
`677/notes.md`.

**Statement.** For m ≥ n+k, lcm(n+1, …, n+k) ≠ lcm(m+1, …, m+k).

**Status.** Nothing is proved beyond k ≤ 2. For each fixed k there are finitely many solutions, by a Thue–Siegel remark
that was never published.

**Known facts.**
- k = 3 is equivalent to finding the integer points of y³ − y = 2(x³ − x). The known nontrivial point (4, 5) gives the
  overlapping blocks 3..5 and 4..6.
- The ratio of the product of a block to its lcm divides (k−1)!. Proof in `677/notes.md`; Farhi–Kane study its period.

**Searches.** No same-length solution exists with n ≤ 3·10⁶ and k ≤ 24 (checked 2026-12-19).

**What it needs.** General k needs a new idea. The tracker's scouting page ranks it second.

## 4. #700: gcd(n, C(n,k)) (attempted 2026-12-19, no proof of (a) or (c))

**Attempt.** No proof of (a) or (c); (b) was already solved by Price's GPT 5.6 Sol Pro argument.
- **(a)** f(n) = n/P(n) forces Q(n) = P(n). For n = mP with P > m it holds exactly when m | C(mP, tP) for all
  t ≤ m/2. For example, n = 6P satisfies it exactly when P has adjacent 1s in binary and a digit 2 in base 3. The
  condition is a joint digit condition in several bases, and I see no closed form.
- **(c)** For n near lcm(1..z), the k must be digit-dominated by n in at least A bases at once. That is the same kind of
  multi-base digit problem as the open question whether C(2n, n) is coprime to 105 infinitely often.
- **Numerics.** Up to 4·10⁶, max f(n)·log³n/n is 60.5, with no new record after n = 172550. The data favour (c) being
  true.

See `700/notes.md`.

**Statement.** Let f(n) = min over 1 < k ≤ n/2 of gcd(n, C(n,k)). The questions:
- Which n have f(n) = n/P(n), where P(n) is the largest prime factor of n?
- Is f(n) > √n infinitely often?
- Is f(n) ≪_A n/(log n)^A for every A?

**Method.** Kummer carry counting.

**Status.** Part (b) is solved (accepted by erdosproblems.com). Parts (a) and (c) are open.

## Skipped

- **#699:** only i = 3, 4, 5, 6, 8 remain. Three groups are working on it, and i = 3 seems to need abc-type input.
- **#982:** the best proved bound is about 13n/36 distinct distances, against the ⌊n/2⌋ needed.
- **#324:** the expected witness x⁵ needs a⁵ + b⁵ = c⁵ + d⁵ to have only trivial solutions, which is a famous open
  problem.
- **#1109, #357, #931, #1108:** deep analytic or Diophantine problems.
- **The 46 problems labelled falsifiable, verifiable or decidable:**
  - 10 are already claimed: 114, 398, 488, 506, 551, 701, 742, 848, 993, 1041.
  - 22 are famous conjectures.
  - 10 are example hunts or depend on other open problems.
