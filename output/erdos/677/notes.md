# Erdős #677: equal lcm of disjoint blocks (attempted 2026-12-19)

**Question.** Let M(n,k) = lcm(n+1, …, n+k). Is M(n,k) ≠ M(m,k) whenever m ≥ n+k?

**Outcome.** I found no proof for all k. The lemmas below are proved and give necessary conditions on any solution, but
they do not close the problem. Erdős wrote that he saw "no method of attack", and nothing here changes that.

## Notation

- The blocks are A = {n+1, …, n+k} and B = {m+1, …, m+k}, with m ≥ n+k.
- L = M(n,k) = M(m,k) is the common lcm.
- c(x) = (x+1)⋯(x+k) / M(x,k).

## Lemma 1: c(x) divides (k−1)!

Let N_e be the number of i ≤ k with p^e | x+i. The block's lcm keeps one factor of p for each e with N_e ≥ 1, so

v_p(c(x)) = Σ_e (N_e − 1)₊.

Since N_e ≤ ⌈k/p^e⌉ ≤ ⌊(k−1)/p^e⌋ + 1, this gives v_p(c(x)) ≤ Σ_e ⌊(k−1)/p^e⌋ = v_p((k−1)!).

## Lemma 2: m + 1 < e^{ψ(k)/k}·(n+k) < 2.83·(n+k)

Since the lcms are equal, ∏B / ∏A = c(m)/c(n).

- If p^e > k, then N_e ≤ 1 for both blocks, so these terms contribute 0.
- If p^e ≤ k, both blocks have N_e ∈ {⌊k/p^e⌋, ⌈k/p^e⌉}.

So v_p(c(m)) − v_p(c(n)) ≤ ⌊log_p k⌋, and c(m)/c(n) ≤ lcm(1, …, k) = e^{ψ(k)}.

Then ((m+1)/(n+k))^k ≤ ∏B/∏A ≤ e^{ψ(k)}. With Rosser–Schoenfeld, ψ(x) < 1.03883x, this gives the bound. The two blocks
lie within a constant factor of each other.

## Lemma 3: B contains no prime

Every prime power dividing an element of B divides L, so it divides an element of A, which is at most n+k. A prime in B
would exceed n+k, which is impossible.

So B lies inside a prime gap. By Baker–Harman–Pintz, k ≤ (m+k)^0.525 for large m, so n ≫ k^1.9.

## Lemma 4: if n > 22k, every prime power q ∈ A has 2q ∈ B

The prime power q divides some b ∈ B, and b > n+k ≥ q, so b = sq with s ≥ 2. By Lemma 2, s ≤ (m+k)/(n+1) < 3 once
n > 22k, so s = 2.

Consequences:
- All prime powers in A lie in an interval of length below k/2.
- If A contains a prime power, then m < 2(n+k).

## Lemma 5 (dilation): at most (k+1)/2 elements of A are "spiky"

Call a ∈ A *spiky* if a = p·u with p prime, p > max(k, √(m+k)), and u ≤ U = √(n/(4k)).

1. Such a p divides exactly one b = p·s ∈ B, so b/a = s/u.
2. By Lemma 2, every ratio b/a lies in an interval of length less than 3.83k/n.
3. Two different fractions with denominators at most U differ by at least 1/U² = 4k/n, which is more than 3.83k/n. So all
   spiky a share one ratio σ/τ in lowest terms, with σ > τ ≥ 1 and hence σ ≥ 2.
4. That forces τ | a and (σ/τ)·a ∈ B for every spiky a.
5. Write A′ for the set of spiky elements. B has diameter k−1, so (σ/τ)·diam(A′) ≤ k−1. A′ consists of multiples of τ,
   so |A′| ≤ (k−1)/σ + 1 ≤ (k+1)/2.

In a typical block about ln 2 ≈ 69% of the elements are spiky, which would be a contradiction. But some blocks of k
consecutive integers have fewer spiky elements, and nothing proves the 69% for every short block.

## Small k

**k = 3.** For three consecutive integers, c(x) = 2 if x is odd and c(x) = 1 if x is even. So a solution needs n even,
m odd and ∏B = 2∏A. With x = n+2 and y = m+2 this is

y³ − y = 2(x³ − x), with x even, y odd and y ≥ x+3.

- This is a genus-1 curve. The point (4, 5) gives the overlapping blocks 3..5 and 4..6.
- Since (y − θx)(y² + θxy + θ²x²) = y − 2x with θ = 2^{1/3}, large solutions satisfy |y/x − θ| ≈ 0.155/x². By
  Legendre's criterion, y/x must then be a convergent of 2^{1/3}.
- `k3.c` checks every x ≤ 10⁹ directly. `conv.py` checks the first 3000 convergents, with denominators up to 1525
  digits. Neither finds a point other than (4, 5).
- A rigorous answer needs an explicit upper bound on x, from elliptic logarithms or Baker's method (Sage or Magma's
  integral points). That was not done.

**k = 4.** Here c(x) | 6, and (x+1)(x+2)(x+3)(x+4) = u² − 1 with u = x² + 5x + 5. A solution needs v² − 1 = r(u² − 1)
for some r ∈ {3/2, 2, 3, 6}, with 4u + 5 and 4v + 5 both squares. That is a curve of higher genus.

## Searches

- `samek.c` compares exact residues of M(n,k) modulo two 61-bit primes. It finds no disjoint same-length solution for
  3 ≤ k ≤ 24 and n ≤ 3·10⁶, only overlapping blocks. Residues cannot miss a true solution.

## Why it stops

- **Small k.** Each fixed k is a Diophantine problem on a curve: genus 1 at k = 3, higher genus after that. The
  finiteness for each k (the unpublished Thue–Siegel remark) is ineffective, so no uniform argument covers these cases.
- **Larger k.** Lemmas 3 to 5 would finish the job if every block of k consecutive integers near n contained a prime, or
  had more than half its elements spiky. Both are short-interval statements beyond current methods. Prime gaps are only
  known to be at most x^0.525, and under Cramér's model k could be as small as (log m)².

## Scripts

- `k3.c`: direct search on the k = 3 curve. Build with `cc -O2 -o k3 k3.c -lm`, run as `./k3 X`.
- `conv.py`: convergent check, run as `python3 conv.py NTERMS`.
- `samek.c`: same-length collision search. Build with `cc -O2 -o samek samek.c`, run as `./samek K N`.
