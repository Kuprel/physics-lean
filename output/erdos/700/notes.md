# Erdős #700: gcd(n, C(n,k)) (attempted 2026-12-19)

**Question.** Let f(n) = min over 1 < k ≤ n/2 of gcd(n, C(n,k)). Let P(n) be the largest prime factor of n and Q(n) the
largest prime power dividing n.

- (a) Characterize the composite n with f(n) = n/P(n).
- (b) Is f(n) > √n for infinitely many composite n?
- (c) Is f(n) ≪_A n/(log n)^A for every A > 0?

**Status before this attempt.**
- (b) is solved. Price's GPT 5.6 Sol Pro argument, accepted by erdosproblems.com, gives f(p(p+a)(p+a+c)) = p(p+a) for
  fixed even a < c and infinitely many prime triples, via Maynard's theorem. A Lean proof sits on the Palomar registry.
- (a) and (c) are open. On the reading of P: erdosproblems.com uses the largest prime. Erdős–Szekeres's inequality (7)
  needs the largest prime power. These notes use the largest prime.

**Outcome.** I found no proof of (a) or (c). The facts below are proved. Two parts of the outcome are not proofs:
- The numerical evidence supports (c) being true.
- My judgment is that (a) has no closed-form answer, because the condition is a joint digit condition in several bases.

## Basic facts

1. **Kummer and Lucas.** v_p(C(n,k)) is the number of carries when adding k and n−k in base p. Also, p ∤ C(n,k) exactly
   when every base-p digit of k is at most the matching digit of n. Write k ⪯_p n for this.
2. **Lower bound.** If p^a ∥ n, then v_p(C(n,k)) ≥ a − v_p(k), because C(n,k) = (n/k)·C(n−1, k−1). So
   gcd(n, C(n,k)) ≥ n/gcd(n,k), and the saving n/gcd(n, C(n,k)) divides into prime-power parts that each divide gcd(n,k).
3. **Upper bound.** If n is composite and not a prime power, then f(n) ≤ n/Q(n): take k = Q(n), which gives no carry at
   its prime. For prime powers, f(p^a) = p.
4. **Consequence for (a).** If n is not a prime power, f(n) = n/P(n) forces Q(n) = P(n): P(n) ∥ n and every other
   prime power of n is below P(n). Among prime powers, only the squares p² qualify.

## Part (a)

**Lemma.** Let n = mP with P a prime greater than m. Then f(n) = m exactly when m | C(mP, tP) for every 1 ≤ t ≤ m/2.

*Proof.* Primes of m can save at most m < P in total. A k with P ∤ C(n,k) must be k = tP with t ≤ m, because n has
base-P digits (m, 0). Its total saving is at most P exactly when m | C(n,k).

**Example.** n = 6P with P > 6 prime satisfies f(n) = n/P(n) exactly when both of these hold:
- P has two adjacent 1s in binary (this is the case t = 2, base 2);
- P has a digit 2 in base 3 (this is the case t = 3, base 3).

The other cases always hold. This matches the data: 42, 66, 114, 138, 174, 258 and 282 satisfy the equation, while 78,
102, 186, 222 and 246 do not.

So the condition for f(n) = n/P(n) is a joint digit condition on P in several bases. I see no reason to expect a closed
form.

**Counts up to 4·10⁶.** These are the n with Q(n) = P(n) that satisfy f(n) = n/P(n), from `fn.c` in mode 1:

| ω(n) | satisfy f(n) = n/P(n) | n with Q(n) = P(n) |
|---|---|---|
| 2 | 1035721 | 1054926 |
| 3 | 707806 | 1441738 |
| 4 | 111615 | 864654 |
| 5 | 3649 | 217576 |
| 6 | 32 | 18427 |
| 7 | 0 | 271 |

All pq satisfy it. Among n = p^a·q, those with 4q all do. The smallest example with ω = 6 is 275730 = 2·3·5·7·13·101.

## Part (c)

**Easy range.** For A ≤ 1 this is known: Erdős–Szekeres proved f(n) ≤ (1+o(1))n/log n using fact 3.

**Hard case.** The hard case is Q(n) < (log n)^A. Each prime-power part of the saving is at most Q(n), so a saving of
(log n)^A needs nonzero parts at no fewer than A·log log n / log Q(n) primes at once.

For n near lcm(1, …, z), where Q ≈ log n, that means at least A primes. So k must satisfy k ⪯_p n in A or more bases at
the same time.

**Heuristic.** The expected number of such k is about n^{1 − Σ 1/ln p}, which is large. So (c) is expected to be true.

**Barrier.** Proving that one such k exists for every such n is a multi-base digit problem. With three bases it is the
same kind of problem as the open Erdős–Graham–Ruzsa–Straus question whether C(2n, n) is coprime to 105 infinitely often.

- Exponential sums over the digit product sets might handle two bases when n's digits are not mostly small in either.
- But n is adversarial, and A ≥ 3 needs at least three bases.

**Numerics from `fn.c` in mode 0.** It computes f(n) exactly, pruned by fact 2, over all composite n ≤ 4·10⁶ with
Q(n) ≤ (log n)³. For other n the ratio below is under 1.

| A | max of f(n)·(log n)^A / n | at n |
|---|---|---|
| 1.5 | 1.769 | 1386 |
| 2 | 5.014 | 172550 = 2·5²·7·17·29 |
| 3 | 60.46 | 172550 |

There is no new record anywhere from 1.73·10⁵ to 4·10⁶. The records come from n with f(n) = n/P(n) and small P(n), so
(c) fails only if such n persist with ω(n) → ∞ and P(n) ≤ (log n)^A. The ω table above shows them thinning out fast.

Primorials give much smaller values: f(30030) = 165, f(510510) = 510 and f(9699690) = 2730, all about n^0.5.

## Scripts

- `fn.c`: exact f(n). Build with `cc -O2 -o fn fn.c -lm`.
  - `./fn N 0` prints the records of f(n)·(log n)^A/n.
  - `./fn N 1` lists the n with f(n) = n/P(n) and counts them by ω.
- `f700.py`: a slower numpy version. Run as `python3 f700.py n …`.
- `parta.py`: n with f(n) = n/P(n), grouped by factorization shape.
- `partc.py`: records of f(n)·(log n)^A/n on a range.
