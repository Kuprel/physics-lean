# Erdős #389: attempt notes (2026-12-19)

**Outcome: no proof for all n.** The attempt found a clean equivalent form and an exact reduction, and it located the
barrier. The barrier is the same open core that keeps Erdős #396 open.

**Problem.** Does every n ≥ 1 have a k with n(n+1)⋯(n+k−1) dividing (n+k)⋯(n+2k−1)?

**Prior work.**
- Ulas (IJNT 9 (2013) 583–599) gives a digit-sum criterion, infinitely many k for n = 2 and n = 3 (k = pq − 1 with
  primes 3p/2 < q < 2p), and witnesses for n ≤ 21 (least ones for n ≤ 17).
- Bhavik Mehta computed the least k for n ≤ 18.
- The plasma-ai claim index has no claim for all n (`wiki/problems/diophantine_problems/E0389`).

## 1. Binomial form

Write m = n − 1 and T = n + k − 1, so T = k + m. Then

    #389 at n  ⟺  some T ≥ n has  C(2T, m) | C(2T, T).

**Proof.** The left side is T!/m! and the right side is (2T−m)!/T!. So the divisibility says that
m!(2T−m)!/(T!)² = C(2T,T)/C(2T,m) is an integer.

**Check.** `binom_form.py` finds the least T for n ≤ 11 and reproduces every least k in Ulas's table: 5, 4, 207, 206,
2475, 984, 8171, 8170, 45144, 45143.

This form is equivalent to Ulas's Theorem 2.1. It is easier to work with.

## 2. The reduction

**Reduction lemma.** Fix m ≥ 2 and h = ⌈m/2⌉. Let R = ∏_{p ≤ m} p^{⌊log_p m⌋+1}, and suppose T ≡ m (mod R). Then
C(2T, m) | C(2T, T) exactly when, for every i < h and every prime q > m with q^e ‖ T − i, doubling T in base q carries
at least e times. Equivalently, v_q(C(2T, T)) ≥ e.

**Why.**
- **Primes p ≤ m.** k = T − m is divisible by p^L > m, so adding m to k in base p never carries. So p does not
  divide C(k+m, m) at all.
- **Primes q > m.** These divide at most one of the numbers 2T − l with l < m.
  - When l is odd, T mod q^e = (q^e + l)/2. Every one of the low e digits then carries, so the condition holds
    automatically.
  - When l = 2i is even, T ≡ i (mod q^e) has small low digits that never carry. The e carries must come from the
    higher digits u = (T − i)/q^e, which means v_q(C(2u, u)) ≥ e.

**Check.** `rough.py` compares the lemma with the full test for every T ≡ m (mod R) up to 10⁵: 24999, 2777, 1388, 55,
55 and 1 cases for m = 2..7, with no disagreement. For m = 1 the prime 2 needs separate care, because
C(2u−1, u) = C(2u, u)/2; Ulas handles that case anyway.

**Paired values.** The hard part depends only on h. This explains why Ulas's least values come in pairs with the same
T: (n, n+1) = (4,5), (8,9), (10,11), and so on. But "T works for even n ⟹ T works for n+1" is false in general.
`pair.py` finds T = 990 working for m = 3 and failing for m = 4. So Ulas's Conjecture 2.11 can only hold for least
values.

## 3. The barrier

#389 for all n needs, for every h, a T such that the h consecutive integers T, T−1, …, T−h+1 have every prime factor
above m in a "carry position" of T. The constraints get tighter in three steps:

- **No very large prime factors.** If T − i has a prime factor q > √(2T), then u < q/2, so doubling u never carries.
  So all h numbers must have no prime factor above √(2T).
- **Middle-sized prime factors.** For a prime factor q of T − i in ((2T)^{1/3}, √(2T)), the condition is that
  (T−i)/q mod q ≥ (q+1)/2. This is a digit of T, and it behaves like a coin flip for each factor.
- **Congruences only reach small primes.** The Chinese remainder theorem can keep every prime in (m, Y] away from the
  T − i, or force a good digit there. But it cannot reach the prime factors above Y without making the modulus larger
  than T. The plasma page for #396 makes the same point: a fixed system of congruences cannot ensure divisibility.

So the remaining step is to control the large prime factors of h ≥ 2 consecutive integers at once. This is the "large
prime" layer of Erdős #396, which asks whether n(n−1)⋯(n−k) divides C(2n, n). It is the same shape: a downward
product, with large primes needing carries.
- **#396's status:** open, with witnesses only up to k = 16 (about 2·10¹⁶). Tao discussed its two layers in the
  erdosproblems thread without resolving it.
- **The upward product is easy.** (n+1)⋯(n+k) divides C(2n,n) for a density-one set of n (Pomerance). This matches the
  automatic odd-l case above.
- **Known tools don't control the digits.** Balog–Wooley strings of consecutive smooth numbers give smoothness, and
  Tao–Teräväinen give correlations of length 2 or 3. Neither gives the digit control needed.
- **Even h = 2 is out of reach.** h = 2 covers n = 4, 5. Ulas's pq construction needs only one number, so it covers
  h = 1 (n = 2, 3). No method proves infinitely many solutions at n = 4.

A full proof would need a new way to control the factorizations of about n/2 consecutive integers, so it is out of
reach with known methods.

## 4. Scripts

All three scripts sit next to this file and need plain Python 3.
- `binom_form.py`: least T for each n, and comparison with Ulas's table.
- `rough.py`: check of the reduction lemma.
- `pair.py`: the n even to n+1 test.
