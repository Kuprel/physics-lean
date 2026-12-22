"""Check the size tables by counting shortest repeating blocks.

This check verifies the counts, not the partial-sum property. It uses integer
arithmetic and no search or Burnside formula.
"""

from functools import lru_cache
from math import comb, gcd
from pathlib import Path


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


@lru_cache(None)
def primitive(n, k):
    """Number of length-n, weight-k words whose shortest block has length n."""
    shorter = sum(
        primitive(n // d, k // d) for d in divisors(gcd(n, k)) if d > 1
    )
    return comb(n, k) - shorter


def orbits(n, k):
    result = 0
    for d in divisors(gcd(n, k)):
        period = n // d
        count = primitive(period, k // d)
        if count % period:
            raise ValueError("Nonintegral primitive orbit count")
        result += count // period
    return result


def check():
    lines = iter(Path(__file__).with_name("results.txt").read_text().splitlines())
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        n = p - 1
        if next(lines).split()[0] != f"p={p}" or next(lines) != "size orbits subsets fallback":
            raise ValueError(f"Bad table header for p={p}")
        total = repaired = 0
        for k in range(p):
            size, cnt, sets, fallback = map(int, next(lines).split())
            if (size, cnt, sets) != (k, orbits(n, k), comb(n, k)) or not 0 <= fallback <= cnt:
                raise ValueError(f"Bad row for p={p}, size={k}")
            total += cnt
            repaired += fallback
        expected = f"PASS p={p} orbits={total} subsets={2**n} fallback={repaired}"
        if not next(lines).startswith(expected + " seconds="):
            raise ValueError(f"Bad summary for p={p}")
        print(f"Counts agree for p={p}, {total:,} orbits, {2**n:,} subsets")
    if list(lines):
        raise ValueError("Unexpected trailing data")


if __name__ == "__main__":
    check()
