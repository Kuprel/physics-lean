"""Verify the three regular-graph certificates with integer arithmetic."""
from functools import cache
from math import factorial
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "finite"))
import verify as core
from verify import require, popcount, vertices


@cache
def pointed(g, i):
    # One artificial loop distinguishes the marked vertex during isomorphism tests.
    rows = list(g)
    rows[i] |= 1 << i
    return core.canonical(tuple(rows))


def degree_term(g, N, d, weights):
    """n! times the mean over a deleted vertex x and a marked remaining vertex."""
    n = len(g)
    total = 0
    for x in vertices(g):
        roots = [u for u in vertices(g) if u != x]
        base = core.induced(g, roots)
        for i, u in enumerate(roots):
            a = weights.get(pointed(base, i), 0)
            total += a * (popcount(base[i]) + (N - n + 1) * (g[u] >> x & 1) - d)
    return factorial(n-2) * total


def cap_term(g, N, d, cap, multiplier):
    """n! times a bound on the mean sum of squared common-neighbor counts."""
    n = len(g)
    if not multiplier:
        return 0
    squares = 0
    for i in vertices(g):
        for j in vertices(g):
            if i != j:
                c = popcount(g[i] & g[j])
                squares += c * (c - 1)
    a = (cap - d*(d-1)) * factorial(n)
    b = (N-1)*(N-2)*(N-3) * factorial(n-4) * squares
    return multiplier * N * (a - b)


def check(data, d, cap):
    N, n = data["N"], data["n"]
    require(N == 30 and 4 <= n <= N and data["degree"] == d)
    require(data["cap"] == cap and data["cap_weight"] >= 0)
    require(cap or not data["cap_weight"])
    D = 37
    if d % 2 == 0 and (N*d//2 - D) % 2:
        D += 1
    terms = [core.Term(v, n, D) for v in data["terms"]]
    weights = {}
    for encoding, i, y in data["eq"]:
        require(0 <= i < n-1)
        h = core.decode(n-1, encoding)
        key = pointed(h, i)
        require(key not in weights)
        weights[key] = y
    previous = {(): 0}
    for k in range(1, n+1):
        tables = core.matches(terms, k)
        gs = core.extensions(previous)
        current = {}
        for g in gs:
            v = core.evaluate(g, tables, N, previous)
            if k == n:
                v += degree_term(g, N, d, weights)
                v += cap_term(g, N, d, cap, data["cap_weight"])
            current[g] = v
        previous = current
    maximum = max(previous.values())
    print("Degree", d, "order", n, "graphs", len(previous), "largest", maximum, flush=True)
    require(maximum < 0, "coefficient test failed")
    return previous


def load(d):
    n = 8 if d == 9 else 7
    with (HERE / f"regular{n}_{d}.json").open() as stream:
        return json.load(stream, parse_float=core.integer_only, parse_constant=core.integer_only)


if __name__ == "__main__":
    from cap import verify_cap
    from gains import main as small_degrees
    small_degrees()
    verify_cap()
    for degree in (10, 11, 9):
        check(load(degree), degree, 290 if degree == 9 else 0)
    print("PASS  All regular degrees through 11 pass. Degrees 12 and up use the neighborhood cut.")

