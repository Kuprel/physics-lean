"""Exact proof checker for an independent-set threshold in Erdős 23.

Standard Python 3.9+. The reported coefficients include a common factor n!.
"""
from collections import defaultdict
from functools import cache
from itertools import combinations, permutations
from math import factorial
from pathlib import Path
import gzip
import json
import sys


def require(test, message="invalid certificate"):
    if not test:
        raise ValueError(message)


popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def mask(bits, order):
    return sum(((bits >> u) & 1) << i for i, u in enumerate(order))


def label(g, order):
    return sum(mask(g[u], order[:i]) << (i*(i-1)//2) for i, u in enumerate(order))


def decode(k, number):
    require(0 <= number < (1 << (k*(k-1)//2)))
    g = [0]*k
    for i in range(k):
        for j in range(i):
            if number >> (i*(i-1)//2+j) & 1:
                g[i] |= 1 << j
                g[j] |= 1 << i
    return tuple(g)


@cache
def canonical(g, marks):
    """Refine by degrees into cells, trying all unresolved choices up to twins."""
    def refine(cells):
        while True:
            sets = [sum(1 << u for u in c) for c in cells]
            new = []
            for cell in cells:
                split = defaultdict(list)
                for u in cell:
                    split[tuple(popcount(s & g[u]) for s in sets)].append(u)
                new.extend(split[k] for k in sorted(split))
            if len(new) == len(cells):
                break
            cells = new
        for i, cell in enumerate(cells):
            if len({g[u] for u in cell}) > 1:
                choices = {g[u]: u for u in cell}
                return min(refine(cells[:i] + [[u], [v for v in cell if v != u]]
                                  + cells[i+1:]) for u in choices.values())
        p = [u for cell in cells for u in cell]
        return tuple(mask(g[u], p) for u in p), mask(marks, p)
    cells = [[u for u in range(len(g)) if (marks >> u) & 1 == c] for c in (0, 1)]
    return refine([c for c in cells if c])


def extensions(previous):
    out = set()
    for g, marks in previous:
        k = len(g)
        for s in range(1 << k):
            if any(g[u] & s for u in range(k) if s >> u & 1):
                continue
            h = tuple(g[u] | (((s >> u) & 1) << k) for u in range(k)) + (s,)
            out.add(canonical(h, marks))
            if not (s & marks):
                out.add(canonical(h, marks | (1 << k)))
    return out


@cache
def relabel(p):
    """Send root position j to p[j], preserving the extra mark bit."""
    r = len(p)
    return tuple((s & (1 << r)) | sum(1 << i for j, i in enumerate(p) if s >> j & 1)
                 for s in range(2 << r))


@cache
def halves(ell, edges):
    g = decode(2*ell, edges)
    return [(a, label(g, a)) for a in combinations(range(2*ell), ell)]


class Term:
    def __init__(self, d, n):
        self.r = r = d["r"]
        self.ell = ell = (n-r)//2
        require(ell > 0 and r >= 0)
        require(2*ell == n-r or not (d["flags"] or d["vectors"]))
        self.g = g = decode(r, d["graph"])
        self.m = m = d["mask"]
        require(0 <= m < (1 << r))
        self.cuts = d["cuts"]
        for a, q, v in self.cuts:
            require(ell == 1 and a >= 0 and q > 0 and len(v) == 2 << r)
            require(all(abs(x) <= q for x in v))
        flags = d["flags"]
        self.index = index = {}
        for i, (code, marks) in enumerate(flags):
            h = decode(r+ell, code)
            require(label(h, range(r)) == d["graph"] and marks % (1 << r) == m)
            require(0 <= marks < (1 << (r+ell)))
            for a in permutations(range(r, r+ell)):
                prof = tuple((h[u] % (1 << r)) | (((marks >> u) & 1) << r) for u in a)
                key = prof + (label(h, a),)
                require(index.setdefault(key, i) == i)
        vectors = d["vectors"]
        require(all(len(v) == len(flags) for v in vectors))
        cols = list(zip(*vectors))
        self.gram = [[sum(x*y for x, y in zip(a, b)) for b in cols] for a in cols]

    def value(self, profiles, edges):
        if len(profiles) == 2:
            return self.pair(profiles[0], profiles[1], edges)
        if self.cuts:
            # Choose two outside positions for the cut. Other positions are unused.
            require(not self.gram)
            t = len(profiles)
            return factorial(t-2)*sum(self.pair(profiles[i], profiles[j],
                                               (edges >> (i*(i-1)//2+j)) & 1)
                                      for i in range(t) for j in range(i))
        if not self.gram:
            return 0
        ids = [self.index[tuple(profiles[i] for i in a)+(code,)]
               for a, code in halves(self.ell, edges)]
        # Lexicographic order pairs each half with its complement in reverse order.
        return factorial(self.ell)**2 * sum(self.gram[i][j] for i, j in zip(ids, reversed(ids)))

    @cache
    def pair(self, i, j, edge):
        total = sum(a*(25*edge*(q*q+v[i]*v[j])-4*q*q) for a, q, v in self.cuts)
        if self.gram:
            total += self.gram[self.index[i, 0]][self.index[j, 0]]
        return 2*total


def matches(terms):
    tables = defaultdict(lambda: defaultdict(list))
    for t in terms:
        for p in permutations(range(t.r)):
            key = label(t.g, p), mask(t.m, p)
            tables[t.r][key].append((t, relabel(p)))
    return tables


def evaluate(g, m, equalities, tables, a, b):
    n = len(g)
    total = 0
    for u in range(n):
        roots = tuple(v for v in range(n) if v != u)
        key = canonical(tuple(mask(g[v], roots) for v in roots), mask(m, roots))
        total += equalities.get(key, 0) * (b*((m >> u) & 1) - a)
    total *= factorial(n-1)
    for r, table in tables.items():
        for roots in combinations(range(n), r):
            matches = table.get((label(g, roots), mask(m, roots)))
            if not matches:
                continue
            other = tuple(v for v in range(n) if v not in roots)
            prof = tuple(mask(g[u], roots) | (((m >> u) & 1) << r) for u in other)
            edges = label(g, other)
            for term, change in matches:
                total += term.value(tuple(change[x] for x in prof), edges)
    return total


def verify(data):
    n = data["n"]
    a, b = data["independent"]
    require(n >= 2 and 0 < a < b)
    equalities = {}
    for code, m, y in data["equality"]:
        g = decode(n-1, code)
        require(0 <= m < (1 << (n-1)))
        key = canonical(g, m)
        require(equalities.setdefault(key, y) == y)
    tables = matches([Term(d, n) for d in data["terms"]])
    gs = {((), 0)}
    for k in range(1, n+1):
        canonical.cache_clear()
        gs = extensions(gs)
        print("Order", k, "marked graphs", len(gs), flush=True)
    canonical.cache_clear()
    values = {}
    for i, h in enumerate(sorted(gs)):
        values[h] = evaluate(*h, equalities, tables, a, b)
        if (i+1) % 2000 == 0:
            print("Checked", i+1, "of", len(gs), flush=True)
    print("Largest coefficient", max(values.values()))
    require(max(values.values()) < 0, "coefficient test failed")
    print(f"PASS  An independent set of mass at least {a}/{b} implies ordered cut cost below 2/25.")
    return values


def integer_only(s):
    raise ValueError(f"non-integer input {s!r}")


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("threshold-13-30.json.gz")
    with (gzip.open(path, "rt") if path.suffix == ".gz" else path.open()) as inp:
        verify(json.load(inp, parse_float=integer_only, parse_constant=integer_only))

