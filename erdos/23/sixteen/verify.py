"""An integer check for arbitrary weights on small triangle-free graphs.

Run with Python 3.9 or newer. All ordering sums here include N! permutations.
"""
from collections import defaultdict
from functools import cache, lru_cache
from itertools import combinations, permutations
from math import factorial
from pathlib import Path
import gzip
import json
import sys


N = 8
K = 16
popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def require(test, message="invalid certificate"):
    if not test:
        raise ValueError(message)


def mask(bits, order):
    return sum(((bits >> v) & 1) << i for i, v in enumerate(order))


def label(g, order):
    return sum(mask(g[v], order[:i]) << (i*(i-1)//2) for i, v in enumerate(order))


def decode(n, number):
    require(0 <= number < (1 << (n*(n-1)//2)))
    g = [0]*n
    for i in range(n):
        for j in range(i):
            if (number >> (i*(i-1)//2+j)) & 1:
                g[i] |= 1 << j
                g[j] |= 1 << i
    return tuple(g)


def colours(n, number):
    require(0 <= number < (1 << (2*n)))
    c = tuple((number >> (2*i)) & 3 for i in range(n))
    require(3 not in c)
    return c


@cache
def canonical(g, c):
    """Return a relabelling of a marked graph."""
    def refine(cells):
        while True:
            sets = [sum(1 << v for v in cell) for cell in cells]
            new = []
            for cell in cells:
                pieces = defaultdict(list)
                for v in cell:
                    pieces[tuple(popcount(g[v] & s) for s in sets)].append(v)
                new.extend(pieces[k] for k in sorted(pieces))
            if len(new) == len(cells):
                break
            cells = new
        for i, cell in enumerate(cells):
            choices = {g[v]: v for v in cell}
            if len(choices) > 1:
                return min(refine(cells[:i] + [[v], [w for w in cell if w != v]] +
                                  cells[i+1:]) for v in choices.values())
        order = [v for cell in cells for v in cell]
        return tuple(mask(g[v], order) for v in order)

    groups = [[v for v, colour in enumerate(c) if colour == i] for i in range(3)]
    return refine([cell for cell in groups if cell]), tuple(sorted(c))


def extensions(previous):
    result = set()
    for g, c in previous:
        k = len(g)
        for s in range(1 << k):
            if any(g[i] & s for i in range(k) if (s >> i) & 1):
                continue
            h = tuple(g[i] | (((s >> i) & 1) << k) for i in range(k)) + (s,)
            for a in range(3):
                if all(allowed(a, b, (s >> i) & 1) for i, b in enumerate(c)):
                    result.add(canonical(h, c+(a,)))
    return result


def allowed(a, b, edge):
    if a == 2 or b == 2:
        return edge == (a+b == 3)
    return not (edge and a == b == 1)


@cache
def change(p):
    """Convert profiles to the ordered roots of a term."""
    r = len(p)
    return tuple((c << r) + sum(1 << v for i, v in enumerate(p) if (s >> i) & 1)
                 for c in range(3) for s in range(1 << r))


@cache
def halves(t, edges):
    g = decode(t, edges)
    return [(a, label(g, a)) for a in combinations(range(t), t//2)]


class Term:
    def __init__(self, d):
        self.r = r = d["r"]
        require(0 <= r <= N-2)
        self.ell = ell = (N-r)//2
        self.g = decode(r, d["graph"])
        self.c = colours(r, d["color"])
        self.bound = d.get("cap", 0)
        require(self.bound >= 0 and (not self.bound or r == N-2))
        self.cuts = d["cuts"]
        for a, q, v in self.cuts:
            require(a >= 0 and q > 0 and len(v) == 3 << r)
            require(all(abs(x) <= q for x in v))
        flags = d["flags"]
        vectors = d["vectors"]
        require(not (flags or vectors) or 2*ell == N-r)
        self.index = {}
        for i, (code, name) in enumerate(flags):
            h = decode(r+ell, code)
            c = colours(r+ell, name)
            require(label(h, range(r)) == d["graph"] and c[:r] == self.c)
            for order in permutations(range(r, r+ell)):
                prof = tuple((h[v] % (1 << r)) + (c[v] << r) for v in order)
                key = prof + (label(h, order),)
                require(self.index.setdefault(key, i) == i)
        require(all(len(v) == len(flags) for v in vectors))
        cols = list(zip(*vectors))
        # Compute the lower triangle once using exact integer dot products.
        self.gram = [[sum(x*y for x, y in zip(a, b)) for b in cols[:i+1]]
                     for i, a in enumerate(cols)]

    @cache
    def cut(self, i, j, edge):
        return sum(a*(25*edge*(q*q+v[i]*v[j])-4*q*q) for a, q, v in self.cuts)

    @lru_cache(maxsize=65536)
    def pair(self, i, j, edge):
        total = 2*self.bound*(1-3*edge)
        if self.cuts:
            total += 2*self.cut(i, j, edge)
        if self.gram:
            a, b = self.index[i, 0], self.index[j, 0]
            total += 2*(self.gram[a][b] if a >= b else self.gram[b][a])
        return total

    def value(self, profiles, edges):
        """Sum over all orders of the remaining positions."""
        t = len(profiles)
        total = factorial(t)*self.bound*(1-3*edges)
        if self.cuts:
            total += 2*factorial(t-2)*sum(
                self.cut(profiles[i], profiles[j], (edges >> (i*(i-1)//2+j)) & 1)
                for i in range(t) for j in range(i))
        if self.gram:
            ids = [self.index[tuple(profiles[i] for i in a)+(code,)]
                   for a, code in halves(t, edges)]
            # Complementary subsets occur in reverse lexicographic order.
            total += factorial(self.ell)**2 * sum((self.gram[i][j] if i >= j else self.gram[j][i])
                                                  for i, j in zip(ids, reversed(ids)))
        return total


def matches(terms):
    result = defaultdict(lambda: defaultdict(list))
    for term in terms:
        for p in permutations(range(term.r)):
            graph = label(term.g, p)
            c = tuple(term.c[i] for i in p)
            result[term.r][graph, c].append((term, change(p)))
    return result


def evaluate(g, c, terms):
    total = 0
    for r, group in terms.items():
        for roots in combinations(range(N), r):
            key = label(g, roots), tuple(c[i] for i in roots)
            if key not in group:
                continue
            other = tuple(i for i in range(N) if i not in roots)
            prof = tuple(mask(g[i], roots) + (c[i] << r) for i in other)
            edges = label(g, other)
            for term, convert in group[key]:
                if r == N-2:
                    total += term.pair(convert[prof[0]], convert[prof[1]], edges)
                else:
                    total += term.value(tuple(convert[x] for x in prof), edges)
    return total


def identity(g, c, weights, k):
    total = 0
    for j in range(N):
        p = tuple(i for i in range(N) if i != j)
        f = tuple(mask(g[i], p) for i in p)
        if c[j] == 2:
            marked = tuple(int(c[i] == 1) for i in p)
            total += k*weights[canonical(f, marked)]
        rooted = tuple((g[j] >> i) & 1 for i in p)
        total -= weights[canonical(f, rooted)]
    return factorial(N-1)*total


def verify(data):
    require(data["n"] == N and data["cap"] == [1, 3] and data["K"] == K)
    terms = matches([Term(d) for d in data["terms"]])
    print("Checked integer square factors", flush=True)
    weights = {}
    for code, name, value in data["root"]:
        f = decode(N-1, code)
        c = tuple((name >> i) & 1 for i in range(N-1))
        weights[canonical(f, c)] = value
    graphs = {((), ())}
    for n in range(1, N+1):
        canonical.cache_clear()
        graphs = extensions(graphs)
        print("Order", n, "marked types", len(graphs), flush=True)
    canonical.cache_clear()
    require(len(graphs) == 14773)
    values = {h: evaluate(*h, terms) + identity(*h, weights, K) for h in graphs}
    print("Largest coefficient", max(values.values()))
    require(max(values.values()) < 0, "coefficient test failed")
    print("PASS  The ordered cost is below 2/25 when the edge density is at most 1/3.")
    return values


def integer_only(s):
    raise ValueError(f"non-integer input {s!r}")


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("certificate.json.gz")
    with (gzip.open(path, "rt") if path.suffix == ".gz" else path.open()) as stream:
        verify(json.load(stream, parse_float=integer_only, parse_constant=integer_only))

