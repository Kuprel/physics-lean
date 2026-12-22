"""Check a weighted induced six-cycle certificate for the triangle-free maximum cut problem.

Python 3.9+ standard library only. No solver, graph library or floating point.
All coefficients printed by this program have been multiplied by n!.
"""
from collections import defaultdict
from functools import cache
from itertools import permutations, combinations
from math import factorial
from pathlib import Path
import gzip
import json
import sys


def require(test, message="invalid certificate"):
    if not test:
        raise ValueError(message)


popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def vertices(g):
    return range(len(g))


def mask(bits, order):
    return sum(((bits >> v) & 1) << i for i, v in enumerate(order))


def label(g, order):
    """Lower triangle read row by row. Bit 0 is edge (1, 0)."""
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


def induced(g, order):
    return tuple(mask(g[u], order) for u in order)


@cache
def canonical(g):
    """Refine an ordered partition, trying all tied choices up to twins."""
    def refine(cells):
        while True:
            classes = [sum(1 << i for i in c) for c in cells]
            new = []
            for cell in cells:
                split = defaultdict(list)
                for u in cell:
                    split[tuple(popcount(s & g[u]) for s in classes)].append(u)
                new.extend(split[k] for k in sorted(split))
            if len(new) == len(cells):
                break
            cells = new
        for j, cell in enumerate(cells):
            if len({g[u] for u in cell}) > 1:
                choices = {g[u]: u for u in cell}
                return min(refine(cells[:j] + [[u], [v for v in cell if v != u]]
                                  + cells[j+1:]) for u in choices.values())
        return induced(g, [u for c in cells for u in c])
    return refine([list(vertices(g))]) if g else ()


def extensions(previous):
    out = set()
    for g in previous:
        for s in range(1 << len(g)):
            if all(not (g[u] & s) for u in vertices(g) if s >> u & 1):
                h = tuple(g[u] | (((s >> u) & 1) << len(g)) for u in vertices(g))
                out.add(canonical(h + (s,)))
    return out


@cache
def relabel(p):
    """p sends positions in the sampled root set to certificate positions."""
    return tuple(sum(1 << i for j, i in enumerate(p) if s >> j & 1)
                 for s in range(1 << len(p)))


@cache
def halves(t, edges):
    g = decode(t, edges)
    return [(a, label(g, a)) for a in combinations(range(t), t//2)]


@cache
def is_cycle(edges):
    # The sample is triangle-free, so two disjoint triangles are impossible.
    return all(popcount(mask) == 2 for mask in decode(6, edges))


class Term:
    def __init__(self, d, n, lo, hi, cost, six):
        self.r = r = d["r"]
        require(0 <= r <= n-2)
        self.ell = ell = (n-r)//2
        self.g = decode(r, d["graph"])
        self.cuts = d["cuts"]
        self.cost = cost
        for a, q, v in self.cuts:
            require(a >= 0 and q > 0 and len(v) == 1 << r)
            require(all(abs(x) <= q for x in v))
        require(d["lo"] >= 0 and d["hi"] >= 0)
        self.constant = hi[0]*d["hi"] - lo[0]*d["lo"]
        self.edge = lo[1]*d["lo"] - hi[1]*d["hi"]
        self.six = d.get("six", 0)
        require(self.six >= 0 and (not self.six or n-r == 6))
        self.ratio = six
        flags = d["flags"]
        vectors = d["vectors"]
        require(not (flags or vectors) or 2*ell == n-r)
        self.index = {}
        for i, code in enumerate(flags):
            h = decode(r+ell, code)
            require(induced(h, range(r)) == self.g)
            for order in permutations(range(r, r+ell)):
                prof = tuple(h[v] % (1 << r) for v in order)
                key = prof + (label(h, order),)
                require(self.index.setdefault(key, i) == i)
        require(all(len(v) == len(flags) for v in vectors))
        cols = list(zip(*vectors))
        self.gram = [[sum(x*y for x, y in zip(a, b)) for b in cols] for a in cols]

    @cache
    def cut(self, i, j, edge):
        a, b = self.cost
        return sum(c*(b*edge*(q*q+v[i]*v[j])-2*a*q*q) for c, q, v in self.cuts)

    def value(self, profiles, edges):
        """Sum over all orders of the remaining positions."""
        t = len(profiles)
        total = factorial(t)*self.constant + 2*factorial(t-2)*popcount(edges)*self.edge
        if self.six:
            a, b, sign = self.ratio
            total += factorial(6)*self.six*sign*(a - b*is_cycle(edges))
        if self.cuts:
            total += 2*factorial(t-2)*sum(
                self.cut(profiles[i], profiles[j], (edges >> (i*(i-1)//2+j)) & 1)
                for i in range(t) for j in range(i))
        if self.gram:
            ids = [self.index[tuple(profiles[i] for i in a)+(code,)]
                   for a, code in halves(t, edges)]
            # Complementary subsets occur in reverse lexicographic order.
            total += factorial(self.ell)**2 * sum(self.gram[i][j] for i, j in zip(ids, reversed(ids)))
        return total


def matches(terms):
    result = defaultdict(lambda: defaultdict(list))
    for term in terms:
        for p in permutations(range(term.r)):
            result[term.r][label(term.g, p)].append((term, relabel(p)))
    return result


def evaluate(g, terms):
    n = len(g)
    total = 0
    for r, group in terms.items():
        for roots in combinations(range(n), r):
            key = label(g, roots)
            if key not in group:
                continue
            other = tuple(i for i in range(n) if i not in roots)
            prof = tuple(mask(g[i], roots) for i in other)
            edges = label(g, other)
            for term, convert in group[key]:
                total += term.value(tuple(convert[x] for x in prof), edges)
    return total


def verify(data):
    n = data["n"]
    lo, hi, cost = data["lo"], data["hi"], data["cost"]
    require(all(0 <= a <= b and b > 0 for a, b in (lo, hi, cost)))
    require(lo[0]*hi[1] <= lo[1]*hi[0] and 25*cost[0] <= 2*cost[1])
    require(n == 9 and data["pentagon"] == 0 and lo == [0, 1] and hi == [1, 3] and cost == [2, 25])
    a, b, sign = data["six"]
    require((a, b, sign) in ((1, 1000, 1), (1, 260, -1)))
    terms = matches([Term(d, n, lo, hi, cost, data["six"]) for d in data["terms"]])
    graphs = {()}
    for k in range(1, n+1):
        canonical.cache_clear()
        graphs = extensions(graphs)
        print("Order", k, "types", len(graphs), flush=True)
    canonical.cache_clear()
    values = {g: evaluate(g, terms) for g in graphs}
    print("Largest coefficient", max(values.values()))
    require(max(values.values()) < 0, "coefficient test failed")
    relation = "<=" if sign > 0 else ">="
    print(f"PASS  Induced six-cycle probability {relation} {a}/{b}")
    print(f"Density {lo[0]}/{lo[1]} through {hi[0]}/{hi[1]}, ordered bound {cost[0]}/{cost[1]}")
    return values


def integer_only(s):
    raise ValueError(f"non-integer input {s!r}")


if __name__ == "__main__":
    default = ("lower.json.gz", "upper.json.gz")
    paths = list(map(Path, sys.argv[1:])) or [Path(__file__).with_name(f) for f in default]
    tested = set()
    for path in paths:
        print(path.name, flush=True)
        with (gzip.open(path, "rt") if path.suffix == ".gz" else path.open()) as stream:
            data = json.load(stream, parse_float=integer_only, parse_constant=integer_only)
            verify(data)
            tested.add(tuple(data["six"]))
        Term.cut.cache_clear()
        halves.cache_clear()

    if not sys.argv[1:]:
        require(tested == {(1, 1000, 1), (1, 260, -1)})
        print("PASS  Both bounds verified.")
