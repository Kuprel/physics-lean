"""Check the 3-colourable case of Erdős 23. Standard Python 3.9 or newer.

All calculations use integers. The permutation sums here include all six
renamings of the colours, as well as all 7! orders of the positions.
"""
from collections import defaultdict
from functools import cache
from itertools import combinations, permutations
from math import factorial
from pathlib import Path
import gzip
import json
import sys


N = 7
COLOURS = tuple(permutations(range(3)))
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
    require(all(x < 3 for x in c))
    return c


def canonical(g, c):
    """Return a relabelling of a properly coloured graph."""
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
    # Give the largest colour class name zero, then the next largest name one.
    sizes = sorted(map(len, groups), reverse=True)
    adj = min(refine([groups[i] for i in q if groups[i]])
              for q in COLOURS if [len(groups[i]) for i in q] == sizes)
    return adj, tuple(i for i, count in enumerate(sizes) for _ in range(count))


def extensions(previous):
    result = set()
    for g, c in previous:
        k = len(g)
        for s in range(1 << k):
            neighbors = [i for i in range(k) if (s >> i) & 1]
            if any(g[i] & s for i in neighbors):
                continue
            h = tuple(g[i] | (((s >> i) & 1) << k) for i in range(k)) + (s,)
            for a in set(range(3)).difference(c[i] for i in neighbors):
                result.add(canonical(h, c+(a,)))
    return result


@cache
def change(p, renaming):
    """Convert profiles to the ordered roots and colours of a term."""
    r = len(p)
    return tuple((renaming[c] << r) + sum(1 << v for i, v in enumerate(p) if (s >> i) & 1)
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
        self.gram = [[sum(x*y for x, y in zip(a, b)) for b in cols] for a in cols]

    @cache
    def cut(self, i, j, edge):
        return sum(a*(25*edge*(q*q+v[i]*v[j])-4*q*q) for a, q, v in self.cuts)

    def value(self, profiles, edges):
        """Sum over all orders of the remaining positions."""
        t = len(profiles)
        total = 0
        if self.cuts:
            total = 2*factorial(t-2)*sum(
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
            graph = label(term.g, p)
            for renaming in COLOURS:
                c = tuple(renaming.index(term.c[i]) for i in p)
                result[term.r][graph, c].append((term, change(p, renaming)))
    return result


def pentagon(g):
    s = 0
    for roots in combinations(range(N), 5):
        bits = sum(1 << i for i in roots)
        if all(popcount(g[i] & bits) == 2 for i in roots):
            for v in range(N):
                if v not in roots:
                    s += 200*(popcount(g[v] & bits) <= 1)-1
    return 6 * factorial(5) * factorial(N-6) * s


def evaluate(g, c, terms, multiplier):
    total = multiplier * pentagon(g)
    for r, group in terms.items():
        for roots in combinations(range(N), r):
            key = label(g, roots), tuple(c[i] for i in roots)
            if key not in group:
                continue
            other = tuple(i for i in range(N) if i not in roots)
            prof = tuple(mask(g[i], roots) + (c[i] << r) for i in other)
            edges = label(g, other)
            for term, convert in group[key]:
                total += term.value(tuple(convert[x] for x in prof), edges)
    return total


def verify(data):
    require(data["n"] == N and data["pentagon"] >= 0)
    terms = matches([Term(d) for d in data["terms"]])
    graphs = {((), ())}
    for n in range(1, N+1):
        graphs = extensions(graphs)
        print("Order", n, "properly coloured types", len(graphs), flush=True)
    values = {h: evaluate(*h, terms, data["pentagon"]) for h in graphs}
    print("Largest coefficient", max(values.values()))
    require(max(values.values()) < 0, "coefficient test failed")
    print("PASS  Every triangle-free 3-colourable graph satisfies the bound.")
    return values


def integer_only(s):
    raise ValueError(f"non-integer input {s!r}")


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("certificate.json.gz")
    with (gzip.open(path, "rt") if path.suffix == ".gz" else path.open()) as stream:
        verify(json.load(stream, parse_float=integer_only, parse_constant=integer_only))

