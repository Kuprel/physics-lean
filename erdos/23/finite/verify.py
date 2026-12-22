"""Check a finite certificate for the triangle-free maximum cut problem.

Python 3.9+ standard library only. No solver, graph library or floating point.
All coefficients printed by this program have been multiplied by n!.
"""
from collections import defaultdict
from functools import cache
from itertools import permutations, combinations
from math import factorial, perm
from pathlib import Path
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
def pairs(t, ell):
    sets = list(combinations(range(t), ell))
    return [(i, j) for i, a in enumerate(sets) for j, b in enumerate(sets)
            if len(set(a+b)) == t]


class Term:
    def __init__(self, data, n, D):
        self.r = r = data["r"]
        require(0 <= r <= n-2)
        # No empty-support constant is evaluated at order zero.
        require(r or not (data['cuts'] or data['counts']))
        self.g = g = decode(r, data["graph"])
        self.constant = 0
        self.one = [0]*(1 << r)
        self.cuts = []
        self.counts = []
        for a, q, roots, outside in data["cuts"]:
            require(a >= 0 and q > 0 and len(roots) == r and len(outside) == 1 << r)
            require(all(abs(x) <= q for x in roots + outside))
            self.cuts.append((2*a, q*q, outside))
            self.constant -= 4*a*D*q*q
            for i, x in enumerate(roots):
                for j in range(i):
                    if g[i] >> j & 1:
                        self.constant += 2*a*(q*q + x*roots[j])
                for s, y in enumerate(outside):
                    if s >> i & 1:
                        self.one[s] += 2*a*(q*q + x*y)
        for a, k, selected in data["counts"]:
            require(a >= 0)
            S = set(selected)
            require(all(0 <= s < (1 << r) for s in S))
            self.counts.append((2*a, S))
            self.constant += a*k*(k+1)
            for s in S:
                self.one[s] -= 2*a*k
        self.ell = 0
        if data["vectors"]:
            ell, left = divmod(n-r, 2)
            require(left == 0)
            self.ell = ell
            self.index = index = {}
            flags = data["flags"]
            for i, key in enumerate(flags):
                h = decode(r+ell, key)
                require(induced(h, range(r)) == g)
                for a in permutations(range(r, r+ell)):
                    entry = tuple(h[u] & ((1 << r)-1) for u in a) + (label(h, a),)
                    require(index.setdefault(entry, i) == i)
            vectors = data["vectors"]
            require(all(len(v) == len(flags) for v in vectors))
            cols = list(zip(*vectors))
            self.gram = [[sum(x*y for x, y in zip(a, b)) for b in cols] for a in cols]

    def active(self, t):
        return ((t <= 2 and (self.cuts or self.counts))
                or (self.ell and self.ell <= t <= 2*self.ell))

    def value(self, outside, edges):
        """Contribution with support exactly the t vertices outside the roots."""
        t = len(outside)
        if t == 0:
            return self.constant
        v = self.one[outside[0]] if t == 1 else 0
        if t == 2:
            i, j = outside
            if edges:
                v += sum(a*(q2 + z[i]*z[j]) for a, q2, z in self.cuts)
            v += sum(a for a, S in self.counts if i in S and j in S)
        ell = self.ell
        if ell and ell <= t <= 2*ell:
            gram = self.gram
            ids = [self.index[tuple(outside[i] for i in group)+(code,)]
                   for group, code in flag_parts(t, ell, edges)]
            v += sum(gram[ids[i]][ids[j]] for i, j in pairs(t, ell))
        return v


@cache
def flag_parts(t, ell, edges):
    g = decode(t, edges)
    return [(a, label(g, a)) for a in combinations(range(t), ell)]


def matches(terms, k):
    tables = defaultdict(lambda: defaultdict(list))
    for term in terms:
        r = term.r
        if r > k or not term.active(k-r):
            continue
        table = tables[r]
        for p in permutations(range(r)):
            table[label(term.g, p)].append((term, relabel(p)))
    return tables


def evaluate(g, tables, N, previous):
    k = len(g)
    total = sum(previous[canonical(induced(g, [v for v in vertices(g) if v != u]))]
                for u in vertices(g))
    for r, table in tables.items():
        val = 0
        for roots in combinations(vertices(g), r):
            assignments = table.get(label(g, roots))
            if not assignments:
                continue
            other = tuple(u for u in vertices(g) if u not in roots)
            profiles = tuple(mask(g[u], roots) for u in other)
            edges = label(g, other)
            for term, change in assignments:
                val += term.value(tuple(change[x] for x in profiles), edges)
        total += perm(N-r, k-r)*val
    return total


def verify(data, verbose=True):
    N, n = data["N"], data["n"]
    require(2 <= n <= N)
    D = N*N//25 + 1
    terms = [Term(d, n, D) for d in data["terms"]]
    previous = {(): 0}
    for k in range(1, n+1):
        tables = matches(terms, k)
        gs = extensions(previous)
        current = {g: evaluate(g, tables, N, previous) for g in gs}
        if verbose:
            print("Order", k, "graphs", len(gs), "largest", max(current.values()), flush=True)
        previous = current
    require(max(previous.values()) < 0, "coefficient test failed")
    print(f"PASS  Every triangle-free graph on {N} vertices has a cut leaving at most {D-1} edges.")
    return previous


def integer_only(s):
    raise ValueError(f"non-integer input {s!r}")


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("N25.json")
    with path.open() as inp:
        verify(json.load(inp, parse_float=integer_only, parse_constant=integer_only))

