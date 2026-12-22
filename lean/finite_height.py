#!/usr/bin/env python3
"""Two exact coefficient calculations for the finite-height [4] and [2,2] test.

Run python3 finite_height.py. Only the Python standard library is used.
Polynomials in different radial moments are compared before choosing a height.
The interval arithmetic uses rational endpoints, including the displayed bounds.
This is a cross-check of the model, independent of the Lean proofs.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial as fac, isqrt, prod
from typing import NamedTuple


def add(p, terms, c=1):
    for key, x in terms.items():
        p[key] = p.get(key, 0) + c * x
        if not p[key]:
            del p[key]
    return p


def mul(p, q):
    t = {}
    for a, x in p.items():
        for b, y in q.items():
            add(t, {tuple(sorted(a + b)): x * y})
    return t


def extend(p, transform):
    out = {}
    for s, x in p.items():
        add(out, transform(s), x)
    return out


def matrix(n):
    # A tuple (i,j,...) represents Tr X^i Tr X^j ... in the trace algebra.
    def traces(*orders):
        return {tuple(sorted(k for k in orders if k)): n ** orders.count(0)}

    @lru_cache(None)
    def lap(part):
        out = {}
        for i, a in enumerate(part):
            rest = part[:i] + part[i + 1:]
            for u in range(a - 1):
                add(out, traces(*rest, u, a - u - 2), a)
            for j, b in enumerate(rest):
                add(out, traces(*rest[:j], *rest[j + 1:], a + b - 2), a * b)
        return out

    @lru_cache(None)
    def centered(part):
        if not part:
            return {(): 1}
        k = part[0]
        z = {}
        for j in range(k + 1):
            add(z, traces(j, *([1] * (k - j))), comb(k, j) * Q(-1, n) ** (k - j))
        return mul(z, centered(part[1:]))

    @lru_cache(None)
    def column(k):
        # Newton's identities for the elementary symmetric polynomials.
        if not k:
            return {(): 1}
        p = {}
        for j in range(1, k + 1):
            add(p, mul(centered((j,)), column(k - j)), Q((-1) ** (j + 1), k))
        return p

    def lower(p, k, q):
        # MatrixOscillator.matrixJet, evaluated by commuting the trace Laplacian.
        # d is the number of Laplacians on the original polynomial.
        @lru_cache(None)
        def source(d):
            return p if d == 0 else extend(source(d - 1), lap)

        @lru_cache(None)
        def jet(a, b, d):
            if not source(d):
                return {}
            if not b:
                return mul(traces(a), source(d))
            z = extend(jet(a + 1, b - 1, d), lap)
            add(z, jet(a + 1, b - 1, d + 1), -1)
            if a:
                add(z, jet(a - 1, b - 1, d), -a * (a + 1))
            return add({}, z, Q(1, 2 * (a + 1)))

        # Integrate the Taylor probe over angle. The rth forward difference
        # of G_q, divided by r!, multiplies J_(r,r+q). Center the WHOLE output.
        out = defaultdict(dict)
        for r in range(n + k - q):
            t = extend(jet(r, r + q, 0), centered)
            for j in range(r + 1):
                add(out[q + j], t, Q((-1) ** (r - j), fac(j) * fac(r - j)))
        jet.cache_clear()
        return {m: u for m, u in out.items() if u}

    def overlap(k, p):
        # Minor diagonal contraction with the raw determinant. The test p
        # is already centered, so the projection on the bra drops out.
        return Q(fac(n), fac(n - k)) * sum(
            x * (-1) ** (k + len(part)) for part, x in p.items())

    return column, lower, overlap


def particles(n):
    # Strictly increasing occupied levels of a Slater determinant.
    def move(s, i, d):
        k = s[i] + d
        if k < 0 or k in s:
            return {}
        t = tuple(sorted(s[:i] + s[i + 1:] + (k,)))
        w = 1 if d >= 0 else fac(s[i]) // fac(k)
        return {t: (-1) ** abs(t.index(k) - i) * w}

    def hop(p, d):
        z = {}
        for s, x in p.items():
            for i in range(n):
                add(z, move(s, i, d), x)
        return z

    def project(p, degree):
        # Remove the dipole with the finite normal-ordered exponential.
        out = dict(p)
        for j in range(1, degree + 1):
            p = hop(p, -1)
            if not p:
                break
            z = p
            for _ in range(j):
                z = hop(z, 1)
            add(out, z, Q(1, (-n) ** j * fac(j)))
        assert not hop(out, -1)
        return out

    @lru_cache(None)
    def column(k):
        return project({tuple(i for i in range(n + 1) if i != n - k): 1}, k)

    def lower(p, k, q):
        out = defaultdict(dict)
        for s, x in p.items():
            for i, m in enumerate(s):
                add(out[m], move(s, i, -q), x)
        return {m: project(z, k - q) for m, z in out.items() if z}

    def overlap(k, p):
        norm = prod(fac(i) for i in range(n))
        return sum(x * column(k).get(s, 0) * Q(prod(map(fac, s)), norm)
                   for s, x in p.items())

    return column, lower, overlap


def coefficients(model, k):
    column, lower, overlap = model
    p = column(k)
    norm = overlap(k, p) * overlap(k - 4, column(k - 4))
    single = {(i,): overlap(k - 4, f) for i, f in lower(p, k, 4).items()}
    double = {}
    for i, f in lower(p, k, 2).items():
        for j, g in lower(f, k - 2, 2).items():
            # Keep the two slots ordered, allowing different heights.
            double[i, j] = overlap(k - 4, g)
    return norm, [{u: x for u, x in d.items() if x} for d in (single, double)]


class Interval(NamedTuple):
    lo: Q
    hi: Q

    def __add__(self, v):
        return Interval(self.lo + v.lo, self.hi + v.hi)

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, v):
        return self + (-v)

    def __mul__(self, v):
        z = [a * b for a in self for b in v]
        return Interval(min(z), max(z))

    def __truediv__(self, v):
        assert v.lo * v.hi > 0, "zero or unresolved denominator"
        return self * Interval(1 / v.hi, 1 / v.lo)

    def show(self, digits=12):
        s = 10 ** digits

        def decimal(i):
            return f"{'-' if i < 0 else ''}{abs(i)//s}.{abs(i)%s:0{digits}d}"

        return f"[{decimal((self.lo*s)//1)}, {decimal(-((-self.hi*s)//1))}]"


def point(x):
    return Interval(Q(x), Q(x))


def sqrt_bound(x):
    s = 10 ** 36
    j = isqrt(int(x * s ** 2))
    assert j ** 2 <= x * s ** 2 < (j + 1) ** 2
    return Interval(Q(j, s), Q(j + 1, s))


def first_moment(a, degree):
    # G(0,1) = integral e^-x a/(x+a) dx on the positive half-line.
    # Write P(x)^2 = (x+a) Q(x) + P(-a)^2 for a Laguerre polynomial.
    # Bound the integral of e^-x a P(x)^2/(x+a) by [0, integral e^-x P(x)^2].
    p = [Q((-1) ** i * comb(degree, i), fac(i)) for i in range(degree + 1)]
    sq = [Q(0)] * (2 * degree + 1)
    for i, u in enumerate(p):
        for j, v in enumerate(p):
            sq[i + j] += u * v
    mass = sum(fac(i) * u for i, u in enumerate(sq))
    assert mass == 1
    poly = Q(0)
    for i in range(2 * degree, 0, -1):
        poly += sq[i] * fac(i - 1)
        sq[i - 1] -= a * sq[i]
    assert sq[0] > 0
    return Interval(-a * poly / sq[0], (mass - a * poly) / sq[0])


def radial(a, degree=64):
    # G(j,r) = integral e^-x x^j (a/(x+a))^r dx / j!.
    base = first_moment(a, degree)

    @lru_cache(None)
    def g(j, r):
        if not r:
            return point(1)
        if j:
            return point(a / j) * (g(j - 1, r - 1) - g(j - 1, r))
        if r == 1:
            return base
        return point(a / (r - 1)) * (point(1) - g(0, r - 1))

    return g


def evaluate(n, rows, a):
    g = radial(Q(a))
    units = [Q(4 * (n*n - 1) * (n**4 - 6*n*n + 18), n*n), 4 * (n*n - 1)**2]
    values = []
    for norm, paths in rows:
        for weights, r, unit in zip(paths, (6, 4), units):
            terms = [prod((g(i, r) for i in indices), start=point(x))
                     for indices, x in weights.items()]
            values.append(sum(terms, point(0)) / sqrt_bound(norm * unit))
    x, y, z, w = values
    det = x * w - y * z
    print(f"y^2 = {a}")
    for name, value in zip(("A(k,4)", "A(k,22)", "A(l,4)", "A(l,22)", "det"), values + [det]):
        print(f"  {name:9} {value.show()}")
    if all(u.lo * u.hi > 0 for u in values):
        ratio = (x * w) / (y * z)
        print(f"  ratio     {ratio.show()}")
        print(f"  y²(R-1)   {((ratio - point(1)) * point(a)).show()}")
        return values, det, ratio
    print("  ratio omitted because an entry is zero or unresolved")
    return values, det, None


def test(n=8, k=6, l=8):
    assert 4 <= k < l <= n and 5 not in (k, l)
    print(f"N = {n}, k = {k}, l = {l}")
    left, right = matrix(n), particles(n)
    rows = []
    for charge in (k, l):
        row = coefficients(left, charge)
        assert row == coefficients(right, charge)
        print(f"charge {charge} matches on every ordered coefficient", flush=True)
        rows.append(row)
    (_, (u, v)), (_, (s, t)) = rows
    assert sum(u.values()) * sum(t.values()) == sum(v.values()) * sum(s.values())

    def slope(r, weights):
        return -sum(r * sum(i + 1 for i in j) * x for j, x in weights.items()) / sum(weights.values())

    c = slope(6, u) + slope(4, t) - slope(4, v) - slope(6, s)
    print(f"far-field determinant = 0, ratio = 1, slope in 1/y² = {c}")
    result = evaluate(n, rows, n)
    if (n, k, l) == (8, 6, 8):
        assert c == Q(10981, 1638)
        (x, y, z, w), det, ratio = result
        assert x.hi < 0 < y.lo and z.hi < 0 < w.lo
        assert det.hi < 0 and ratio.lo > 1
    evaluate(n, rows, 64)
    evaluate(n, rows, 4096)


if __name__ == "__main__":
    test()
