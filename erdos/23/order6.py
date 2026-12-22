"""All ternary extensions of the order 8 and order 11 quotients in mod-six.md."""

from itertools import combinations, product
from math import prod


def check(moduli):
    q = prod(moduli)
    H = list(product(*(range(m) for m in moduli)))
    n = 3*q
    labels = [(i,) + x for i in range(3) for x in H]

    def add(x, y):
        return tuple((a+b) % m for a, b, m in zip(x, y, moduli))

    def neg(x):
        return tuple(-a % m for a, m in zip(x, moduli))

    def cost(k, steps):
        def residue(y):
            return sum(a*b*(n//m) for a, b, m in zip(k, y, (3,) + moduli)) % n
        return sum(abs(n - 2*residue(y)) for y in steps)

    cases = worst = 0
    for U in combinations(H, (q+1)//3):
        if {add(x, y) for x in U for y in U} & {neg(x) for x in U}:
            continue
        holes = set(H) - {add(x, neg(y)) for x in U for y in U}
        steps = [(0,) + x for x in holes]
        steps += [(1,) + x for x in U] + [(2,) + neg(x) for x in U]
        best = min(cost(k, steps) for k in labels)
        if 15*best > n*n:
            raise ValueError((moduli, U, best))
        cases += 1
        worst = max(worst, best)
    return cases, worst, n*n


if __name__ == '__main__':
    for M in [(8,), (4, 2), (2, 2, 2), (11,)]:
        print(M, 'cases, largest numerator, denominator', *check(M))

