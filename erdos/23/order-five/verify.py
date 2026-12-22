"""Check the order-five proof with integer and rational arithmetic only."""

from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import gzip
import json


def require(test):
    if not test:
        raise ValueError("verification failed")


def put(poly, key, n):
    if n:
        poly[key] = poly.get(key, 0) + n
        if not poly[key]:
            del poly[key]


def sorted_key(key):
    return ''.join(sorted(key))


class Poly(dict):
    """A monomial is the sorted string of its variable indices."""

    def __add__(self, other):
        p = Poly(self)
        for key, n in convert(other).items():
            put(p, key, n)
        return p

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1) * other

    def __rsub__(self, other):
        return convert(other) - self

    def __mul__(self, other):
        q = convert(other)
        p = Poly()
        for k, a in self.items():
            for j, b in q.items():
                put(p, sorted_key(k + j), a * b)
        return p

    __rmul__ = __mul__


def convert(p):
    if isinstance(p, Poly):
        return p
    return Poly({'': p}) if p else Poly()


def conjugate(k):
    return sorted_key(k.translate(str.maketrans('1234', '4321')))


def factors(small):
    X, Y, Z, Zc, Yc, r, s, t = [Poly({str(i): 1}) for i in range(8)]
    if small:
        u, v, w = convert(0), F(7, 4) + r, F(9, 2) + s
        X = convert(0)
    else:
        u, v, w = 1 + r, 1 + s, 4 + t
    pure = {'one': convert(1), 'v': v, 'order': w - v, 'half': 5 - w}
    if small:
        pure['cut'] = 12*v + 4*w + F(9, 500) - 40
        pure['cap'] = F(889, 200) - w
    else:
        base = 10*u + 12*v + 4*w - 40
        pure['lower'] = u - F(1, 500)
        pure['cut_v'] = base - F(2, 5)*u*(w+v)
        pure['cut_u'] = base - F(2, 5)*u*(w+u)
        pure['cut'] = base - u

    gamma = F(15451, 25000)
    eigen = w + gamma*(w-v) - u + X + Y + Yc + 4*(Z+Zc)
    bounds = {'Y': v*v - Y*Yc, 'Z': F(1, 16)*w*w - Z*Zc}
    if not small:
        bounds.update({'plus': u+X, 'minus': u-X, 'X': u*u-X*X})
    spectral = dict(pure, eigen=eigen, **bounds)
    for key, term in bounds.items():
        spectral['eigen_' + key] = eigen * term
    return pure, spectral, (u, v, w, w, v)


def reduce_moments(poly, parameters):
    """Sum over all extensions of nontrivial kernel characters, divided by 5."""
    result = Poly()
    scale = (1, 1, 4, 4, 1)
    for key, n in poly.items():
        labels = [int(j) for j in key if j < '5']
        k = len(labels)
        require(2 <= k <= len(key) <= 6)
        if sum(labels) % 5:
            continue
        if k >= 4:
            put(result, min(key, conjugate(key)), n)
            continue
        tail = Poly({key[k:]: n})
        i = labels[0]
        if k == 2:
            term = parameters[i]*(10-parameters[i])*F(1, scale[i]**2)
        else:
            term = convert(-1)
            for i in labels:
                term *= parameters[i]*F(1, scale[i])
        result += term*tail
    return result


def check_squares(blocks, small):
    pure, spectral, parameters = factors(small)
    result = Poly()
    count = 0
    for summed, name, basis, vectors in blocks:
        require(type(summed) is bool)
        allowed = '123456' if small else '01234567'
        for key in basis:
            require(key == sorted_key(key) and all(j in allowed for j in key))
            require(any(j < '5' for j in key) == summed)
        squares = Poly()
        for row in vectors:
            require(len(row) == len(basis) and all(type(n) is int for n in row))
            p = Poly()
            for key, n in zip(basis, row):
                put(p, key, n)
            pc = Poly({conjugate(k): n for k, n in p.items()})
            squares += p*pc
            count += 1
        if summed:
            result += reduce_moments(spectral[name]*squares, parameters)
        else:
            result += pure[name]*squares
    constant = result.pop('', 0)
    require(all(len(key) <= 6 for key in result))
    error = 5**6 * sum(abs(n) for n in result.values())
    require(constant + error < 0)
    return count, -constant - error


def check_quotients():
    # Here C has density above 889/2000 in its fiber, and
    # the kernel density a lies between 0 and 1/5000.
    pairs = []
    for m in range(2, 15):
        for size in range(1, m//2 + 1):
            if size*2000 <= 889*m:
                continue
            # 3b+c >= 1-9/20000, b <= (m+1-2*size)/m, c <= size/m.
            if 20000*(3*(m+1-2*size)+size) >= 19991*m:
                pairs.append((m, size))
    require(pairs == [(2, 1), (4, 2), (6, 3), (11, 5)])
    counts = []
    for m, size in pairs:
        holes = m + 1 - 2*size
        b_mass = (F(19991, 20000)*m-size)/3
        c_min = F(889*m, 2000) - (size-1)
        require(b_mass > holes - 1)
        require(c_min + b_mass - (holes-1) > 1)
        count = 0
        worst = 0
        n = 5*m
        for C in combinations(range(m), size):
            B = set(range(m)) - {(-x-y) % m for x in C for y in C}
            if len(B) != holes or any((x+y) % m in C for x in B for y in B):
                continue
            steps = [x for x in range(n) if (x % 5 == 1 and x % m in B)
                     or (x % 5 == 2 and x % m in C)]
            # Both signs of each step occur. Average a semicircle cut over rotations.
            best = min(2*sum(abs(n - 2*((r*x) % n)) for x in steps)
                       for r in range(1, n))
            require(F(best, n*n) + F(1, 25000) < F(2, 25))
            count += 1
            worst = max(worst, best)
        counts.append((m, count, worst))
    return counts


if __name__ == '__main__':
    path = Path(__file__).with_name('certificate.json.gz')
    with gzip.open(path, 'rt', encoding='utf-8') as f:
        data = json.load(f)
    for small, key in [(False, 'main'), (True, 'small')]:
        n, margin = check_squares(data[key], small)
        print(key, n, 'squares, positive scaled margin', margin)
    print('quotient order within the kernel, cases, worst numerator')
    for outcome in check_quotients():
        print(*outcome)

