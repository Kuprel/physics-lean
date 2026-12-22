"""Check the character inequalities with integer and rational arithmetic only."""

from fractions import Fraction as F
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


ALPHABET = '0123456789abcdefghijklmnopqrstuvwxyz'


def conjugate(k, q):
    return sorted_key(ALPHABET[-j % q] if j < q else ALPHABET[j]
                      for j in (ALPHABET.index(letter) for letter in k))


def linear(coeffs, U):
    return sum((F(a, 10**6) * u for a, u in zip(coeffs, U)), convert(0))


def order_seven(U):
    a, b, c, d = U
    neg = linear([-1000000, -1246979, 445042, 1801938], U)
    base = 14*a + 20*b + 12*c + 4*d - F(392, 5)
    pure = {
        'a': a,
        'bc': 10-b-c,
        'd': F(26, 5)-d,
        'power2': neg + linear([1000000, -445041, -1801937, 1246980], U),
        'power3': neg + linear([1000000, -1801937, 1246980, -445041], U),
        'cut': base - a,
        'cut_ad': base - F(2, 5)*a*(a+d),
        'cut_bd': base - F(2, 5)*a*(b+d),
    }
    return pure, neg


def order_eight(U):
    a, b, c, d, e = U
    neg = linear([-1000000, -1414213, 0, 1414214, 1000000], U)
    pure = {
        'power2': neg + linear([1000000, 1, -2000000, 0, 1000000], U),
        'power3': neg + linear([1000000, -1414213, 0, 1414214, -1000000], U),
        'power4': neg + a - 2*b + 2*c - 2*d + e,
        'cut': a + F(3, 2)*b + c + F(1, 2)*d - F(32, 5),
        'parity': a + 2*c + e - F(32, 5),
        'pairs': a + b + d + e - F(32, 5),
    }
    return pure, neg


def order_nine(U):
    a, b, c, d, e = U
    neg = linear([-1000000, -1532088, -347296, 1000000, 1879386], U)
    base = 18*a + 28*b + 20*c + 12*d + 4*e - F(648, 5)
    pure = {
        'power2': neg + linear([1000000, 347297, -1879385, -1000000, 1532089], U),
        'power3': neg + linear([1000000, -999999, -1000000, 2000000, -999999], U),
        'power4': neg + linear([1000000, -1879385, 1532089, -999999, 347297], U),
        'de': 10-d-e,
        'cut': F(1, 18)*base,
        'cut_ae': base - F(2, 5)*a*(a+e),
        'cut_be': base - F(2, 5)*a*(b+e),
        'cut_cd': base - F(2, 5)*a*(c+d),
    }
    return pure, neg


def factors(q):
    scale = {7: (1, 1, 3, 4), 8: (2, 1, 2, 4, 2), 9: (1, 1, 1, 4, 4)}[q]
    m = q//2+1
    X = [Poly({j: 1}) for j in ALPHABET[:q+m]]
    U = [scale[i] + X[q+i] for i in range(m)]
    pure, neg = {7: order_seven, 8: order_eight, 9: order_nine}[q](U)
    fold = [min(i, q-i) for i in range(q)]
    if q != 7:
        pure['half'] = 5-U[0]
        for i in range(m):
            pure['nonnegative'+str(i)] = U[i]
            pure['sum'+str(i)] = 10-U[i]-U[fold[2*i % q]]
    pure['one'] = convert(1)
    eigen = neg + sum(scale[fold[i]]*X[i] for i in range(q))
    bounds = {}
    for i in range(m):
        j = -i % q
        if i == j:
            bounds['plus'+str(i)] = U[i] + scale[i]*X[i]
            bounds['minus'+str(i)] = U[i] - scale[i]*X[i]
        else:
            bounds['abs'+str(i)] = F(1, scale[i]**2)*U[i]*U[i] - X[i]*X[j]
    spectral = dict(one=convert(1), eigen=eigen, **bounds)
    for name, g in bounds.items():
        spectral['eigen_'+name] = eigen*g
    return pure, spectral, U, scale, fold


def reduce_moments(poly, q, U, scale, fold):
    result = Poly()
    for key, n in poly.items():
        labels = [ALPHABET.index(j) for j in key if j < ALPHABET[q]]
        k = len(labels)
        require(2 <= k <= len(key) <= 5)
        if sum(labels) % q:
            continue
        if k >= 4:
            put(result, min(key, conjugate(key, q)), n)
            continue
        tail = Poly({key[k:]: n})
        if k == 2:
            i = fold[labels[0]]
            term = U[i]*(10-U[i])*F(1, scale[i]**2)
        else:
            term = convert(-1)
            for j in labels:
                i = fold[j]
                term *= U[i]*F(1, scale[i])
        result += term*tail
    return result


def check_squares(blocks, q):
    pure, spectral, U, scale, fold = factors(q)
    result = Poly()
    count = 0
    for summed, name, basis, vectors in blocks:
        require(type(summed) is bool)
        for key in basis:
            require(key == sorted_key(key) and all(j in ALPHABET[:q+len(U)] for j in key))
            require(any(j < ALPHABET[q] for j in key) == summed)
        squares = Poly()
        for row in vectors:
            require(len(row) == len(basis) and all(type(n) is int for n in row))
            p = Poly()
            for key, n in zip(basis, row):
                put(p, key, n)
            pc = Poly({conjugate(k, q): n for k, n in p.items()})
            squares += p*pc
            count += 1
        if summed:
            result += reduce_moments(spectral[name]*squares, q, U, scale, fold)
        else:
            result += pure[name]*squares
    constant = result.pop('', 0)
    require(all(len(key) <= 5 for key in result))
    error = 10**5 * sum(abs(n) for n in result.values())
    require(constant + error < 0)
    return count, -constant-error


if __name__ == '__main__':
    for q in (7, 8, 9):
        path = Path(__file__).with_name('order%d.json.gz' % q)
        with gzip.open(path, 'rt', encoding='utf-8') as f:
            data = json.load(f)
        n, margin = check_squares(data, q)
        print('order', q, n, 'squares, positive scaled margin', margin)

