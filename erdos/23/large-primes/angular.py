"""Exact angular bound for the bipartition problem. Python 3.9+."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import gzip
import json


def require(test):
    if not test:
        raise ValueError("invalid angular certificate")


def arctan_terms(n, k):
    return sum(F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(k))


def lower_cosine(i, m):
    # At pi use its value directly. At smaller angles increase the argument
    # a little, then use the alternating cosine series through degree 18.
    if i * 2 == m:
        return F(-1)
    z = F(62831853072*i, 10000000000*m)
    require(z < F(314, 100))
    return sum((-1)**j*z**(2*j)/factorial(2*j) for j in range(10))


def verify(data):
    # Machin's formula and alternating series bounds on both arctangents.
    require(16*arctan_terms(5, 6)-4*arctan_terms(239, 3) > F(314, 100))
    require(16*arctan_terms(5, 11)-4*arctan_terms(239, 4) < F(31415926536, 10000000000))
    m, q, a, b, scale = (data[t] for t in ("m", "Q", "A", "B", "S"))
    require((m, q, a, b) == (200, 100, 20, 52) and scale > 0)
    require((data["alpha"], data["beta"]) == (1170, 167))
    rows = data["rows"]
    require([row[0] for row in rows] == [-1, *range(a), *range(b, m//2)])
    lower = [lower_cosine(i, m) for i in range(m//2+1)]
    bounds = []
    for k, lam, v, h in rows:
        require(lam >= 0 and len(v) == len(h) == m)
        require(all(0 <= x <= y for x, y in zip(h, v)))
        if k == -1:
            require(sum(h) == 0)
        for i in range(m):
            j = min(i, m-i)
            if k == -1:
                allowed = a <= j <= b
            elif k < a:
                allowed = j >= k
            else:
                allowed = (a <= j <= b) or (j >= k)
            if allowed:
                target = (-lower[j] - F(117, 100) + F(5, m*m))*scale
                target += lam*F(m-2*j, m)
                require(v[i]+min(h[(i+k)%m], h[(i+k+1)%m]) >= target)
        jump = sum(max(0, v[i-1]+v[(i+1)%m]-2*v[i]) for i in range(m))
        integral = F(sum(v), m) + F(m*jump, 8*q*q)
        bounds.append((F(2*lam, 25)-integral)/scale)
    require(min(bounds) > F(167, 1000))
    print("PASS", len(rows), "interval checks, minimum bound", min(bounds))


def reject_float(value):
    raise ValueError("expected integers")


if __name__ == "__main__":
    with gzip.open(Path(__file__).with_name("angular.json.gz"), "rt") as stream:
        verify(json.load(stream, parse_float=reject_float, parse_constant=reject_float))

