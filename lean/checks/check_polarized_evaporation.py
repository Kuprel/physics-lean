"""Finite checks for polarized finite packets. Python 3, standard library only."""

from collections import Counter
from itertools import combinations, product
from math import comb, exp, isclose, log, sqrt


def mul(a, b, h, modulus):
    """Polynomial multiplication modulo a binary irreducible polynomial."""
    z = 0
    while b:
        if b & 1:
            z ^= a
        a <<= 1
        if a >> h:
            a ^= modulus
        b >>= 1
    return z


def evaluate(coeffs, node, h, modulus):
    y = 0
    for c in reversed(coeffs):
        y = mul(y, node, h, modulus) ^ c
    return y


def field_check(h, modulus):
    x, visited = 1, set()
    for _ in range((1 << h) - 1):
        visited.add(x)
        x = mul(2, x, h, modulus)
    assert x == 1 and len(visited) == (1 << h) - 1


def small_block():
    # A small instance with a tighter count of touched symbols than the
    # worst-case asymptotic rule. One packet touches just one GF(16) value.
    # Four nodes, one random coefficient, two payload coefficients.
    field_check(4, 0b10011)
    length, weight, d = 8, 2, 3
    choices = list(combinations(range(length), weight))
    words = {}
    for a in range(d):
        for index, ones in enumerate(choices):
            payload = len(choices) * a + index
            for mask in range(16):
                coeffs = (mask, payload % 16, payload // 16)
                values = [evaluate(coeffs, x, 4, 0b10011) for x in range(4)]
                word = tuple(4 * (i in ones) + ((values[i // 2] >> (2*(i%2))) & 3)
                             for i in range(length))
                assert word not in words
                words[word] = a
    assert Counter(words.values()) == {a: len(choices)*16 for a in range(d)}
    for i in range(length):
        # Distinct complements kill every off-diagonal term for all inputs.
        assert len({w[:i] + w[i+1:] for w in words}) == len(words)
        hist = Counter((a, w[i]) for w, a in words.items())
        for a, value in product(range(d), range(8)):
            assert hist[a, value] == 4 * comb(length-1, weight-(value >> 2))
    print(f"Small block passed. {len(words)} distinct terms, all {length} single-packet traces.")


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            top = row.bit_length()
            if top not in pivots:
                pivots[top] = row
                break
            row ^= pivots[top]
    return len(pivots)


def padded_block():
    # Actual parameter choice in the proof. All pairs of the 179 packets.
    length = 179
    bits = 2 * length
    h = bits.bit_length()
    n = (bits+h-1)//h
    t = n//8
    modulus = (1 << 9) | (1 << 4) | 1
    assert (h, n, t, h*n-bits) == (9, 40, 5, 2)
    field_check(h, modulus)
    rows = [0]*(h*n)
    for b in range(t*h):
        c = [0]*t
        c[b//h] = 1 << (b % h)
        for a in range(n):
            value = evaluate(c, a, h, modulus)
            for j in range(h):
                rows[h*a+j] |= ((value >> j) & 1) << b
    checked = 0
    for i, j in combinations(range(length), 2):
        coordinates = [2*i, 2*i+1, 2*j, 2*j+1]
        # The retained bits and padding are jointly uniform over the masks.
        seen = [rows[x] for x in coordinates] + rows[bits:]
        assert rank(seen) == len(seen)
        assert n - len({x//h for x in coordinates}) >= n-t
        checked += 1
    print(f"Padded block passed. {checked} packet pairs have full projection rank.")


def check_schedule(n, b):
    assert b**3 <= n < (b+1)**3
    tail = b*b + n % b
    assert (n - tail) % b == 0
    smallest_slack = float("inf")
    biggest_bias = 0
    visits = 0
    S = n
    while S:
        last = S == tail
        length = tail if last else b
        m = length//(2 if last else 3)
        p = 1/(2 if last else 3)
        f = m/length
        delta = 1/(4*S) if last else log(2)/(4*sqrt(S))
        for v in range(length, 0, -1):
            s = S-length+v
            lo, hi = max(0, m-(length-v)), min(v, m)
            # The mass is affine and the Gibbs probability monotone in r.
            # For each y, check both endpoints of its allowed r interval.
            for y in (0, 1):
                left, right = max(lo, y), min(hi, v-1+y)
                if left > right:
                    continue
                for r in {left, right}:
                    x = 2*sqrt(s) + (r-f*v)*delta
                    e = 2*(sqrt(s)-sqrt(s-1)) + (y-f)*delta
                    after = 2*sqrt(s-1) + (r-y-f*(v-1))*delta
                    assert e > 0 and isclose(x, e+after, rel_tol=1e-13)
                    if s == 1:
                        assert after == 0
                    if v == 1:
                        assert after == 2*sqrt(s-1)
                    slack = x*x/s - log(8)
                    bias = abs(1/(1+exp(2*x*delta)) - p)
                    assert slack >= 0 and bias <= 2/b
                    smallest_slack = min(smallest_slack, slack)
                    biggest_bias = max(biggest_bias, bias)
                    visits += 1
        S -= length
    print(f"n={n} passed. {visits} energy checks, min area slack/packet "
          f"{smallest_slack:.6g}, max Gibbs bias {biggest_bias:.6g}.")


if __name__ == "__main__":
    small_block()
    padded_block()
    for size in (3, 9, 25, 64):
        check_schedule(size**3, size)
        check_schedule((size+1)**3-1, size)
