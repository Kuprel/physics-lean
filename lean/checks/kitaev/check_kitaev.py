#!/usr/bin/env python3
"""Check the local matrix certificates in docs/KitaevLimit.md with Python integers."""

from fractions import Fraction
from pathlib import Path

DEN = 100000


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def zero(d):
    return [[0] * d for _ in range(d)]


def add_word(matrix, indices, coefficient):
    """Act on every bit string with a word in b_j and f_j = i c_j.

    An even index 2j means Z...ZX on site j. An odd index 2j+1
    means Z...Z(iY). Apply the rightmost factor first.
    """
    for col in range(len(matrix)):
        state, value = col, coefficient
        for k in reversed(indices):
            j, f = divmod(k, 2)
            if bin(state & ((1 << j) - 1)).count("1") % 2:
                value = -value
            if f and not (state & (1 << j)):
                value = -value
            state ^= 1 << j
        matrix[state][col] += value


def symmetric(H):
    return all(H[i][j] == H[j][i] for i in range(len(H)) for j in range(i))


def positive_definite(H):
    """Sylvester's criterion by fraction-free symmetric elimination."""
    require(symmetric(H), "matrix is not symmetric")
    prev, d = 1, len(H)
    for k in range(d):
        pivot = H[k][k]
        require(pivot > 0, f"nonpositive leading principal minor {k+1}")
        for i in range(k+1, d):
            for j in range(i, d):
                v, rem = divmod(pivot * H[i][j] - H[k][i] * H[k][j], prev)
                require(rem == 0, "inexact division")
                H[i][j] = v
        prev = pivot


def check(path):
    lines = path.read_text().splitlines()
    n, lo, hi, scale, margin = map(int, lines[0].split())
    require(0 <= lo < hi <= DEN // 2 and n >= 3, "invalid interval or length")
    require(0 < margin < scale, "invalid margin")
    d = 1 << n
    A, B = zero(d), [zero(d), zero(d)]
    size = 0
    for line in lines[1:]:
        kind, mask, *data = line.split()
        w = int(mask, 16)
        require(0 < w < d*d, "word extends beyond block")
        word = [i for i in range(2*n) if w & (1 << i)]
        if kind == "A":
            require(len(word) % 2 == 1, "A needs odd words")
            # The two omitted boundary cubics must anticommute with each word.
            require(0 not in word, "overlap with incoming cubic")
            require((w >> (2*n-2)) in (0, 3), "odd overlap with outgoing cubic")
            (a,) = map(int, data)
            add_word(A, word, a)
            size += abs(a)
        else:
            require(kind == "B" and len(data) == 2, "malformed row")
            require(len(word) % 2 == 0 and max(word) < 2*n-2, "bad B word")
            for bmat, coeff in zip(B, map(int, data)):
                add_word(bmat, word, coeff)
    require(size > 0 and symmetric(A), "bad A")
    for t, bmat in zip((lo, hi), B):
        require(symmetric(bmat), "bad B")
        Q = zero(d)
        for j in range(n):
            add_word(Q, [2*j], DEN-t)
            if j+1 < n:
                add_word(Q, [2*j, 2*j+2, 2*j+1], t)
        require(symmetric(Q), "bad charge")
        # B acts on sites 0,...,n-2 with identity on the last.
        # Moving that identity to site 0 implements the translate.
        qa = [[sum(q * A[k][j] for k, q in enumerate(row) if q)
               for j in range(d)] for row in Q]
        P = zero(d)
        for i in range(d):
            for j in range(d):
                shift = bmat[i >> 1][j >> 1] if (i ^ j) % 2 == 0 else 0
                P[i][j] = qa[i][j] + qa[j][i] + 2*DEN * (
                    bmat[i][j] - shift - (margin if i == j else 0))
        # Even words preserve the parity of a bit string. Verify the
        # resulting block decomposition before using the smaller minors.
        even = [i for i in range(d) if bin(i).count("1") % 2 == 0]
        odd = [i for i in range(d) if bin(i).count("1") % 2 == 1]
        require(symmetric(P), "bad matrix")
        require(all(P[i][j] == 0 for i in even for j in odd), "mixed parity")
        for indices in (even, odd):
            positive_definite([[P[i][j] for j in indices] for i in indices])
    bound = Fraction(margin**2, 2*(2*n-1)*size**2)
    print(f"{n} sites, endpoints {lo}/{DEN} and {hi}/{DEN} passed. Energy density >= {bound}")
    return lo, hi


if __name__ == "__main__":
    end = 43900
    for file in sorted(Path(__file__).parent.glob("kitaev_[0-9]*.txt")):
        lo, hi = check(file)
        require(lo <= end < hi, "gap or redundant certificate")
        end = hi
    require(end >= 45700, "incomplete certificate range")
