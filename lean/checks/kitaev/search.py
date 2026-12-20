"""Optional search for a local inequality, checked with check_kitaev.py.

Run with Python 3.10+ and Clarabel, NumPy and SciPy. Endpoints are in
units of 1/100000. The output path must be new. Search cost grows rapidly.
"""

import argparse
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory

import clarabel
import numpy as np
import scipy.sparse as sp

from check_kitaev import DEN, check


def sign(x, y):
    """Sign in W(x) W(y) = sign(x,y) W(x xor y) for ordered real words."""
    # Common f generators square to -1. Count inversions for other signs.
    odd_bits = (4 ** ((x.bit_length()+1)//2) - 1) * 2 // 3
    swaps = (x & y & odd_bits).bit_count()
    while x:
        x >>= 1
        swaps += (x & y).bit_count()
    return (-1)**swaps


def words(n):
    a, b = [], []
    for u in range(1, 4**n):
        if sign(u, u) != 1:
            continue
        if u.bit_count() % 2 == 0:
            if u < 4**(n-1):
                b.append(u)
        elif u & 3:
            # One representative per translated word. Keep b_0 absent.
            w = u << (2*(u & 1))
            if w >> (2*n-2) in (0, 3):
                a.append(w)
    return a, b


def operators(n, a, b):
    """Build the two affine maps for the linear and cubic charge terms."""
    # In increasing generator order b_j b_(j+1) f_j has a minus sign.
    linear = [(1 << (2*j), 1) for j in range(n)]
    cubic = [(7 << (2*j), -1) for j in range(n-1)]
    d = 1 << (n-1)
    size = d*(d+1)//2

    @lru_cache(None)
    def vectorize(word):
        # Clarabel packs the upper triangle of each symmetric parity block
        # by columns, with off-diagonal entries multiplied by sqrt(2).
        indices, values = [], []
        for state in range(2*d):
            parity = state.bit_count() % 2
            v, coeff = state, 1
            for k in reversed(range(word.bit_length())):
                if word & (1 << k):
                    site, f = divmod(k, 2)
                    x = 1 << site
                    power = (v & (x-1)).bit_count() + f * (not v & x)
                    coeff *= (-1)**power
                    v ^= x
            row, col = v//2, state//2
            if row <= col:
                indices.append(parity*size + col*(col+1)//2 + row)
                values.append(coeff * (1 if col == row else np.sqrt(2)))
        return indices, np.array(values)

    def matrix(terms, coboundary):
        i, j, values = [], [], []

        def add(col, word, factor):
            idx, val = vectorize(word)
            i.extend(idx)
            j.extend([col]*len(idx))
            values.extend(factor*val)

        for col, w in enumerate(a):
            for u, s in terms:
                if (u & w).bit_count() % 2:
                    add(col, u ^ w, s * sign(u, w))
        if coboundary:
            for col, w in enumerate(b, len(a)):
                add(col, w, 1)
                add(col, w << 2, -1)
        return sp.coo_matrix((values, (i, j)), shape=(2*size, len(a)+len(b))).tocsc()

    identity = np.zeros(2*size)
    identity[vectorize(0)[0]] = 1
    return matrix(linear, False), matrix(cubic, True), identity


def optimize(n, matrix, fixed, identity, reg, tol):
    # Maximize the margin, with a small optional quadratic penalty.
    c = sp.hstack([-matrix, identity[:, None]], format="csc")
    cost = np.zeros(c.shape[1])
    cost[-1] = -1
    penalty = sp.diags([reg]*(len(cost)-1) + [0.0], format="csc")
    settings = clarabel.DefaultSettings()
    settings.max_threads = 2
    settings.verbose = False
    settings.max_iter = 60
    settings.tol_gap_abs = settings.tol_gap_rel = settings.tol_feas = tol
    cones = [clarabel.PSDTriangleConeT(1 << (n-1)) for _ in range(2)]
    sol = clarabel.DefaultSolver(penalty, cost, c, fixed, cones, settings).solve()
    if sol.x[-1] <= 0:
        raise ValueError(f"No positive candidate ({sol.status}, margin {sol.x[-1]})")
    return np.array(sol.x[:-1]), sol.x[-1]


def search(n, lo, hi):
    if not (n >= 3 and 0 <= lo < hi <= DEN//2):
        raise ValueError("Invalid range or block length")
    a, b = words(n)
    s, t, eye = operators(n, a, b)
    # Fix the first A coefficient to one and divide the higher-endpoint
    # inequality by alpha. Rescale B and the margin after optimization.
    alpha = hi/DEN
    h = s*((1-alpha)/alpha) + t
    v, upper = optimize(n, h[:, 1:], h[:, 0].toarray().ravel(), eye,
                        1e-9 if n >= 7 else 0, 1e-9)
    y = np.r_[1.0, v[:len(a)-1]]
    right = alpha*v[len(a)-1:]
    fixed = ((1-lo/DEN)*s + (lo/DEN)*t)[:, :len(a)] @ y
    left, lower = optimize(n, t[:, len(a):], fixed, eye, 1e-10, 1e-8)
    scale = 10**13
    margin = int(scale * min(lower, alpha*upper) * 0.85)
    yield f"{n} {lo} {hi} {scale} {margin}"
    for mask, coeff in zip(a, y):
        yield f"A {mask:x} {round(scale*coeff)}"
    for mask, p, q in zip(b, left, right):
        yield f"B {mask:x} {round(scale*p)} {round(scale*q)}"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("sites", "lo", "hi"):
        parser.add_argument(name, type=int)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.output.exists():
        parser.error("choose a new output path")
    candidate = "\n".join(search(args.sites, args.lo, args.hi)) + "\n"
    with TemporaryDirectory() as directory:
        temp = Path(directory) / "candidate.txt"
        temp.write_text(candidate)
        check(temp)
    with args.output.open("x") as out:
        out.write(candidate)
