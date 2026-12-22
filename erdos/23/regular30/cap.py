"""Bound the sum of squares of common-neighbor counts for degree 9.

All calculations are over the integers. See README.md for the proof.
"""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from gains import gain_bound, histograms


FORBIDDEN = [tuple(map(int, s)) for s in
             ("5553333333333", "55553333333", "753333333333", "755333333311111")]


def verify_forbidden(weights):
    """Rule out every triangle-free graph with maximum score at most 17."""
    steps = 0
    counts = [bin(i).count("1") for i in range(1 << len(weights))]

    def visit(rows, free, scores):
        nonlocal steps
        steps += 1
        k = len(rows)
        if k == len(weights):
            raise ValueError(f"permitted graph for {weights}: {rows}")
        a = weights[k]
        # Only these old sets can exceed the limit after adding the new vertex.
        hot = [(q, v + a - 17) for q, v in enumerate(scores) if v + a > 17]
        bit = 1 << k
        for m in free:
            # First test the consecutive pair involving the newest vertex.
            if k and weights[k-1] == a:
                diff = (rows[-1] ^ m) & ((bit >> 1) - 1)
                if m & (diff & -diff):
                    continue
            if any(2 * counts[q & m] < excess for q, excess in hot):
                continue
            new = [r | (bit if m >> j & 1 else 0) for j, r in enumerate(rows)] + [m]
            for j in range(1, k):
                if weights[j-1] != weights[j]:
                    continue
                diff = (new[j-1] ^ new[j]) & ~(3 << (j-1))
                if new[j] & (diff & -diff):
                    break
            else:
                extended = scores + [v + a - 2 * counts[q & m]
                                     for q, v in enumerate(scores)]
                visit(new, free + [q | bit for q in free if not q & m], extended)

    visit([], [0], [0])
    return steps


@lru_cache(None)
def subcounts(t, size):
    """Enumerate vectors bounded componentwise by t with the specified sum."""
    if size < 0 or size > sum(t):
        return ()
    if not t:
        return ((),)
    return tuple(prefix + (k,) for k in range(min(t[-1], size) + 1)
                 for prefix in subcounts(t[:-1], size-k))


def necessary_counts(t):
    """Check incidences from I and then edges between specified classes of H."""
    active = [i for i, m in enumerate(t) if m]
    choices = [l for l in subcounts(t, 8) if not l[0]
               and sum(max(11-2*i, 0) * l[i] for i in active) <= 26]
    if not choices:
        return False
    for p in (lambda i: int(i == 1), lambda i: max(5-i, 0), lambda i: max(4-i, 0)):
        total = sum(i * p(i) * t[i] for i in active)
        if total > 9 * max(sum(p(i) * l[i] for i in active) for l in choices):
            return False

    possible = {}
    for j in active:
        other = t[:j] + (t[j]-1,) + t[j+1:]
        possible[j] = []
        for l in subcounts(other, 9-j):
            if any(i+j > 9 and l[i] for i in active):
                continue
            if sum(max(9-2*i, 0) * l[i] for i in active) > 17:
                continue
            if j <= 4:
                reduced = []
                for i in active:
                    if i <= 4:
                        reduced.extend([9-2*i] * (other[i] - l[i]))
                    if i <= 3:
                        reduced.extend([7-2*i] * l[i])
                if 9 - 2*j + gain_bound(tuple(sorted(reduced, reverse=True))) > 17:
                    continue
            possible[j].append(l)
        if not possible[j]:
            return False
    for a in ((2,), (2, 3)):
        for b in ((6,), (7,), (5, 6), (5, 6, 7)):
            low = sum(t[i] * min(sum(l[k] for k in b) for l in possible[i])
                      for i in a if t[i])
            high = sum(t[i] * max(sum(l[k] for k in a) for l in possible[i])
                       for i in b if t[i])
            if low > high:
                return False
    return True


def verify_cap():
    for w in FORBIDDEN:
        print("Excluded", "".join(map(str, w)), "nodes", verify_forbidden(w), flush=True)

    counts = Counter()
    for t in histograms(20, 72, 9):
        counts["all"] += 1
        if sum((9-i) * max(9-2*i, 0) * m for i, m in enumerate(t)) > 20 * 17:
            continue
        if sum(i * max(11-2*i, 0) * m for i, m in enumerate(t)) > 9 * 26:
            continue
        w = tuple(9-2*i for i in range(5) for _ in range(t[i]))
        if gain_bound(w) > 17:
            continue
        counts["basic"] += 1
        if sum(i*i*m for i, m in enumerate(t)) <= 290:
            continue
        counts["above"] += 1
        if any(len(w) >= len(a) and all(x >= y for x, y in zip(w, a))
               for a in FORBIDDEN):
            continue
        counts["incidence"] += 1
        if necessary_counts(t):
            raise ValueError(f"sum-of-squares bound unproved for {t}")
    print("Degree 9 histograms", dict(counts), flush=True)
    print("PASS  Every vertex in a putative degree-9 exception satisfies the cap of 290.")


if __name__ == "__main__":
    verify_cap()
