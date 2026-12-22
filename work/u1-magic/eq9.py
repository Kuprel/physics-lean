"""The nine-input equality case found by search.c at N = 10 is the composed
five-qubit protocol: one input of the five-qubit code is replaced by the
output of a second five-qubit round (5 + 4 = 9 inputs).  This script computes
the composition from the six-vertex wheel W5; compare its values with
`./evalt t 30e 391 121 3c1 242 184 218 32a 2af 1db` (reference vertex 0).
Valid states need t <= 1/sqrt(3).
"""
import itertools
from proto import stabilizer

corners = list(itertools.product([1, -1], repeat=3))


def bestF(adj, N, ref, mags):
    """Max over corner patterns of (|W_X|+|W_Y|+|W_Z|)/W_I with input i at
    Bloch magnitude mags[i] per axis."""
    ins = [i for i in range(N) if i != ref]
    elems = list(stabilizer(adj, N))
    best = -1
    for pat in itertools.product(range(8), repeat=len(ins)):
        signs = {i: corners[p] for i, p in zip(ins, pat)}
        out = [0.0] * 4
        for c, lab in elems:
            v = c
            for i in ins:
                if lab[i]:
                    v *= mags[i] * signs[i][lab[i] - 1]
            out[lab[ref]] += v
        if out[0] > 1e-12:
            best = max(best, (abs(out[1]) + abs(out[2]) + abs(out[3])) / out[0])
    return best


adj5 = [0] * 6
for i in range(1, 6):
    for u, v in ((0, i), (i, 1 + (i % 5))):
        adj5[u] |= 1 << v
        adj5[v] |= 1 << u

if __name__ == "__main__":
    for t in [0.30, 0.3779644730092272, 0.45, 0.5, 0.55]:
        F5 = bestF(adj5, 6, 0, {i: t for i in range(1, 6)})
        Fc = bestF(adj5, 6, 0, {1: t, 2: t, 3: t, 4: t, 5: F5 / 3})
        print(f"t={t:.4f} one round={F5:.10f} composition={Fc:.10f}")
