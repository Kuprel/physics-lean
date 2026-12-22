"""Prototype and validation for the U1 search.

Vertex 0 of a graph on N vertices is the reference (output) qubit, vertices
1..N-1 are the n = N-1 inputs.  Input i carries the corner state
rho = (I + t(sx X + sy Y + sz Z))/2 with signs s_i.  The output is
sigma = tr_inputs[(I_0 (x) rho_1 (x) ... ) |G><G|].  The protocol beats the
five-qubit threshold iff (|W_X|+|W_Y|+|W_Z|)/W_I > 3t for t = 1/sqrt 7.
"""
import itertools, math, random
import numpy as np

T = 1 / math.sqrt(7)
I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)
PAULI = {0: I2, 1: X, 2: Y, 3: Z}


def popcount(x):
    return bin(x).count("1")


def stabilizer(adj, N):
    """Yield (sign, labels) for every element of the graph state's stabilizer.
    labels[v] in {0:I, 1:X, 2:Y, 3:Z}; Hermitian Pauli convention."""
    for a in range(1 << N):
        z = 0
        for v in range(N):
            if a >> v & 1:
                z ^= adj[v]
        # edges inside a and odd-degree vertices inside a
        edges = 0
        odd = 0
        for v in range(N):
            if a >> v & 1:
                d = popcount(adj[v] & a)
                edges += d
                odd += d & 1
        edges //= 2
        sign = (-1) ** ((edges + odd // 2) % 2)
        labels = []
        for v in range(N):
            xv, zv = a >> v & 1, z >> v & 1
            labels.append({(0, 0): 0, (1, 0): 1, (1, 1): 2, (0, 1): 3}[(xv, zv)])
        yield sign, labels


def bloch_formula(adj, N, signs):
    """signs[i] = (sx, sy, sz) for input vertex i (1..N-1)."""
    W = [0.0, 0.0, 0.0, 0.0]
    for c, lab in stabilizer(adj, N):
        val = c
        for i in range(1, N):
            if lab[i]:
                val *= T * signs[i][lab[i] - 1]
        W[lab[0]] += val
    return W


def graph_state(adj, N):
    # qubit v is tensor factor v (most significant first)
    dim = 1 << N
    psi = np.ones(dim, dtype=complex) / math.sqrt(dim)
    for idx in range(dim):
        bits = [(idx >> (N - 1 - v)) & 1 for v in range(N)]
        ph = 0
        for u in range(N):
            for v in range(u + 1, N):
                if adj[u] >> v & 1:
                    ph += bits[u] * bits[v]
        psi[idx] *= (-1) ** ph
    return psi


def bloch_direct(adj, N, signs):
    psi = graph_state(adj, N)
    rho = np.outer(psi, psi.conj())
    op = I2
    for i in range(1, N):
        sx, sy, sz = signs[i]
        r = (I2 + T * (sx * X + sy * Y + sz * Z)) / 2
        op = np.kron(op, r)
    M = op @ rho
    M = M.reshape(2, 1 << (N - 1), 2, 1 << (N - 1))
    sigma = np.einsum('ajbj->ab', M)
    return [np.trace(sigma @ PAULI[q]).real for q in range(4)]


def check_random(trials=30):
    for _ in range(trials):
        N = random.randint(2, 6)
        adj = [0] * N
        for u in range(N):
            for v in range(u + 1, N):
                if random.random() < 0.5:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
        signs = {i: tuple(random.choice([1, -1]) for _ in range(3)) for i in range(1, N)}
        Wf = bloch_formula(adj, N, signs)
        Wd = bloch_direct(adj, N, signs)
        # formula is unnormalized by 2^N / 2
        scale = Wd[0] / Wf[0] if abs(Wf[0]) > 1e-12 else None
        ok = all(abs(Wd[q] - scale * Wf[q]) < 1e-9 for q in range(4)) if scale else True
        if not ok:
            print("MISMATCH", N, adj, signs, Wf, Wd)
            return False
    print("random checks ok")
    return True


def best(adj, N):
    """Max over all 8^n corner patterns of (|WX|+|WY|+|WZ|)/WI."""
    corners = list(itertools.product([1, -1], repeat=3))
    elems = list(stabilizer(adj, N))
    bestF, arg = -1, None
    for pat in itertools.product(range(8), repeat=N - 1):
        signs = {i: corners[pat[i - 1]] for i in range(1, N)}
        W = [0.0] * 4
        for c, lab in elems:
            val = c
            for i in range(1, N):
                if lab[i]:
                    val *= T * signs[i][lab[i] - 1]
            W[lab[0]] += val
        if W[0] > 1e-12:
            F = (abs(W[1]) + abs(W[2]) + abs(W[3])) / W[0]
            if F > bestF:
                bestF, arg = F, pat
    return bestF, arg


if __name__ == "__main__":
    random.seed(1)
    check_random()
    # hexacode-like 6-vertex graph: the [[5,1,3]] code's encoder state is the
    # 6-qubit state LC-equivalent to the wheel W5 (centre = reference).
    N = 6
    adj = [0] * N
    def edge(u, v):
        adj[u] |= 1 << v; adj[v] |= 1 << u
    for i in range(1, 6):
        edge(0, i)
        edge(i, 1 + (i % 5))
    F, pat = best(adj, N)
    print("wheel W5 best F", F, "3t =", 3 * T, "pattern", pat)
