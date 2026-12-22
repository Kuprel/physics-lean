"""Small, exact tests of the two-neighborhood flow lemma.

Run with Python 3.10+ and the standard library. All capacities are integers
scaled by the square of the total vertex mass. This tests the lemma on
examples. It is not a proof of Erdős problem 23.
"""
from collections import deque
from itertools import combinations


def network_cut(cap, source, sink):
    residual = [row.copy() for row in cap]
    n = len(residual)
    flow = 0
    while True:
        parent = {source: source}
        queue = deque([source])
        while queue and sink not in parent:
            i = queue.popleft()
            for j, room in enumerate(residual[i]):
                if room > 0 and j not in parent:
                    parent[j] = i
                    queue.append(j)
        if sink not in parent:
            return flow, set(parent)
        path = []
        i = sink
        while i != source:
            path.append((parent[i], i))
            i = parent[i]
        amount = min(residual[i][j] for i, j in path)
        for i, j in path:
            residual[i][j] -= amount
            residual[j][i] += amount
        flow += amount


def cross(N, w, T):
    return sum(w[i]*w[j] for i in T for j in N[i] if j not in T)


def check_graph(name, N, w):
    n = len(w)
    V = set(range(n))
    assert all(i not in N[i] and N[i] <= V for i in V)
    assert all(i in N[j] and not (N[i] & N[j]) for i in V for j in N[i])
    degree = [sum(w[j] for j in N[i]) for i in V]
    edges = sum(w[i]*degree[i] for i in V)//2
    best = -1
    for u in V:
        for v in range(u+1):
            S = N[u] | N[v]
            L, R = N[u] - N[v], N[v] - N[u]
            cap = [[0]*(n+2) for _ in range(n+2)]
            for x in L:
                cap[n][x] = w[x]*degree[x]
                for y in N[x] & R:
                    cap[x][y] = 2*w[x]*w[y]
            for y in R:
                cap[y][n+1] = w[y]*degree[y]
            flow, reachable = network_cut(cap, n, n+1)
            value = sum(w[i]*degree[i] for i in S) - flow
            T = (N[u] & N[v]) | (L & reachable) | (R - reachable)
            assert cross(N, w, T) == value
            brute = max(cross(N, w, set(X)) for k in range(len(S)+1)
                        for X in combinations(S, k))
            assert brute == value, (name, u, v, value, brute)
            if value > best:
                best, witness = value, (u, v, sorted(T))
    total = sum(w)
    print(f"{name:22s}  uncut {edges-best}/{total**2}  roots and side {witness}")
    return edges-best


def examples():
    for n, steps, expected in [(5, (1, -1), 1), (13, (1, -1, 5, -5), 6)]:
        N = [{(i+j) % n for j in steps} for i in range(n)]
        assert check_graph(f"Circulant on {n}", N, [1]*n) == expected
        check_graph(f"Weighted on {n}", N, [1+(7*i % 5) for i in range(n)])
    N = [{i ^ j for j in (1, 2, 4, 8, 15)} for i in range(16)]
    assert check_graph("Clebsch", N, [1]*16) == 8
    check_graph("Weighted Clebsch", N, [1+(7*i % 5) for i in range(16)])
    pairs = list(map(set, combinations(range(5), 2)))
    N = [{j for j, Y in enumerate(pairs) if X.isdisjoint(Y)} for X in pairs]
    assert check_graph("Petersen", N, [1]*10) == 3


if __name__ == "__main__":
    examples()
