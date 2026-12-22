// Run from erdos/23/distance. The graph generator is shared with research/.
//
// Is every cut with 25|M| > n^2 improved by flipping a ball of its own crossing
// graph? A ball consists of the vertices within some crossing distance of a
// centre. Radius zero is a single flip. See routing.md for the outcome.
//
// Usage: ballflip ORDER   tests all triangle-free graphs of orders 5 to ORDER.
//        ballflip clebsch tests the Clebsch graph.
// Cuts are taken up to complementation by fixing the side of the last vertex.
#include "../research/g.hpp"
#include <cstdio>
#include <cstdlib>
#include <cstring>

// Gain in crossing edges from flipping S.
static int gain(int S, const int* across, const int* mono) {
    int z = 0;
    EACH(i, S) z += __builtin_popcount(mono[i] & ~S) - __builtin_popcount(across[i] & ~S);
    return z;
}

static bool someBallImproves(int n, const int* across, const int* mono) {
    FOR(c, n) {
        int S = bit(c);
        while (true) {
            if (gain(S, across, mono) > 0) return true;
            int T = S;
            EACH(i, S) T |= across[i];
            if (T == S) break;
            S = T;
        }
    }
    return false;
}

static int split(int n, const int* adj, int side, int* across, int* mono) {
    int m = 0;
    FOR(i, n) {
        across[i] = adj[i] & ((side & bit(i)) ? ~side : side);
        mono[i] = adj[i] ^ across[i];
        m += __builtin_popcount(mono[i]);
    }
    return m / 2;
}

static int clebsch() {
    const int n = 16, steps[5] = {1, 2, 4, 8, 15};
    int adj[16]{}, across[16], mono[16];
    FOR(x, n) for (int s : steps) adj[x] |= bit(x ^ s);
    long above = 0, stable = 0, ballStable = 0, tripleFixes = 0;
    int largest = 0;
    for (int side = 0; side < bit(n-1); ++side) {
        int m = split(n, adj, side, across, mono);
        if (25*m <= n*n) continue;
        ++above;
        bool single = false;
        FOR(z, n) if (__builtin_popcount(mono[z]) > __builtin_popcount(across[z])) single = true;
        if (single) continue;
        ++stable;
        largest = max(largest, m);
        if (someBallImproves(n, across, mono)) continue;
        ++ballStable;
        // A vertex together with two of its crossing neighbors.
        bool triple = false;
        FOR(z, n) EACH(a, across[z]) EACH(b, across[z] & (bit(a) - 1))
            if (gain(bit(z) | bit(a) | bit(b), across, mono) > 0) triple = true;
        tripleFixes += triple;
    }
    printf("Clebsch: cuts with 25|M|>256: %ld, stable under single flips: %ld (largest |M| %d), "
           "of these not improved by any ball: %ld, of these improved by a vertex and two crossing neighbors: %ld\n",
           above, stable, largest, ballStable, tripleFixes);
    return 0;
}

int main(int argc, char** argv) {
    if (argc > 1 && !strcmp(argv[1], "clebsch")) return clebsch();
    int limit = argc > 1 ? std::atoi(argv[1]) : 10;
    if (limit < 5 || limit > 11) return 2;
    for (int n = 5; n <= limit; ++n) {
        generate(n);
        long above = 0, bad = 0;
        int across[K], mono[K];
        for (const Graph& g : G[n])
            for (int side = 0; side < bit(n-1); ++side) {
                int m = split(n, g.a.data(), side, across, mono);
                if (25*m <= n*n) continue;
                ++above;
                if (!someBallImproves(n, across, mono)) ++bad;
            }
        printf("n=%d graphs=%zu cuts with 25|M|>n^2: %ld not improved by any ball: %ld\n",
               n, G[n].size(), above, bad);
    }
    return 0;
}
