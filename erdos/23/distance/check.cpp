// Run from erdos/23/distance. The graph generator is shared with research/.
// Enumerate all maximum cuts up to global sign, including different cuts in
// the same automorphism orbit. The sum is a conjectural strengthening.
#include "../research/g.hpp"
#include <cstdlib>
#include <stdexcept>

struct Score {
    int gamma = 0;
    int lengths = 0;
};

Score measure(const Graph& g, int side) {
    int across[K]{};
    for (int i = 0; i < g.n; ++i)
        across[i] = g.a[i] & ((side & bit(i)) ? ~side : side);

    Score score;
    for (int i = 0; i < g.n; ++i) {
        // Count each uncut edge at its higher endpoint only.
        int pending = (g.a[i] ^ across[i]) & (bit(i) - 1);
        int seen = 0, layer = bit(i);
        for (int d = 1; pending; ++d) {
            seen |= layer;
            int next = 0;
            EACH(j, layer) next |= across[j];
            layer = next & ~seen;
            if (!layer) throw std::logic_error("Unreachable endpoints");
            if (int hit = layer & pending) {
                if (d < 4 || d % 2) throw std::logic_error("Unexpected distance");
                score.gamma += __builtin_popcount(hit) * (d+1) * (d+1);
                score.lengths |= bit(d);
                pending ^= hit;
            }
        }
    }
    return score;
}

int main(int argc, char** argv) {
    int limit = argc == 1 ? 11 : std::atoi(argv[1]);
    if (limit < 2 || limit > 12) return 2;
    const int counts[] = {1,1,2,3,7,14,38,107,410,1897,12172,105071,1262180};
    for (int n = 2; n <= limit; ++n) {
        generate(n);
        if (G[n].size() != counts[n]) throw std::logic_error("Unexpected graph count");
        int optimumCuts = 0, equality = 0, fixedMixed = 0, maximum = 0, maxD = 0;
        vector<int> cut(bit(n-1));
        for (const Graph& g : G[n]) {
            int best = 0;
            // Put vertex n-1 on the zero side. Insert the lowest set bit.
            for (int s = 1; s < bit(n-1); ++s) {
                int i = __builtin_ctz(s);
                cut[s] = cut[s ^ bit(i)] + __builtin_popcount(g.a[i])
                        - 2*__builtin_popcount(g.a[i] & s);
                best = max(best, cut[s]);
            }
            int D = g.ned - best;
            if (!D) continue; // Empty sum on every optimum of a bipartite graph.
            maxD = max(maxD,D);
            bool mixed = true;
            for (int s = 0; s < bit(n-1); ++s) if (cut[s] == best) {
                ++optimumCuts;
                auto z = measure(g,s);
                if (z.gamma > n*n) {
                    cerr << "Failure at n=" << n << " mask=" << g.raw()
                         << " part=" << s << " sum=" << z.gamma << endl;
                    return 1;
                }
                mixed &= __builtin_popcount(z.lengths) > 1;
                maximum = max(maximum,z.gamma);
                equality += z.gamma == n*n;
            }
            fixedMixed += mixed;
        }
        cout << "n=" << n << " graphs=" << G[n].size()
             << " nonbipartite optimal cuts=" << optimumCuts
             << " max D=" << maxD << " max sum=" << maximum
             << " attaining n^2=" << equality << " forced mixed=" << fixedMixed << endl;
    }
}
