// Run from erdos/23/distance. The graph generator is shared with research/.
//
// Numerical test of the shortest-path routing criterion in routing.md, on every
// maximum cut of every triangle-free graph of one order.
//
// For a maximum cut with crossing graph B and uncut edges M, each uncut edge e is
// routed fractionally along the shortest B-paths between its endpoints. Write
// q_e for the number of vertices on such a path, theta_e > 0 for a multiplier and
//   L(x)  = sum_e theta_e P_e[x on the path],
//   nu_e  = E_{P ~ e} sum_{x on P} 1/L(x).
// The sum of theta_e nu_e is the number of vertices met by the paths. A routing
// with nu_e >= q_e^2/(n theta_e) for every e therefore certifies
//   sum_e q_e^2 <= n^2.
// The program starts from the uniform routing and applies the multiplicative
// update that increases sum_x log L(x). It tries theta = 1 first and then
// theta_e = q_e. It stops as soon as the current routing is a certificate.
// The arithmetic is floating point with tolerance 1e-9, so this is a test and
// not a proof. Equality cases pass only through the tolerance.
//
// Usage: routing ORDER [MAXIT]. MAXIT = 0 tests the uniform routing alone.
// Order 12 needs about 4 GB of memory for the generator.
#include "../research/g.hpp"
#include <cstdio>
#include <cstdlib>

static int n;
static int across[K];
static vector<int> pathMask, pathEdge;
static vector<double> flow, value;

// Collect every shortest B-path from v back to u as a vertex mask.
static void collect(int x, int u, const int* dist, int mask, int e) {
    mask |= bit(x);
    if (x == u) { pathMask.push_back(mask); pathEdge.push_back(e); return; }
    EACH(y, across[x]) if (dist[y] == dist[x] - 1) collect(y, u, dist, mask, e);
}

struct Result { bool certified; double ratio; };

static Result route(const vector<int>& q, bool byLength, int maxit) {
    int E = q.size(), P = pathMask.size();
    vector<double> theta(E), need(E), nu(E);
    vector<int> count(E, 0);
    FOR(e, E) {
        theta[e] = byLength ? q[e] : 1.0;
        need[e] = double(q[e]) * q[e] / (n * theta[e]);
    }
    FOR(p, P) count[pathEdge[p]]++;
    flow.assign(P, 0); value.assign(P, 0);
    FOR(p, P) flow[p] = 1.0 / count[pathEdge[p]];
    double load[K], price[K];
    Result r{false, 0};
    for (int it = 0;; ++it) {
        FOR(x, n) load[x] = 0;
        FOR(p, P) { double a = flow[p] * theta[pathEdge[p]]; EACH(x, pathMask[p]) load[x] += a; }
        FOR(x, n) price[x] = load[x] > 0 ? 1 / load[x] : 0;
        FOR(e, E) nu[e] = 0;
        FOR(p, P) {
            double a = 0; EACH(x, pathMask[p]) a += price[x];
            value[p] = a; nu[pathEdge[p]] += flow[p] * a;
        }
        r.ratio = 1e9;
        FOR(e, E) r.ratio = min(r.ratio, nu[e] / need[e]);
        if (r.ratio >= 1 - 1e-9) { r.certified = true; return r; }
        if (it >= maxit) return r;
        FOR(p, P) flow[p] *= value[p] / nu[pathEdge[p]];
    }
}

int main(int argc, char** argv) {
    if (argc < 2) return 2;
    n = std::atoi(argv[1]);
    int maxit = argc > 2 ? std::atoi(argv[2]) : 200000;
    if (n < 2 || n > 12) return 2;
    const long counts[] = {1,1,2,3,7,14,38,107,410,1897,12172,105071,1262180};
    generate(n);
    if ((long)G[n].size() != counts[n]) { fprintf(stderr, "Unexpected graph count\n"); return 3; }
    long cuts = 0, plain = 0, byLength = 0, failed = 0, maximum = 0;
    vector<int> cut(bit(n-1));
    for (const Graph& g : G[n]) {
        int best = 0;
        // Put vertex n-1 on the zero side. Insert the lowest set bit.
        for (int s = 1; s < bit(n-1); ++s) {
            int i = __builtin_ctz(s);
            cut[s] = cut[s ^ bit(i)] + __builtin_popcount(g.a[i]) - 2*__builtin_popcount(g.a[i] & s);
            best = max(best, cut[s]);
        }
        if (g.ned == best) continue;
        for (int s = 0; s < bit(n-1); ++s) if (cut[s] == best) {
            ++cuts;
            FOR(i, n) across[i] = g.a[i] & ((s & bit(i)) ? ~s : s);
            pathMask.clear(); pathEdge.clear();
            vector<int> q; long gamma = 0;
            FOR(u, n) {
                // Take each uncut edge at its higher endpoint.
                int pending = (g.a[u] ^ across[u]) & (bit(u) - 1);
                if (!pending) continue;
                int dist[K]; FOR(x, n) dist[x] = -1;
                dist[u] = 0;
                int layer = bit(u), seen = 0;
                for (int d = 1; layer; ++d) {
                    seen |= layer;
                    int next = 0; EACH(j, layer) next |= across[j];
                    layer = next & ~seen;
                    EACH(j, layer) dist[j] = d;
                }
                EACH(v, pending) {
                    if (dist[v] < 4 || dist[v] % 2) { fprintf(stderr, "Unexpected distance\n"); return 4; }
                    int e = q.size();
                    q.push_back(dist[v] + 1);
                    gamma += (dist[v] + 1) * (dist[v] + 1);
                    collect(v, u, dist, 0, e);
                }
            }
            maximum = max(maximum, gamma);
            if (gamma > n*n) { printf("Squared-distance inequality fails, mask=%llu part=%d\n", (unsigned long long)g.raw(), s); return 1; }
            Result a = route(q, false, maxit);
            if (a.certified) { ++plain; continue; }
            Result b = route(q, true, maxit);
            if (b.certified) { ++byLength; continue; }
            ++failed;
            printf("No certificate found, mask=%llu part=%d ratios %.9f %.9f\n", (unsigned long long)g.raw(), s, a.ratio, b.ratio);
        }
    }
    printf("n=%d graphs=%zu nonbipartite optimal cuts=%ld max sum=%ld certified with unit multipliers=%ld only with length multipliers=%ld without certificate=%ld\n",
           n, G[n].size(), cuts, maximum, plain, byLength, failed);
    return 0;
}
