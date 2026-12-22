// Exhaustive finite verifier for Graham's distinct nonempty partial sums problem.
// Usage: c++ -O3 -std=c++17 -pthread graham.cpp -o graham && ./graham 41 5
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <stdexcept>
#include <thread>
#include <vector>
using U = uint64_t;
using namespace std;
constexpr U bit(int j) {
    return U(1) << j;
}
int first(U s) {
    return __builtin_ctzll(s);
}
int weight(U s) {
    return __builtin_popcountll(s);
}
void require(bool b, const char *what) {
    if (!b)
        throw runtime_error(what);
}
int p, n, g;
U mask, powers[64];
void init(int prime) {
    require(prime >= 3 && prime <= 61, "need an odd prime up to 61");
    p = prime;
    n = p - 1;
    mask = bit(p) - 1;
    for (g = 2; g < p; ++g) {
        U seen = 0;
        int x = 1;
        for (int i = 0; i < n; ++i) {
            powers[i] = bit(x);
            seen |= bit(x);
            x = x * g % p;
        }
        if (seen == mask - 1 && x == 1)
            return;
    }
    throw runtime_error("no primitive root");
}
// A partial ordering with *nonzero*, pairwise distinct prefix sums.
// Bit y of blocked means that appending y would revisit a vertex, including 0.
// The visited residues are encoded relative to the current endpoint.
// Unplaced elements remain in waiting. If only one remains it can be put
// FIRST: translation of the old walk preserves distinctness, and only
// nonempty prefixes are compared.
// At arbitrary sizes we also try to put elements at the *front*.
// Bit y of front means that the old prefix sums contain -y, so we cannot
// prepend y.  Prepending leaves the old endpoint differences unchanged
// except for the new starting point. Appending is symmetric.
struct Walk {
    U blocked = 1, front = 1, waiting = 0;
    int total = 0;
    Walk insert(U b) const {
        U todo = waiting | b, bad = blocked, pre = front;
        int s = total;
        while (true) {
            U append = todo & ~bad;
            U allowed = append ? append : (todo & ~pre);
            if (!allowed)
                break;
            int x = first(allowed);
            todo ^= bit(x);
            s += x;
            if (s >= p)
                s -= p;
            if (append) {
                bad = (((bad >> x) | (bad << (p - x))) & mask) | 1;
                pre |= bit(p - s);
            } else {
                pre = (((pre >> x) | (pre << (p - x))) & mask) | 1;
                bad |= bit(p - s);
            }
        }
        return {bad, pre, todo, s};
    }
};
// Second try using residues in numeric order. Each accepted step strictly
// extends a simple path, and the final step may be prepended.
bool greedy(U todo, U bad, int depth) {
    for (;;) {
        if (!(todo & (todo - 1)))
            return true;
        U allowed = todo & ~bad;
        if (!allowed)
            return false;
        int x = first(allowed);
        U next = (((bad >> x) | (bad << (p - x))) & mask) | 1;
        if (depth > 0 && (allowed & (allowed - 1)) && weight(todo) <= 7) {
            if (greedy(todo ^ bit(x), next, depth - 1))
                return true;
            allowed &= allowed - 1;
            x = first(allowed);
            next = (((bad >> x) | (bad << (p - x))) & mask) | 1;
            --depth;
        }
        todo ^= bit(x);
        bad = next;
    }
}
// Independent fallback. With the empty prefix excluded, construct an actual
// ordering from scratch. The budget only affects speed, never acceptance.
bool find_order(U left, U visited, int total, int *out, int &budget, int start) {
    if (!left)
        return true;
    if (--budget < 0)
        return false;
    U options = left;
    while (options) {
        U high = options & (~U(0) << start);
        int x = first(high ? high : options);
        options ^= bit(x);
        int y = total + x;
        if (y >= p)
            y -= p;
        if (!(visited & bit(y))) {
            *out = x;
            if (find_order(left ^ bit(x), visited | bit(y), y, out + 1, budget, start))
                return true;
            if (budget < 0)
                return false;
        }
    }
    return false;
}
bool check_order(U left, const int *a) {
    int s = 0;
    U visited = 0;
    while (left) {
        int x = *a++;
        if (x <= 0 || x >= p || !(left & bit(x)))
            return false;
        left ^= bit(x);
        s = (s + x) % p;
        if (visited & bit(s))
            return false;
        visited |= bit(s);
    }
    return true;
}
void fallback(U set) {
    int order[64] = {};
    for (int i = 0; i < 128; ++i) {
        int budget = i < 8 ? 100 : (i < 64 ? 2000 : 100000);
        int start = 1 + (i * 13 + i / 7) % n;
        if (find_order(set, 0, 0, order, budget, start)) {
            require(check_order(set, order), "bad fallback witness");
            return;
        }
    }
    fprintf(stderr, "Undecided mask %llu\n", (unsigned long long)set);
    throw runtime_error("undecided case");
}
struct Prefix {
    int length, period;
    U word, set;
    Walk walk;
};
vector<Prefix> jobs;
struct Stats {
    U count[64] = {}, byperiod[64] = {}, repaired[64] = {};
    void test(int period, U set, Walk w) {
        int t = weight(set);
        ++count[t];
        byperiod[t] += period;
        if (w.waiting & (w.waiting - 1)) {
            if (!greedy(set, 1, 3)) {
                fallback(set);
                ++repaired[t];
            }
        }
    }
    // Binary necklaces. Powers of g in exponent order turn dilation into
    // rotation. Extend each prenecklace by copying the period or, when
    // that bit is 0, by using 1 and resetting the period to the new length.
    void enumerate(int length, int period, U word, U set, Walk w, bool split = false) {
        if (split && length == min(n, 16)) {
            jobs.push_back({length, period, word, set, w});
            return;
        }
        if (length == n) {
            if (n % period == 0)
                test(period, set, w);
            return;
        }
        bool repeat_one = (length != 0 && (word & bit(length - period)));
        if (!repeat_one)
            enumerate(length + 1, period, word, set, w, split);
        U b = powers[length];
        enumerate(length + 1, repeat_one ? period : length + 1, word | bit(length), set | b,
                  w.insert(b), split);
    }
};
U choose(int a, int b) {
    if (b < 0 || b > a)
        return 0;
    U c = 1;
    for (int i = 1; i <= min(b, a - b); ++i)
        c = c * (a - i + 1) / i;
    return c;
}
U burnside(int k) {
    U s = 0;
    for (int i = 0; i < n; ++i) {
        int d = gcd(n, i), length = n / d;
        if (k % length == 0)
            s += choose(d, k / length);
    }
    require(s % n == 0, "Burnside nonintegral");
    return s / n;
}
#ifndef GRAHAM_TEST
int main(int argc, char **argv) {
    init(argc > 1 ? atoi(argv[1]) : 41);
    int threads = argc > 2 ? atoi(argv[2]) : 4;
    require(threads >= 1 && threads <= 64, "invalid thread count");
    int pos[] = {1, p - 1}, neg[] = {1, 1}, fail[] = {1, 2, p - 2};
    require(check_order(bit(1) | bit(p - 1), pos) && !check_order(bit(1) | bit(p - 1), neg),
            "witness control");
    if (p >= 5)
        require(!check_order(bit(1) | bit(2) | bit(p - 2), fail), "collision control");
    using Clock = chrono::steady_clock;
    auto begin = Clock::now();
    Stats root;
    root.enumerate(0, 1, 0, 0, {}, true);
    printf("p=%d generator=%d jobs=%zu threads=%d\n", p, g, jobs.size(), threads);
    fflush(stdout);
    atomic<size_t> next{0}, done{0};
    vector<Stats> stats(threads);
    vector<thread> pool;
    for (int i = 0; i < threads; ++i)
        pool.emplace_back([&, i] {
            for (;;) {
                size_t j = next++;
                if (j >= jobs.size())
                    return;
                auto x = jobs[j];
                stats[i].enumerate(x.length, x.period, x.word, x.set, x.walk);
                size_t d = ++done;
                if (d % 500 == 0) {
                    fprintf(stderr, "%zu/%zu prefixes after %.2f s\n", d, jobs.size(),
                            chrono::duration<double>(Clock::now() - begin).count());
                }
            }
        });
    for (auto &th : pool)
        th.join();
    U total = 0, covered = 0, fixed = 0;
    printf("size orbits subsets fallback\n");
    for (int i = 0; i <= n; ++i) {
        U cnt = 0, w = 0, r = 0;
        for (auto &s : stats) {
            cnt += s.count[i];
            w += s.byperiod[i];
            r += s.repaired[i];
        }
        require(cnt == burnside(i) && w == choose(n, i), "layer counts fail");
        printf("%d %llu %llu %llu\n", i, (unsigned long long)cnt, (unsigned long long)w,
               (unsigned long long)r);
        total += cnt;
        covered += w;
        fixed += r;
    }
    require(covered == bit(n), "coverage failure");
    printf("PASS p=%d orbits=%llu subsets=%llu fallback=%llu seconds=%.3f\n", p,
           (unsigned long long)total, (unsigned long long)covered, (unsigned long long)fixed,
           chrono::duration<double>(Clock::now() - begin).count());
}
#endif
