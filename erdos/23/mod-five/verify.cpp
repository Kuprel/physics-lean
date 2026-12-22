// Verify an inequality for every symmetric sum-free subset of F_5^3.
// Standard C++17. Compile with c++ -std=c++17 -O3 verify.cpp -o verify
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

namespace {
using Set = std::uint64_t;  // one bit for each nonzero pair {v, -v}
using Vector = std::array<int, 3>;

int plus5[125][125], times5[5][125], determinant[125][125][125];
Set mask[125];

int encode(Vector a) {
    return a[0] % 5 + 5*(a[1] % 5) + 25*(a[2] % 5);
}

void initialize() {
    Vector v[125];
    for (int i = 0; i < 125; ++i) v[i] = {i%5, i/5%5, i/25};
    for (int i = 0; i < 125; ++i) {
        auto [a,b,c] = v[i];
        for (int t = 0; t < 5; ++t) times5[t][i] = encode({t*a,t*b,t*c});
        for (int j = 0; j < 125; ++j) {
            auto [d,e,f] = v[j];
            plus5[i][j] = encode({a+d,b+e,c+f});
            for (int k = 0; k < 125; ++k) {
                auto [g,h,l] = v[k];
                int det = a*(e*l-f*h) + b*(f*g-d*l) + c*(d*h-e*g);
                determinant[i][j][k] = (det%5 + 5)%5;
            }
        }
    }
    int count = 0;
    for (int i = 1; i < 125; ++i) {
        if (i < times5[4][i]) mask[i] = mask[times5[4][i]] = Set(1) << count++;
    }
    if (count != 62 || mask[0] != 0) throw std::logic_error("pair encoding");
}

std::vector<int> members(Set s) {
    std::vector<int> v;
    for (int i = 1; i < 125; ++i) if (mask[i] & s) v.push_back(i);
    return v;
}

bool sum_free(Set s) {
    auto v = members(s);
    for (int x : v) for (int y : v)
        if (s & mask[plus5[x][y]]) return false;
    return true;
}

// Cramer's rule expresses the members in a basis (x,y,z).
Set coordinates(const std::vector<int>& v, int x, int y, int z) {
    static const int inverse[] = {0,1,3,2,4};
    int det = determinant[x][y][z];
    if (!det) throw std::logic_error("singular basis");
    int r = inverse[det];
    Set u = 0;
    for (int w : v)
        u |= mask[encode({r*determinant[w][y][z], r*determinant[x][w][z],
                          r*determinant[x][y][w]})];
    return u;
}

// Only invertible changes of basis are used to identify two sets.
// The score, the number of pairs summing to 2x, reduces tied choices.
Set representative(Set s) {
    auto v = members(s);
    if (v.size() == 2) return mask[1];
    int score[125] = {};
    for (int x : v) for (int y : v)
        if (s & mask[plus5[times5[2][x]][times5[4][y]]]) ++score[x];
    std::sort(v.begin(), v.end(), [&](int x,int y){ return score[x] < score[y]; });
    Set best = ~Set(0);
    for (int x : v) {
        if (score[x] > score[v[0]]) break;
        for (int y : v) {
            if (mask[x] == mask[y]) continue;
            if (score[y] > score[v[2]]) break;
            int limit = 126;
            for (int z : v) {
                if (score[z] > limit) break;
                if (!determinant[x][y][z]) continue;
                limit = score[z];
                best = std::min(best, coordinates(v,x,y,z));
            }
            if (limit == 126) {
                // The set spans a plane. Complete its basis with any third vector.
                int z = 1;
                while (!determinant[x][y][z]) ++z;
                best = std::min(best, coordinates(v,x,y,z));
            }
        }
    }
    if (best == ~Set(0)) throw std::logic_error("missing basis");
    return best;
}

// Counts are for ordered linearly independent tuples. The common
// denominator is D = 124 * 120 * 100. An ordered pair has 100 completions.
long long check(Set s) {
    const long long D = 124*120*100;
    auto v = members(s);
    long long singles = v.size()*120*100, pairs = 0, triples = 0;
    long long ap = 0, energy = 0, mixed = 0;
    for (int x : v) for (int y : v) {
        if (mask[x] == mask[y] || mask[times5[2][x]] == mask[y]) continue;
        pairs += 100;
        int u = plus5[x][y];
        if (s & mask[times5[2][u]]) ap += 100;
        for (int z : v) {
            if (!determinant[x][y][z]) continue;
            ++triples;
            int w = plus5[u][z];
            if (s & mask[w]) ++energy;
            if (s & mask[times5[2][w]]) ++mixed;
        }
    }
    return 17500*energy + 1000*mixed - 130*ap + 8*D
           - 290*singles + 4950*pairs - 23250*triples;
}
} // namespace

int main() {
    initialize();
    std::set<Set> types{0};
    long long minimum = check(0);
    int count = 0;
    while (!types.empty()) {
        std::set<Set> next;
        for (Set s : types) {
            ++count;
            if (!sum_free(s)) throw std::logic_error("invalid set");
            minimum = std::min(minimum, check(s));
            for (int x = 1; x < 125; ++x) {
                if (x > times5[4][x] || (s & mask[x])) continue;
                Set t = s | mask[x];
                if (sum_free(t)) next.insert(representative(t));
            }
        }
        types.swap(next);
    }
    std::cout << "Types checked " << count << "\nMinimum " << minimum << '\n';
    if (minimum <= 0) return 1;
    std::cout << "PASS\n";
}
