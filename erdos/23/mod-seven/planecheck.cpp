// Exact minimum of linear vertex and pair scores over independent subsets
// of the 49-point plane. The Python caller checks the signed 64-bit bounds.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using Mask = std::uint64_t;
using Cost = std::int64_t;
using Permutation = std::array<int,49>;
struct Score {
    Cost vertex;
    std::array<Cost,24> pairs;
    Cost best = 0;  // empty subset
};

constexpr Mask bit(int i) { return Mask(1) << i; }
constexpr Mask full = bit(49)-1;
int pop(Mask x) { return __builtin_popcountll(x); }
int first(Mask x) { return __builtin_ctzll(x); }
int point(int x, int y) { return x%7 + 7*(y%7); }
int plus(int i, int j) { return point(i%7+j%7, i/7+j/7); }

std::array<Mask,7> left{};
std::array<int,24> directions{};
std::array<Mask,49> neighbors{};
std::vector<Permutation> symmetry;
std::vector<Score> rules;

// Subtract a plane point from every member of the subset.
// Rotate each seven-bit row first, then rotate the seven rows.
Mask translate(Mask set, int j) {
    int x = j%7, y = 7*(j/7);
    Mask a = ((set & left[x]) << (7-x)) | ((set & ~left[x]) >> x);
    return (a >> y) | ((a & (bit(y)-1)) << (49-y));
}

Mask image(Mask set, const Permutation& p) {
    Mask a = 0;
    for (Mask t=set; t; t &= t-1) a |= bit(p[first(t)]);
    return a;
}

void setup(Mask T) {
    symmetry.clear();
    for (int i=0; i<49; ++i) {
        neighbors[i] = 0;
        for (Mask t=T; t; t &= t-1) neighbors[i] |= bit(plus(i,first(t)));
    }
    for (int a=0; a<7; ++a) for (int b=0; b<7; ++b)
    for (int c=0; c<7; ++c) for (int d=0; d<7; ++d) {
        if ((a*d-b*c)%7 == 0) continue;
        Permutation p{};
        for (int j=0; j<49; ++j)
            p[j] = point(a*(j%7)+b*(j/7), c*(j%7)+d*(j/7));
        if (image(T,p)==T) symmetry.push_back(p);
    }
}

bool earlier(Mask subset, Mask target) {
    for (Mask t=subset; t; t &= t-1)
        if (translate(subset,first(t)) < target) return true;
    return false;
}

void examine(Mask subset) {
    if (earlier(subset,subset)) return;
    for (const auto& p : symmetry)
        if (earlier(image(subset,p),subset)) return;
    std::array<int,24> counts{};
    for (int j=0; j<24; ++j)
        counts[j] = pop(subset & translate(subset,directions[j]));
    int n = pop(subset);
    for (auto& rule : rules) {
        Cost value = n*rule.vertex;
        for (int j=0; j<24; ++j) value += counts[j]*rule.pairs[j];
        rule.best = std::min(rule.best,value);
    }
}

void search(Mask subset, Mask available) {
    examine(subset);
    while (available) {
        int i = first(available);
        available &= available-1;
        search(subset | bit(i),available & ~neighbors[i]);
    }
}

int main() {
    for (int i=0; i<7; ++i)
        for (int j=0; j<49; ++j) if (j%7 < i) left[i] |= bit(j);
    int k = 0;
    for (int i=1; i<49; ++i)
        if (i < point(7-i%7,7-i/7)) directions.at(k++) = i;
    if (k != 24) throw std::logic_error("direction count");
    Mask T;
    int num;
    while (std::cin >> T >> num) {
        if (T > full || (T & 1) || num <= 0) return 1;
        rules.assign(num,Score{});
        for (auto& rule : rules) {
            std::cin >> rule.vertex;
            for (auto& c : rule.pairs) std::cin >> c;
            if (!std::cin) return 1;
        }
        setup(T);
        // Every nonempty independent set has a translate containing 0.
        search(1,full & ~Mask(1) & ~T);
        for (auto& rule : rules) std::cout << rule.best << '\n';
    }
}

