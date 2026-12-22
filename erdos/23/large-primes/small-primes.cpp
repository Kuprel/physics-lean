// Erdős 23. Verify the semicircle cut criterion at each prime from 7 to 149.
// C++17 with a 128-bit unsigned type, as provided by Clang and GCC.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

namespace {
using Bits = __uint128_t;

// The nonzero residues modulo n come in pairs {+i,-i}, 1 <= i <= n/2.
Bits bit(int i) { return Bits(1) << (i-1); }
int first(Bits s) {  // only called for a nonempty set
    auto a = static_cast<std::uint64_t>(s);
    return a ? 1+__builtin_ctzll(a) : 65+__builtin_ctzll(s>>64);
}
int count(Bits s) {
    return __builtin_popcountll(s)+__builtin_popcountll(s>>64);
}

constexpr int limit = 149;
constexpr int M = limit/2;
static_assert(M <= 128 && M*limit < 65536);
int n, h, target;
int inverse[M+1], product[M+1][M+1];
std::uint16_t cost[M+1][M];
Bits conflict[M+1][M+1];
long long nodes;

int norm(int i) {
    int j = std::abs(i)%n;
    return std::min(j,n-j);
}

// A dilation already makes the known initial segment lexicographically
// smaller. Extra residues in the image can only decrease its sorted prefix.
bool smaller(Bits chosen, int a) {
    Bits image = 0;
    for (Bits s=chosen; s; s&=s-1) image |= bit(product[a][first(s)]);
    Bits difference = image^chosen;
    return difference && (image & bit(first(difference)));
}

void search(Bits chosen, Bits available) {
    ++nodes;
    // Even the largest possible extension has a good random cut.
    if (25*count(chosen|available) < 2*n) return;
    for (Bits s=chosen; s; s&=s-1)
        if (smaller(chosen,inverse[first(s)])) return;

    std::uint16_t bound[M] = {};
    for (Bits s=chosen; s; s&=s-1) {
        int j = first(s);
        for (int i=0; i<M; ++i) bound[i] += cost[j][i];
    }
    // Check the possibility that the final set is exactly 'chosen'.
    if (25*count(chosen) >= 2*n && *std::min_element(bound,bound+h) >= target) {
        std::printf("Unresolved set at prime %d", n);
        for (Bits s=chosen; s; s&=s-1) std::printf(" %d", first(s));
        std::puts("");
        std::exit(1);
    }

    // Greedily pair mutually incompatible options. A pair contributes
    // at most the larger of its costs, separately for every dilation.
    int k = count(chosen);
    Bits left = available;
    while (left) {
        int j = first(left);
        left &= left-1;
        int mate = 0;  // the zero row of cost is all zero
        for (Bits s=chosen; s && !mate; s&=s-1) {
            Bits choices = left & conflict[j][first(s)];
            if (choices) mate = first(choices);
        }
        if (mate) left ^= bit(mate);
        ++k;
        for (int i=0; i<M; ++i) bound[i] += std::max(cost[j][i],cost[mate][i]);
    }
    if (25*k < 2*n || *std::min_element(bound,bound+h) < target) return;

    // Branch on the least added element, keeping all legal larger options.
    while (available) {
        int j = first(available);
        available &= available-1;
        Bits next = available & ~conflict[j][j];
        for (Bits s=chosen; s && next; s&=s-1)
            next &= ~conflict[j][first(s)];
        search(chosen|bit(j), next);
        if (25*count(chosen|available) < 2*n) return;
    }
}

void check() {
    h = n/2;
    target = (n*n+24)/25;
    for (int i=1; i<=h; ++i) for (int j=1; j<=h; ++j) {
        int a = product[i][j] = norm(i*j);
        if (a==1) inverse[i] = j;
        cost[i][j-1] = n-2*a;
        if (i==j) conflict[i][i] = bit(norm(2*i)) | bit(i%2 ? (n-i)/2 : i/2);
        else conflict[i][j] = bit(norm(i+j)) | bit(norm(i-j));
    }
    Bits all = ~Bits(0) >> (128-h);
    search(bit(1), all & ~bit(1) & ~conflict[1][1]);
}
} // namespace

int main() {
    int primes = 0;
    for (n=7; n<=limit; n+=2) {
        bool prime = true;
        for (int i=2; i*i<=n; ++i) if (n%i==0) prime=false;
        if (prime) {
            check();
            ++primes;
        }
    }
    std::printf("PASS  %d primes, %lld search nodes\n", primes, nodes);
}

