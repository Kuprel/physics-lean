// Regression tests for graham.cpp. Uses ordinary sums and an explicit
// ordered list to reconstruct and validate the two-ended bitset walk.
#define GRAHAM_TEST
#include "graham.cpp"
#undef GRAHAM_TEST
#include <random>
#include <iostream>

using List = vector<int>;

U bits(const List &a) {
    U result = 0;
    for (int x : a) {
        require(x > 0 && x < p && !(result & bit(x)), "not a subset");
        result |= bit(x);
    }
    return result;
}

bool simple(const List &a, bool include_empty) {
    bool seen[64] = {};
    seen[0] = include_empty;
    int sum = 0;
    for (int x : a) {
        sum = (sum + x) % p;
        if (seen[sum])
            return false;
        seen[sum] = true;
    }
    return true;
}

// Rebuild the first path using ordinary ordered lists, without bit rotations.
void exercise(U set) {
    Walk w;
    List placed, waiting;
    for (int k = 0; k < n; ++k) {
        if (!(powers[k] & set))
            continue;
        w = w.insert(powers[k]);
        waiting.push_back(first(powers[k]));
        sort(waiting.begin(), waiting.end());
        for (;;) {
            auto locate = [&](bool prepend) {
                return find_if(waiting.begin(), waiting.end(), [&](int x) {
                    List trial = placed;
                    trial.insert(prepend ? trial.begin() : trial.end(), x);
                    return simple(trial, true);
                });
            };
            auto it = locate(false);
            bool prepend = it == waiting.end();
            if (prepend)
                it = locate(true);
            if (it == waiting.end())
                break;
            placed.insert(prepend ? placed.begin() : placed.end(), *it);
            waiting.erase(it);
        }
        require(w.waiting == bits(waiting), "incorrect waiting set");
        int s = accumulate(placed.begin(), placed.end(), 0) % p;
        U pre = 1, post = bit((p - s) % p);
        int q = 0;
        for (int x : placed) {
            q = (q + x) % p;
            pre |= bit((p - q) % p);
            post |= bit((p + q - s) % p);
        }
        require(w.total == s && w.front == pre && w.blocked == post, "incorrect masks");
    }
    require((bits(placed) | bits(waiting)) == set && !(bits(placed) & bits(waiting)),
            "incorrect partition");
    if (waiting.size() <= 1) {
        placed.insert(placed.begin(), waiting.begin(), waiting.end());
        require(bits(placed) == set && simple(placed, false), "bad inferred ordering");
    }
}

// Independent version of the second search, with explicit sums for each path.
bool second(U left, U visited, int sum, int depth, List &order) {
    if (weight(left) <= 1) {
        if (left)
            order.insert(order.begin(), first(left));
        return true;
    }
    int options[64], count = 0;
    for (int x = 1; x < p; ++x)
        if ((left & bit(x)) && !(visited & bit((sum + x) % p)))
            options[count++] = x;
    bool two = (depth > 0 && count > 1 && weight(left) <= 7);
    for (int i = 0; i < min(count, two ? 2 : 1); ++i) {
        int x = options[i], y = (sum + x) % p;
        order.push_back(x);
        if (second(left ^ bit(x), visited | bit(y), y, depth - two, order))
            return true;
        order.pop_back();
    }
    return false;
}

void test_set(U set) {
    exercise(set);
    List order;
    bool result = second(set, 1, 0, 3, order);
    require(result == greedy(set, 1, 3), "second search disagreement");
    if (result)
        require(bits(order) == set && simple(order, false), "second search witness");
    else
        fallback(set);
}

// Enumerate all unscaled sets for comparison at small primes. Group each by
// its least numeric mask after direct multiplication by every nonzero scalar.
void independent_counts() {
    Stats census;
    census.enumerate(0, 1, 0, 0, {});
    U orbit[64] = {};
    for (U set = 0; set <= mask - 1; set += 2) {
        test_set(set);
        bool least = true;
        for (int a = 2; a < p && least; ++a) {
            U other = 0;
            for (int x = 1; x < p; ++x)
                if (set & bit(x))
                    other |= bit((a * x) % p);
            if (other < set)
                least = false;
        }
        if (least)
            ++orbit[weight(set)];
    }
    for (int k = 0; k <= n; ++k)
        require(orbit[k] == census.count[k], "direct orbit count mismatch");
    cout << "PASS p=" << p << " all " << bit(n) << " sets and direct counts\n";
}

int main() {
    for (int prime : {3, 5, 7, 11, 13, 17, 19}) {
        init(prime);
        independent_counts();
    }
    init(41);
    mt19937_64 draw(475);
    for (int i = 0; i < 100000; ++i)
        test_set(draw() & (mask - 1));
    // All sets missing at most three elements, including the full set.
    int dense = 0;
    for (int x = 0; x < p; ++x)
        for (int y = (x ? x + 1 : 0); y < p; ++y)
            for (int z = (y ? y + 1 : 0); z < p; ++z) {
                test_set((mask - 1) & ~(bit(x) | bit(y) | bit(z)));
                ++dense;
            }
    require(dense == 10701, "dense coverage mismatch");
    cout << "PASS p=41 sample=100000 dense=" << dense << "\n";
}
