"""Integer checks for neighborhood-gains.md. Python 3.9 or newer."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb


@lru_cache(None)
def gain_bound(weights):
    """Lower bound on max(sum_Q weights - 2 e(Q)) for triangle-free graphs.

    weights is a decreasing tuple of strictly positive integers.
    """
    if not weights:
        return 0
    if len(weights) == 1:
        return weights[0]
    # One may ignore the last vertex, or pick only the first vertex.
    best = max(weights[0], gain_bound(weights[:-1]))
    counts = Counter(weights)
    values = list(counts)
    for a in values:
        # Mark one vertex of weight a and enumerate possible neighbor counts.
        counts[a] -= 1
        worst = sum(weights)  # upper bound valid for every configuration
        for sizes in product(*(range(counts[b] + 1) for b in values)):
            adjacent = sum(b * k for b, k in zip(values, sizes))
            if max(adjacent, a) >= worst:
                continue
            reduced = []
            for b, k in zip(values, sizes):
                reduced.extend([b] * (counts[b] - k))
                if b > 2:
                    reduced.extend([b - 2] * k)
            include = a + gain_bound(tuple(sorted(reduced, reverse=True)))
            worst = min(worst, max(adjacent, include))
            if worst <= best:
                break  # this choice of a cannot improve the lower bound
        counts[a] += 1
        best = max(best, worst)
    return best


def histograms(total, first_moment, max_value):
    """All count vectors t with sum t_i = total and sum i*t_i = first_moment."""
    if not 0 <= first_moment <= total * max_value:
        return
    if max_value == 0:
        yield (total,)
        return
    for last in range(min(total, first_moment // max_value) + 1):
        for rest in histograms(total - last, first_moment - max_value * last,
                               max_value - 1):
            yield rest + (last,)


def survivors(n, d):
    """Return filter counts for a hypothetical regular counterexample."""
    assert n * d % 2 == 0 and 0 <= d < n
    limit = n * d // 2 - (n * n // 25 + 1)
    if d % 2 == 0:
        limit -= limit % 2
    spare = limit - d * d
    outside = n - d - 1
    passed = [0] * 4
    for t in histograms(outside, d * (d - 1), d):
        passed[0] += 1
        if sum((d - i) * max(d - 2*i, 0) * c
               for i, c in enumerate(t)) > spare * outside:
            continue
        passed[1] += 1
        if sum(i * max(d + 2 - 2*i, 0) * c
               for i, c in enumerate(t)) > (spare + d) * d:
            continue
        passed[2] += 1
        weights = tuple(d - 2*i for i, c in enumerate(t)
                        if d > 2*i for _ in range(c))
        if gain_bound(weights) > spare:
            continue
        passed[3] += 1
    return passed


def main():
    # Check the independent histogram generator against stars and bars.
    for n in range(8):
        for d in range(6):
            count = sum(1 for k in range(n*d + 1) for t in histograms(n, k, d))
            assert count == comb(n + d, d)
    print('degree   histograms   first   second   remaining')
    for d in range(5, 9):
        counts = survivors(30, d)
        print(f'{d:6d} {counts[0]:12d} {counts[1]:7d} {counts[2]:8d} {counts[3]:11d}')
        if counts[-1] != 0:
            raise ValueError('inconclusive')
    print('PASS  Every regular triangle-free graph on 30 vertices of degree at most 8')
    print('has a cut leaving at most 36 edges. Degrees 0 to 4 use random signs.')


if __name__ == '__main__':
    main()

