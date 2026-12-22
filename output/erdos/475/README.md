# Graham’s rearrangement problem at prime 41

For every subset of the 40 nonzero residues modulo 41 there is an ordering whose
**nonempty partial sums** are pairwise distinct modulo 41. A sum may equal
zero. The empty set satisfies the condition vacuously.

This is a local, computer-assisted result for [Erdős #475](https://erdosproblemaday.com/problem/475).
It covers all 1,099,511,627,776 subsets in 27,487,816,992 orbits, including
the empty set. The same program also checks each smaller odd prime. For
2 the only sets are the empty set and the singleton. The general question
remains open. [Pham and Sauermann](https://arxiv.org/abs/2602.15797) explain
the combined result for sufficiently large primes, without a numerical
cutoff that connects it to this computation.

[Fabian Arevalo’s report](https://fabianarevalo.com/graham-rearrangement)
covers primes through 37 and sizes 28 through 40 at 41. The computation here
includes all sizes at 41, independently of any small-set theorem. I make no
claim of priority. This is a reproducible search with a separate regression
test. It has no Lean formalization or external review.

## Replay

Use a C++17 compiler with GCC or Clang built-ins. The second argument gives
the thread count. The run at 41 took 282 seconds on six threads of an Apple M3.
The first two ordering procedures covered 27,337,255,000 orbits. The final
search returned checked witnesses for the other 150,561,992.
Run these commands from this directory.

```sh
c++ -O3 -std=c++17 -pthread graham.cpp -o /tmp/graham475
/tmp/graham475 41 6
c++ -O2 -std=c++17 -pthread -fsanitize=undefined -fno-sanitize-recover=all audit.cpp -o /tmp/audit475
/tmp/audit475
python3 check_counts.py
```

The size tables and audit records for all odd primes through 41 are in
[results.txt](results.txt) and [audit.txt](audit.txt). The final column of each
size table counts orbits that needed the last search. A single undecided orbit
terminates the run with an error. The code regenerates its witnesses on demand
by replaying the search. It stores counts only.

## Why the search covers every set

Multiplying every element by the same nonzero residue multiplies every
partial sum by that residue. Validity is therefore constant on each orbit.
The program checks directly that the powers of 6 list the 40 nonzero
residues modulo 41 once each. In this order a subset is a binary word and
dilation acts by cyclic rotation.

The recursion in `Stats::enumerate` generates binary necklaces. Here is a
coverage argument. Use zero-based positions. Fix the lexicographically least
rotation of any word. Both initial bits are allowed. Suppose the first
ℓ ≥ 1 bits have least positive period d, where a length-ℓ word always has
period ℓ. Bit ℓ cannot be smaller than bit ℓ−d, since rotation by d would then
be smaller at the first difference. The recursion tries equality and, if
possible, an increase.

- Equality preserves the least period d.
- On an increase the new least period is ℓ+1. Otherwise some period e with
  d ≤ e ≤ ℓ would give bit ℓ−e equal to the new bit. For the rotation by
  e−d, its first ℓ−e bits agree with the original by periods d and e. Its
  next bit is bit ℓ−d, strictly smaller than bit ℓ−e. This contradicts
  minimality.

At full length N, d must divide N. If r = N mod d were positive, the first
and last r bits would agree. Comparing the word with its rotation by N−r
would force the suffix of length N−r to be at most the prefix of that
length. Rotation by r gives the reverse inequality. Equality makes r a
smaller period. Thus the terminal divisibility test keeps every least
rotation. As a check, the program compares the number of words at every
size with Burnside’s count and the sum of their periods with the binomial
coefficient. Rotation by j has gcd(N,j) cycles, all of length N/gcd(N,j).
A fixed subset has to be a union of such cycles.
The independent [count check](check_counts.py) partitions words by their
shortest repeating block and checks the recorded table using that method.

## Why each accepted orbit works

For a partially ordered list let S include the initial 0 and every prefix
sum, and let s be the last sum. The list currently visits each residue at
most once. The two masks in `Walk` encode the following sets modulo p.

| Mask | Meaning | After appending x | After prepending x |
|---|---|---|---|
| B = S − s | blocked appends | (B − x) ∪ {0} | B ∪ {−(s+x)} |
| F = −S | blocked prepends | F ∪ {−(s+x)} | (F − x) ∪ {0} |

Appending is legal when x is outside B, and prepending is legal when x is
outside F. The new endpoint in each case is s+x. These identities follow by
adding the new endpoint to S or replacing S by {0} ∪ (x+S). A cyclic shift of
a p-bit mask implements subtraction. Every selected element is either used
exactly once or remains in the waiting set.

**One leftover element always works.** If x remains, prepend it. The new
nonempty sums are exactly x+S, all distinct, even if one is zero. With no
element left the stronger property already holds.

The second attempt starts again in numeric order, with limited branching,
and uses the same append rule and one-leftover lemma. The last attempt builds
an explicit ordering by depth-first search and checks it from scratch against
the original subset. Exhausting a search budget cannot produce a pass.

[The audit](audit.cpp) rebuilds the first two procedures with explicit lists
and ordinary modular sums. It checks every set for the odd primes through 19
and compares orbit counts there with direct dilation. At 41 it checks 100,000
deterministic samples and all 10,701 sets missing at most three elements.
The audit samples the large run. The exhaustive conclusion rests on
[the main program](graham.cpp).
