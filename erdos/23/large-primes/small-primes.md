# Every circulant of prime order

**Corollary.** Every triangle-free circulant of prime order \(n\) has a bipartition leaving at most \(n^2/25\) uncut edges. The bound is strict except for the five-cycle.

For \(n\ge151\), apply the [large-prime theorem](README.md). At orders two and three a triangle-free circulant is bipartite. At order five the only possibilities are the empty graph and a five-cycle.

Here is an exhaustive check of the 32 intervening primes \(7\le n\le149\). The [C++ checker](small-primes.cpp) uses integer arithmetic. Run it with Clang or GCC, using a compiler that supports unsigned 128-bit integers.

```sh
c++ -std=c++17 -O3 small-primes.cpp -o /tmp/check-erdos23-primes
/tmp/check-erdos23-primes
```

## Cuts

Write \(|a|_n=\min(a\bmod n,(-a)\bmod n)\) and \(h=(n-1)/2\). Describe a circulant by a set \(T\subseteq\{1,\dots,h\}\) of distances, so the permitted differences are \(\pm T\). There are \(n|T|\) edges. If \(25|T|<2n\), fair independent signs suffice by expectation.

For \(1\le i\le h\), multiply the vertices by \(i\) modulo \(n\). Put \(0,\ldots,h-1\) in the first part and all other residues in the second. Among the \(n\) edges of distance \(j\) exactly \(2|ij|_n\) cross this cut. Indeed, shifting an interval of size \(h\) by \(d\) with \(1\le d\le h\) gives symmetric difference of size \(2d\). Thus we need only find an \(i\) with
\[
 \sum_{j\in T}(n-2|ij|_n)<\left\lceil\frac{n^2}{25}\right\rceil .
 \tag{1}
\]
The right side rounds up strictly since \(n\) is prime and \(n>5\).

## Exhaustive search

Triangle-freeness says that no three signed distances sum to zero, with repetitions allowed. Once a distance \(j\) is chosen, both \(|2j|_n\) and \(|j/2|_n\) are forbidden, with division taken in the field of residues. For two distinct chosen distances \(a,j\), both \(|a+j|_n\) and \(|a-j|_n\) are forbidden. These exclusions cover all patterns of repeated and distinct distances, since \(3j\ne0\bmod n\).

Each nonzero multiplier acts by a permutation on the distance pairs and preserves both the graph up to isomorphism and the family of cuts. Among the images of a nonempty \(T\), retain the one whose increasing list is lexicographically least. Its first element is one. The empty graph already satisfies the conclusion.

In `search`, `chosen` is a known initial segment and `available` contains the possible larger entries. Each branch takes a different least new entry, then removes the forbidden distances above. Three facts justify all pruning.

* If multiplying the known segment by the inverse of one of its members yields a lexicographically smaller sorted list, no extension can be the least image. Adding the images of later members can only decrease the sorted prefix of that length.
* If the number of possible members is too small, the fair-sign bound applies to every extension.
* The program greedily matches some remaining options in pairs that cannot both be chosen because they would give a triangle with a known distance. Count each such pair at most once. For each multiplier its contribution to (1) is at most the larger of its two costs. Include the cost of every unmatched option, since costs are nonnegative. If any of these upper bounds is below the right side of (1), that same cut works for every extension.

At every unpruned node the program also tests the possibility of stopping at the current segment. Hence a failure of both cut rules would reach the explicit failure branch. The program completes all 21,161,147 search nodes without a failure. This proves the corollary. \(\square\)

