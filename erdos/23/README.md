# Erdős problem 23

**Several cases are proved here.** The general conjecture remains unresolved.

For every triangle-free simple graph on N vertices, show that a bipartition leaves at most N²/25 edges with both ends in the same part.

## Results

- [All 3-colourable triangle-free graphs, at every order](three-colours/README.md). The conclusion includes arbitrary weights and a characterization of equality. The proof uses the [five-class lemma](pentagon-cover.md) and a [seven-vertex integer check](three-colours/verify.py).
- [Every triangle-free graph with fractional chromatic number at most 17/6](fractional/README.md). This includes arbitrary weights and characterizes equality. For example, vertices may receive six colours each from a palette of seventeen, with disjoint sets on adjacent vertices.
- [Every graph homomorphic to an Andrásfai or Vega graph](vega/README.md), including arbitrary weights. The proof also shows that a maximal counterexample would need a list of 6, 9 or 12 positions with restricted independent sets and neighborhoods.
- [Every graph mapping to any triangle-free target on at most 16 vertices](sixteen/README.md). The result allows arbitrary weights, covers subgraphs of blow-ups of every order and characterizes equality.
- [A necessary interval for induced six-cycles](induced-six/README.md). In a counterexample, six independent draws must induce a cycle with probability strictly between 1/1000 and 1/260. This covers every triangle-free graph without an induced six-cycle.
- [Triangle-free graphs with at least N²/6 edges](density/README.md). Two integer certificates give a proof with arbitrary weights and characterize equality.
- [Every triangle-free circulant of prime order](large-primes/small-primes.md). The only equality case is the five-cycle. A finite check covers 32 primes between 7 and 149, and the following theorem covers every prime from 151 onward.
- [Triangle-free Cayley graphs on finite abelian groups of order divisible only by primes greater than 150](large-primes/README.md). The bound is strict. The proof combines angular cuts, growth of sets of similar neighborhoods and two nine-vertex certificates.
- [All triangle-free Cayley graphs on vectors modulo five](mod-five/README.md). A Fourier proof uses a [three-dimensional check](mod-five/verify.cpp), valid for every dimension of the original graph.
- [Every finite abelian Cayley graph with a least character of order five](order-five/README.md), under the triangle-free hypothesis. This includes groups with factors of other orders. A [rational checker](order-five/verify.py) verifies 80 squares and 32 quotient cases.
- [Triangle-free Cayley graphs on finite abelian groups with a least character of order three or six](mod-six.md). The bound is strict. Together with the sign case this covers products of binary and ternary vector spaces.
- [All triangle-free Cayley graphs on finite abelian groups with a least character of order seven, eight or nine](least-orders/README.md). A [rational checker](least-orders/verify.py) verifies 141 squares. The bound is strict and covers all groups of exponent dividing eight or nine together with the sign and cube-root cases.
- [All triangle-free Cayley graphs on vectors modulo seven](mod-seven/README.md). Counting a random plane and its translate gives a strict inequality in every dimension.
- [A spectral cut with at most N²/27 uncut edges](signed-eigenvector.md) for regular triangle-free graphs with a least eigenvector made of signs. This includes triangle-free Cayley graphs of products of cyclic groups of orders two and four.
- [A spectral cut with at most 3N²/80 uncut edges](third-roots.md) for regular triangle-free graphs with a least eigenvector taking cube roots of unity as values. This uses a sharp trace inequality for three positive semidefinite matrices.
- [A cut controlled by five-cycles](few-five-cycles.md). This proves the conjecture when there are at most N⁵/224000 pentagons and gives N²/32 when there are none.
- [All regular triangle-free graphs on 30 vertices](regular30/README.md). The proof combines [local gains](neighborhood-gains.md), an [incidence check](regular30/cap.py) and [three exact certificates](regular30/check.py).
- [Neighborhood majority cut](few-four-cycles.md). An elementary proof for all triangle-free graphs without four-cycles, with a quantitative extension to graphs containing some four-cycles.
- [Strongly regular graphs](strongly-regular.md). A direct proof of a known case with an explicit cut in the dense range.
- [All orders with an independent set covering at least 13/30 of the vertices](independent/README.md), including weighted graphs. The [integer checker](independent/verify.py) verifies all 12,154 marked eight-vertex types.
- [Proof for N = 25](finite/README.md) with a [certificate](finite/N25.json) and [standalone integer checker](finite/verify.py). This proves a known finite case by an independent route.
- [Reductions and the sharp example](reductions.md).
- [Normalizing an extremal counterexample](normalization.md).
- [Distances in a maximum cut](distance/README.md). Two separating functions suffice, and a [stronger squared-distance inequality](distance/partial-cubes.md) holds if the crossing components are partial cubes. A C++ check tests that inequality for all maximum cuts through order 12.
- [Routing uncut edges through the crossing graph](distance/routing.md). This note proves no new case. It gives a routing criterion for the squared-distance inequality and three inequalities valid at every maximum cut. Examples of orders 9 and 24 show where the natural forms of the criterion fail, and with arbitrary paths the criterion is equivalent to the inequality.
- [An exact flow formula for cuts supported on two neighborhoods](neighborhood-flow.md), with [examples](verify_flow.py).

To reproduce the exact checks on Python 3.9 or newer, run

```sh
python3 -B three-colours/verify.py
python3 -B fractional/verify.py
python3 -B density/verify.py
python3 -B induced-six/verify.py
python3 -B vega/verify.py
python3 -B sixteen/verify.py
python3 -B order-five/verify.py
python3 -B order6.py
python3 -B least-orders/verify.py
python3 -B large-primes/angular.py
python3 -B large-primes/verify.py
python3 regular30/check.py
python3 independent/verify.py
python3 finite/verify.py
```

For the finite prime check and the calculations for vectors modulo five and seven, use C++17 with Clang or GCC. The modulo seven check also needs Python 3.9 or newer.

```sh
c++ -std=c++17 -O3 large-primes/small-primes.cpp -o /tmp/check-erdos23-primes
/tmp/check-erdos23-primes
c++ -std=c++17 -O3 mod-five/verify.cpp -o /tmp/check-erdos23-f5
/tmp/check-erdos23-f5
python3 -B mod-seven/verify.py
```

## Background

- [Problem statement and status](https://www.erdosproblems.com/23)
- [Balogh, Clemen and Lidický, Max Cuts in Triangle-free Graphs](https://arxiv.org/abs/2103.14179)
- [Xiang, computational benchmarks and barriers](https://hexagonmath.org/2612.00911v1)
- [Withdrawn computation](https://arxiv.org/abs/2606.28041v2)

## Exploratory code

The test program in `research/` enumerates small triangle-free graphs, their automorphisms and the orbits of a pair of additional vertices relative to a smaller induced graph. This code is independent of the finite proof checker.

```sh
cd research
clang++ -std=c++17 -O3 test.cpp -o /tmp/check23 && /tmp/check23
```
