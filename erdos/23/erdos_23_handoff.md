# Erdős 23 handoff

Paused on December 20, 2026, Chicago time. **The general problem remains open.** The project contains proofs for special cases and necessary conditions on any counterexample. No counterexample was found. The results have local mathematical write-ups and reproducible checks. Independent review and priority checks are still needed before claiming new results.

## Goal and notation

[Problem 23](https://www.erdosproblems.com/23) asks whether every triangle-free simple graph on \(N\) vertices has a bipartition leaving at most \(N^2/25\) edges uncut. Write \(D_2(G)\) for the minimum number of uncut edges. A balanced complete blow-up of a five-cycle attains equality.

In the [weighted formulation](reductions.md), the weights \(w_i\) sum to one, \(A\) is adjacency and
\[
 p=\sum_{i,j}w_iw_jA_{ij},\qquad
 m=\min_{\sigma_i=\pm1}\sum_{i,j}w_iw_jA_{ij}\frac{1+\sigma_i\sigma_j}{2}.
\]
Both sums count **ordered pairs**. For uniform weights \(p=2e/N^2\) and \(m=2D_2/N^2\). The target is \(m\le b=2/25\). Rational approximation and replacing vertices by twins give equivalence with the unweighted problem.

## Where the proof stops

The missing case is an arbitrary graph of intermediate density. There is no justified reduction to regular graphs, Cayley graphs, or graphs with a small colouring. A useful test is \(p=0.28\) with no symmetry assumption. Solving one density would still leave the rest of the interval.

[Balogh, Clemen and Lidický](https://arxiv.org/abs/2103.14179) report \(D_2\le N^2/23.5\) and the desired bound outside the middle density range from 0.2486 to 0.3197. Their extended abstract is background. This project does not independently reproduce those computations. See also [Xiang's computational benchmarks](https://hexagonmath.org/2612.00911v1). Do not use the [withdrawn calculation](https://arxiv.org/abs/2606.28041v2) to close any gap.

The local results alone imply that a counterexample must have \(4/25<p<1/3\), chromatic number at least four, fractional chromatic number greater than \(17/6\), and every independent set of weight less than \(13/30\). The probability that six independent weighted draws induce a six-cycle must be strictly between \(1/1000\) and \(1/260\). These restrictions are simultaneous. No contradiction from them is known here.

## Distance work of December 21

The [squared-distance inequality](distance/README.md) \(\sum_{uv\in M}(d_B(u,v)+1)^2\le n^2\) for maximum cuts is still unproved in general. It now passes the finite test through order 12, with 2,920,513 optimum cuts at that order. It is proved for forests and partial cubes.

The [routing note](distance/routing.md) records an attempt to prove it one uncut edge at a time. Each uncut edge is sent along crossing paths, each vertex shares its weight among the edges passing through it, and every uncut edge must collect its share \(w_eq_e^2/N\). The outcome is negative and exact.

* Along shortest crossing paths such a routing exists at every maximum cut through order 12. It does not exist for a 24-vertex graph made of seven classes of three vertices and a three-vertex shortcut. Do not extrapolate from small orders here.
* Along arbitrary crossing paths, and for a 2-connected crossing graph, such a routing exists exactly when the squared-distance inequality holds. The routing language adds nothing in that form.
* The stronger pointwise bound, that the loads along each used path sum to at most \(n\), fails for a 9-vertex graph.
* Flipping balls of the crossing graph does not improve every cut above the threshold. This fails at order 11 and on the Clebsch graph.

Three inequalities in that note hold for every maximum cut. The five-layer bound and the radius-two bound are sharp on balanced pentagon blow-ups. An averaged load inequality stated there implies Erdős 23 and has no known counterexample or proof.

All of these tools are sharp at density \(2/5\). When every uncut edge has crossing distance four, the squared-distance inequality is the conjecture itself. A counterexample with fewer than \(n^2/5\) edges would satisfy \(4|M|>|B|\), so its uncut edges cannot be routed within the capacities of the crossing edges. The layer and routing arguments have slack on graphs such as the Clebsch graph. The open range needs a different mechanism.

## Verified work to build on

Start with the [project index](README.md) for the complete list, proof dependencies and reproduction commands.

* [Three colours](three-colours/README.md) works for arbitrary vertex weights. The [five-class lemma](pentagon-cover.md) handles any graph that maps to a five-cycle after removal of at most \(1/200\) of its weight. It separates the sharp example from the search.
* [Fractional colouring](fractional/README.md) reached \(17/6\). The proof draws one random independent set with inclusion probability \(6/17\) at every vertex. The checker passed all 12,154 marked eight-position graphs twice. The largest integer coefficient was \(-689137550588079792129968\).
* The [density](density/README.md), [independent set](independent/README.md) and [induced six-cycle](induced-six/README.md) checks give the limits above. The [sixteen-vertex target](sixteen/README.md) and [Vega and Andrásfai](vega/README.md) results apply to graphs of arbitrary order mapping to those targets.
* [Order 25](finite/README.md) and [all regular graphs of order 30](regular30/README.md) are checked. Irregular graphs of order 30 remain unresolved here. In an order-30 counterexample every cut would leave at least 37 uncut edges. Both maximum degree and independence number would be at most 12.
* [Every prime-order circulant](large-primes/small-primes.md) is covered, with equality only for the five-cycle. The finite check visited 21,161,147 search nodes for 32 primes from 7 through 149. Orders 2, 3 and 5 are immediate. The [large-prime theorem](large-primes/README.md) covers all finite abelian groups whose order has no prime divisor below 151. This supersedes the earlier threshold of 1,000. The angular check passed 69 intervals. Both nine-position certificates passed all 1,897 graph types. The maxima were \(-84761847835153644382382880\) for the lower range and \(-15519486923250867012485184\) for the middle range. The project files were compared byte for byte with the successful runs. A redundant second run of the nine-position checker was interrupted for the pause.
* Separate [spectral](signed-eigenvector.md) and [character-order](least-orders/README.md) arguments cover additional cases. The large-prime proof uses addition in the group and permutations of characters. These steps need replacements to extend it to arbitrary graphs.

## Recommended restart

1. Read [the extremal reduction](reductions.md) and [normalization](normalization.md). For a putative counterexample, maximize \(m\) over weights on a minimal support. A distribution on optimal cuts then gives the same expected monochromatic degree \(B\) at every vertex. Scaling adjacency by \(b/B\) fixes that value at \(b\). Keep track of the resulting fractional edge probabilities when importing identities for simple graphs.
2. Test a stronger inequality on the unrestricted \(p=0.28\) relaxation before expanding to a range of densities. The existing tests combine sampled induced graphs, cuts chosen from adjacencies to sampled roots, and nonnegative squares of conditional expectations. They still admit numerical candidate distributions. Such a distribution need not come from any actual graph.
3. One unfinished direction is to couple the optimal-cut identities with the [two-neighborhood flow bound](neighborhood-flow.md). Another is to exploit equality conditions in the semidefinite relaxation for maximum cut. For unit vectors \(u_i\) and optimal diagonal dual variables \(t_i\) in the weighted normalization, complementary slackness gives \(t_i u_i=-\sum_j w_j A_{ij}u_j\). Test whether localized versions of this relation give constraints beyond the existing average bound. Both directions are exploratory.
4. For a finite milestone, extend the [neighborhood gain recursion](neighborhood-gains.md) to irregular order 30. A vertex of degree \(d\) sees an independent neighborhood. For a vertex \(x\) outside it the initial gain is \(d_x-2|N(x)\cap N(v)|\). The regular proof uses a degree-nine incidence bound that cannot simply be reused for varying degrees.

A numerical optimum or a small solver residual proves nothing on its own. For a contradiction certificate, justify every nonnegative expectation, export rational or integer coefficients, and independently check every eligible graph type. A full solution needs an argument covering all remaining graphs or a concrete graph with a certified violation.

## Reproduction and local files

The working directory is `/Users/kuprel/quantum/erdos/23`. The proof checkers and their certificate inputs are here. They do not depend on the numerical search environment. To repeat the latest checks, run from this directory with Python 3.9 or newer and Clang or GCC.

```sh
python3 -B fractional/verify.py
python3 -B large-primes/angular.py
python3 -B large-primes/verify.py
c++ -std=c++17 -O3 large-primes/small-primes.cpp -o /tmp/check-erdos23-primes
/tmp/check-erdos23-primes
```

The [research folder](research/README.md) contains part of the exploratory code. Additional search scripts and solver states were left in a temporary directory that macOS may remove.

```text
/var/folders/85/j3gsfkfn6_x6hfzfz5vt9x0c0000gn/T/solve23.b8Zjz1XyeD
```

If that directory survives, the local Python environment is `.venv`. Read `PROGRESS8` for the search architecture, but use the thresholds in this handoff. The files `gwm.py`, `gwrefine.py` and `gw9c.pkl` concern the unrestricted spectral relaxation. The files `cmix.py` and `mix976_3.npy` concern coupled optimal cuts. For the last two proofs the search used `fracmark.py`, `efc.py`, `hband.py`, `abex.py` and `hfix.py`. The scratch files `fc8_3529z.json.gz`, `hl150zf.json.gz` and `hm150zf.json.gz` correspond to the fractional, lower and middle certificates respectively.

The user requested a pause. Resume research only on request. Keep progress tables in chat only.
