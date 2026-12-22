# U1: search for a stabilizer protocol that beats the five-qubit threshold

Claude, 21 December 2026. **U1 is not solved.** This folder holds an
exhaustive search over all stabilizer protocols with at most 9 noisy inputs
and a heuristic search up to 15 inputs. None beats the five-qubit code at its
threshold.

## The question in computable form

U1 (`UnsolvedTargets.magicStateThreshold`) asks for an (m+1)-qubit Clifford U
such that, after U acts on m+1 copies of ρ = (I + (X+Y+Z)/√7)/2 and qubits
1..m are projected on |0⟩, the remaining qubit σ has tr σ > 0 and
√7 tr((X+Y+Z)σ) > 3 tr σ. Each axis carries t = 1/√7 here, which is the
five-qubit threshold ε₅ = (7−√21)/14.

Every such protocol is a stabilizer code with one logical qubit, a syndrome
and a Clifford decoder. By channel–state duality it is an (n+1)-qubit
stabilizer state ψ with one reference qubit, and the output is
tr over the inputs of (ρ^⊗n ⊗ I)|ψ⟩⟨ψ| (up to a transpose). Every stabilizer
state is a graph state up to local Cliffords. A local Clifford on an input
turns ρ into one of the 8 "corner" states (I + t(±X±Y±Z))/2, and one on the
reference only permutes and flips the output axes. So the question is
whether, for some graph G on N = n+1 vertices, some reference vertex and
some corner per input,

    |W_X| + |W_Y| + |W_Z| > 3t · W_I,

where W_Q sums sign(g)·∏ tr(ρ_i g_i) over stabilizer elements g of the graph
state whose reference letter is Q. Corners are (T or T') × Pauli twist, and
the Pauli twists modulo the stabilizer are exactly the syndromes, so for each
(graph, reference, reflection pattern) all syndromes come out of one
Walsh–Hadamard transform over the code stabilizer group. Graphs need only
be taken up to local complementation (LC) and isomorphism, and only
connected ones matter (a disconnected part is a smaller protocol).

## Files

| File | Content |
|---|---|
| `proto.py` | Python reference: the stabilizer signs of a graph state, the formula for W_Q, and a check against direct density-matrix simulation (random graphs up to 6 vertices, all corner patterns). |
| `lcgen.c` | LC orbit representatives of connected graphs, level by level (if v is not a cut vertex then (G*u)−v = (G−v)*u, so rep(H)+v reaches every orbit). Own isomorphism test: colour refinement plus exact backtracking; no external libraries. |
| `search.c` | Exhaustive search. Exact arithmetic in ℤ[√7]: W·7^(n/2) = P + Q√7 with integers, so "strictly better" and "equal" are decided exactly. Mode 1 enumerates all labelled graphs (validation). |
| `anneal.c` | Simulated annealing over connected graphs and reflection patterns for larger N (doubles). |
| `evalt.c` | Best value of one graph (reference vertex 0) at any per-axis Bloch value t. |
| `eq9.py` | Shows that the nine-input equality case is the composed five-qubit protocol. |
| `zy.py` | Separate: gradient search for a four-party violation of the quantum Zhang–Yeung inequality (U2). |

Build: `cc -O2 -o lcgen lcgen.c`, `cc -O2 -o search search.c -lm`, etc.
Run: `./lcgen 10 lc/lc_` (N = 10 needs about 0.6 GB and several minutes),
then `./search lc/lc_9.txt`. Bash, not zsh, for loops over argument lists.

## Validation

- `proto.py`: formula = direct simulation on random graphs; the wheel W5
  (the [[5,1,3]] code, centre as output) gives exactly 3t.
- `lcgen`: orbit counts 1, 1, 2, 4, 11, 26, 101, 440, 3132 for N = 2..10 and
  connected-graph totals 1, 2, 6, 21, 112, 853, 11117, 261080, 11716571, both
  equal to the published sequences.
- `search` mode 1 (all labelled connected graphs, no LC reduction) gives the
  same maxima as the LC representatives for N = 4, 5, 6.
- `anneal` finds the exhaustive maxima at N = 7, 8, 9.

## Results (best value of (|W_X|+|W_Y|+|W_Z|)/W_I; threshold 3t = 1.1338934190)

| inputs n | method | best | strictly better | equal to 3t |
|---|---|---|---|---|
| 1 | exhaustive | 3t (the qubit passes through) | 0 | 4 |
| 2 | exhaustive | 0.911438 | 0 | 0 |
| 3 | exhaustive | 1.030583 | 0 | 0 |
| 4 | exhaustive | 1.082547 | 0 | 0 |
| 5 | exhaustive | 3t (five-qubit code) | 0 | 12 |
| 6 | exhaustive | 1.113138 | 0 | 0 |
| 7 | exhaustive | 1.125091 | 0 | 0 |
| 8 | exhaustive | 1.129208 | 0 | 0 |
| 9 | exhaustive (3132 orbits, 4.1·10⁹ cases) | 3t | 0 | 20 |
| 10–15 | annealing | ≤ 1.133798 | 0 | 0 |

- The n = 9 equality case is the composition "five-qubit code with one input
  pre-distilled by another five-qubit round": its value agrees with the
  composition to 10 digits at t = 0.30, 0.378, 0.45, 0.50, 0.55. At ε₅ the
  composition sits at the fixed point, hence equality.
- The maximisers for n = 6, 7, 8 and the annealing results for n = 10, 11
  and 13 inputs belong to one family: a hub with m leaves joined to the output
  vertex, and one extra input leaf on the output. Its value increases to 3t from
  below (gap 0.0020, 0.0010, 0.00044, 0.00022, 0.000095 for n = 9..13). The
  limit is the pass-through protocol: the hub and its leaves act as an ever
  cleaner ancilla.

So among all stabilizer protocols with at most 9 inputs, only the
pass-through, the five-qubit code and their composition reach the threshold
value, and none exceeds it. Earlier searches covered all 5-qubit codes and
some 7-qubit codes (Rall, arXiv:1702.06990) and all GF(4)-linear codes below
20 qubits (Kalra–Prakash, arXiv:2501.10163). This search adds all codes,
linear or not, up to 9 qubits. It proves nothing for larger n, and the
annealing above 9 inputs is not exhaustive.

## U2 note

`zy.py` minimises ZY/I(A:B) over ρ_ABCD = MM†/tr(MM†) with L-BFGS and an exact
gradient (checked against finite differences). 110 restarts over qubits
(ranks 2, 4, 16) and local dimensions 3,2,2,3 (rank 6) all ended at
R ≈ 0 (|R| < 10⁻¹²), at states where A and B share one classical bit. No
violation. Two December 2026 preprints (arXiv:2612.03820, 2612.06097) give
five-party violations of the conditioned inequality and state that the
four-party question is open.
