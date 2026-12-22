# Working code

These files support the numerical investigation. The exact flow lemma and its small tests in the parent folder are independent of this code.

* `g.hpp` and `test.cpp` enumerate graphs by adjoining one vertex with an independent neighborhood. The extension table keeps a map of the labels and a generating set for the automorphism group.
* `flag.hpp`, `rooted.hpp` and `fg.cpp` tabulate small induced subgraphs and sums with distinguished vertices.
* `fa.py` constructs moment matrices and weights for rules that select a side from a vertex’s adjacencies to sampled roots.
* `prices.hpp` searches for improvements heuristically. Failure to find a cut has no mathematical implication.
* `root.py` sets up the extra constraints from the flow lemma. It uses a temporary numerical solution for its diagnostic when run as a script.
* `sdp.py` calls CSDP for numerical searches. Its default binary path is relative to the working directory. CSDP is available from [COIN-OR](https://github.com/coin-or/Csdp).

The extension uses C++17, Python 3, pybind11, NumPy and SciPy. On a Mac with those dependencies in the active environment, run `sh build.sh` and then `python fa.py` to check the uncolored count tables. All numerical solutions require separate exact verification before use in a proof.
