# Interval entropy of a gapped spin chain

[SpinInterval.area_law](IntervalArea.lean) gives one entropy bound for
every finite open chain with interaction range at most `R`, site
dimensions between 1 and `q`, interaction norm at most `J` and a
unique ground state separated from the rest of the spectrum by at
least `Δ > 0`. The bound is independent of the number of sites, the
interval and the ground energy. Site dimensions may vary along the
chain. The entropy uses natural logarithms.

The Hamiltonian has one Hermitian term per nonempty support of
diameter at most `R`. Use zero for an unused support. If several
terms have the same support, the norm bound applies to their sum.
An interval contains the sites with indices in `[a,b)`.

## Proof

[Chain.lean](IntervalArea/Chain.lean) bounds the Hilbert space
dimension of each support by `q^(R+1)` and the entropy of each buffer
by its site count times `log q`. The moving boundaries are spaced
`R` sites apart so each term crosses at most one of them.
[Weights.lean](IntervalArea/Weights.lean) chooses a fixed number of
buffers and a common weight. Their total excitation cost is at most
half the gap. Applying the conditional entropy estimate to those
buffers gives the explicit constant in `interval_bound`.

The proof uses [QICLean's nested filter theorem](https://github.com/LionSR/QICLean/blob/671b31d0515a8b1b25e5b8fb20fd543e7dd774cf/QICLean/ManyBody/Entropy/Filter/BufferDiscount.lean)
and its [chain counting lemmas](https://github.com/LionSR/QICLean/blob/671b31d0515a8b1b25e5b8fb20fd543e7dd774cf/QICLean/ManyBody/Sites/Lattice/ChainCut.lean).
The shell argument follows the [TNLean proof for equal site dimensions](https://github.com/LionSR/TNLean/blob/42aba1b017664eac6ca280eed4aedd475731d134/TNLean/MPS/AreaLaw/Entropy/AreaLaw.lean).
The present theorem extends the estimates to varying dimensions.
QICLean is the sole direct package dependency.

## Check the proof

Run these commands from the repository root. This directory uses its
own toolchain and manifest because the pinned QICLean revision uses
Lean 4.37.0-rc2. The parent Lean project keeps its existing toolchain.

```sh
cd lean/problems/math/area-law
lake exe cache get
lake build IntervalArea
```

The last command checks the theorem and prints its axioms.
