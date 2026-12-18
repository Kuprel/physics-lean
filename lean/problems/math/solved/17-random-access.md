# Finite binary random access codes

Encode each word `x ∈ {0,1}ⁿ` as a density matrix `ρₓ` on `m` qubits.
The word is uniform. A different measurement may be used for each
requested index. The error bound `ε ≤ 1/2` applies to the mean over
words for **each index**.

[RandomAccess.nayak](../../../math/PureRandomAccess.lean) gives

    m ≥ n (1 − h₂(ε)),     h₂(ε) = binEntropy(ε) / log 2.

Pair each word with its flip at coordinate `i`. Replacing each pair
by its average leaves every other bit's error unchanged. On a pair,
Fano's inequality lower bounds the information obtained and Holevo's
inequality upper bounds it by the entropy gain. Concavity of binary
entropy and its monotonicity up to one half give a mean gain at least
`log 2 − binEntropy(ε)` per erased bit. The entropy is initially
nonnegative and never exceeds `log(2ᵐ)`.

[RandomAccess.finite_decoders](../../../math/RandomAccessDecoders.lean)
allows a separate finite outcome type and answer function at each
index. Grouping all outcomes answering true into one effect preserves
the exact error probability. `fair` identifies the uniform word law with
the product of the fair bit laws.

For two bits, use a qubit with Bloch coordinates
`(±1/√2, 0, ±1/√2)`, and measure along X or Z. `square_code` checks
positivity, normalization and the two tests. `one_qubit` verifies success
`(1+1/√2)/2` at each index for **every** input as well as on average.
