# Thermal erasure with finite-step control

For a target error 0 < ε ≤ 1/2 and n ≥ 1, set d = (1/2 − ε)/n and
xᵢ = 1/2 − i d. At step i, swap the memory with a fresh Gibbs qubit
with probabilities (1 − xᵢ, xᵢ). The dimensionless levels are the negative
logarithms of those probabilities. The gap g(x) is log(1 − x) − log x.

[The chain](../../../math/ErasureChain.lean) iterates actual unitary swaps
and partial traces. `Quasistatic.reset` gives the final diagonal state
(1 − ε, ε) for every input density matrix. The heat Q is the sum of the
changes in the bath energies. For a maximally mixed input, adjacent
entropy differences telescope and `Quasistatic.excess` gives

    0 ≤ Q − (log 2 − h(ε)) ≤ d g(ε),

where h is binary entropy in nats. For an arbitrary input ρ only the
first heat increment changes, by (Re ρ₁₁ − 1/2) g(x₁).
[The uniform estimate](../../../math/ErasureLimits.lean) bounds the absolute
deviation from log 2 − h(ε) by d (g(ε) + 1/ε). Thus for each fixed ε the
cost converges to log 2 − h(ε) as n grows. Then ε tends to zero from above,
and `Quasistatic.erasure_cost` gives log 2.

[Rescaling](../../../math/ErasureScale.lean) the levels by a positive
product a b while preserving the Gibbs probabilities gives a b log 2
in the same order of limits. `Quasistatic.zero_error` also proves
convergence of the output state to the pure reset state.
