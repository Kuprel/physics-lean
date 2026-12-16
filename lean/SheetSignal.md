# Does area loss bound the information a detector reads?

The answer depends on which operations must take place on the light sheet. Lean checks two results in the first-order optical model of [NullSlab](FromAxioms/NullSlab.lean).

| Allowed preparation | Result |
| --- | --- |
| Incoming finite-energy packets, detection confined to the slab | [A counterexample with two messages](FromAxioms/SheetSignal.lean) |
| Each signal obtained by a unital channel on the slab vacuum at each regulator | [The bound, including the decoding error](FromAxioms/SignalBudget.lean) |

The counterexample allows a global choice of incoming state. The tails outside the slab are essential to the construction. It leaves open the case of deterministic operations confined to the slab that can lower entropy.

## The counterexample

Use the covariance description of a free complex chiral fermion on a null line. Frequencies are in cycles per unit affine length. The vacuum fills negative frequencies. A pure gauge-invariant quasi-free state is specified by its occupied orthogonal projection, and a normalized detector mode reads out its occupation. See the [free Dirac field construction](https://ir.cwi.nl/pub/31292/31292.pdf) and the [quasi-free state convention](https://arxiv.org/abs/1509.00450).

1. Split a real, smooth, compactly supported test $g$ with nonzero integral into its positive and negative frequency parts $p$ and $q$. They have equal norms and finite energy moments of every order. The jump at frequency zero prevents $p$ from having compact support. Pick a closed interval outside the support of $g$ where a smooth detector $v$ in the interior has nonzero overlap with $p$. There $q=-p$. The detector and interval are fixed before choosing the bit.
2. With probability one half each, add the normalized particle $p$ or remove the normalized occupied orbital $q$. The two projections are $P+|p⟩⟨p|/‖p‖²$ and $P-|q⟩⟨q|/‖q‖²$, where $P$ fills the sea. For the same detector their click probabilities differ by $2|⟨v,p⟩|²/(‖v‖²‖p‖²)>0$. A fair coin replaces half the readings. Every run counts. The resulting error lies strictly between zero and one half, so Fano's inequality gives strictly positive classical mutual information.
3. [The smearing identity](FromAxioms/SheetKernel.lean) relates those projections to the vacuum-subtracted two-point kernels for arbitrary Schwartz tests. Their mean vanishes throughout a neighborhood of the closed interval. Point splitting gives zero mean null stress there. In fact [each message separately](FromAxioms/FermionStress.lean) has zero null stress on the interval.
4. Parameterize the interval by $s$ from zero to one. With unit transverse area the solution $A(s)=1-δs$ has expansion $-δ$ at first order. It solves the linearized focusing equation with the calculated source. Choose any sufficiently small positive $δ$ below $4Gℏ$ times the received information. This yields a strictly contracting sheet and violates the upper bound.

[CheckSheetSignal.lean](CheckSheetSignal.lean) applies this experiment to the exact inequality in `UnsolvedTargets.imperfectDecoding`. The field model takes the free chiral covariance, mode occupation and point-split stress as its physical definitions. The transverse profile is uniform. The proof does not construct a four-dimensional source that prepares the packets inside a bounded region or solve nonlinear gravitational evolution.

## The corrected statement

Write $s$ for a lower bound on the mean vacuum-subtracted entropy of the **individual** signals. In nats the estimate is

$$
\log W-h(ε)-ε\log(W-1) \le I(X;Y) \le \frac{ΔA}{4Gℏ}-s.
$$

`NullSlab.corrected_readout` combines Fano, Holevo, vacuum subtraction and focusing. It needs convergence of the finite detector probabilities, the modular energy and the lower estimate on the entropy shift. The two absolute entropies may diverge. For a unital encoder, data processing relative to the identity gives $s=0$ as a valid lower bound. This includes local unitary encodings.

The distinction between an ensemble entropy and the information of a measurement appears in [Bousso, Eq. 19 and footnote 2](https://arxiv.org/pdf/1611.05821). The [quantum covariant entropy bound](https://arxiv.org/abs/1404.5635) concerns vacuum-subtracted entropy. The counterexample respects that distinction.
