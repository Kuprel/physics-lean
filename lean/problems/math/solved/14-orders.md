# Coherently controlled orders

[The finite switch](../../../math/PureSwitch.lean) puts the target
first and the control second. Its two diagonal blocks are `VU` and `UV`.
They give a unitary whenever the two input gates are unitary.

With `U = X` and `V = Z`, anticommutation makes the full gate
`ZX ⊗ Z`. For any trace-one qubit target, `OrderSwitch.interference`
shows that testing the output control for `|−⟩` succeeds with probability
one for a `|+⟩` input and one half for the equal incoherent mixture.
These statistics distinguish the preparations across trials. Their
outcome distributions overlap.

[The instrument proof](../../../math/SwitchInstruments.lean) sums over
the Kraus indices of both operations. `complete` verifies the joint
completeness relation. For any initial matrix, including correlated
control and target, `branch_output` identifies the dephased block with
the corresponding sequential experiment. Summing out the later labels
uses only the completeness of the later instrument. `coarse` and
`independent` give equality for every subset of earlier labels, even
when the two choices of later instrument have different outcome types.
`branch_weights` verifies that the branch normalization is unchanged.

For two separate tensor factors, `OrderSwitch.separate_labs` gives both
partial-trace identities for an arbitrary input matrix. The remote
marginal is preserved after summing over the local outcomes. Conditioning
on a recorded outcome is a different operation.
