import math.SpecialColour

set_option autoImplicit false
open Theory

open Theory.SpecialColour MeasureTheory in
example (n : ℕ) : IsProbabilityMeasure (haar n) ∧
    (haar n).IsMulLeftInvariant ∧ (haar n).IsMulRightInvariant ∧
    (haar n).IsInvInvariant := ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

#print axioms Theory.SpecialColour.Mat
#print axioms Theory.SpecialColour.SU
#print axioms Theory.SpecialColour.standard
#print axioms Theory.SpecialColour.row_norm
#print axioms Theory.SpecialColour.entry
#print axioms Theory.SpecialColour.closed
#print axioms Theory.SpecialColour.compact
#print axioms Theory.SpecialColour.haar
#print axioms Theory.SpecialColour.diagonal_unitary
#print axioms Theory.SpecialColour.axis
#print axioms Theory.SpecialColour.det_axis
#print axioms Theory.SpecialColour.axis_unitary
#print axioms Theory.SpecialColour.phaseTest
#print axioms Theory.SpecialColour.permutation_unitary
#print axioms Theory.SpecialColour.signedSwap
#print axioms Theory.SpecialColour.signed_entry
#print axioms Theory.SpecialColour.off
#print axioms Theory.SpecialColour.diagonal_form
#print axioms Theory.SpecialColour.equal_diag
#print axioms Theory.SpecialColour.irreducible
#print axioms Theory.SpecialColour.phase
#print axioms Theory.SpecialColour.primitive
#print axioms Theory.SpecialColour.modulus
#print axioms Theory.SpecialColour.charged
#print axioms Theory.SpecialColour.central
#print axioms Theory.SpecialColour.colour
#print axioms Theory.SpecialColour.nonreal
#print axioms Theory.SpecialColour.realTrace
#print axioms Theory.SpecialColour.variance
#print axioms Theory.SpecialColour.genus_one
