import physics.ResponseMargin
import math.HarmonicTail

/-!
# N11 proof audit

The first two theorems concern the Born probabilities of the original state.
The tangent-frame proof covers every positive Legendre degree. The final
bound still requires the response identity and coefficient estimates.
The numerical verifier and spherical projection integrals are external.
-/
#print axioms Theory.WernerLocality.certified
#print axioms Theory.WernerLocality.povm_le
#print axioms Theory.HarmonicTail.chain
#print axioms Theory.HarmonicTail.charge
#print axioms Theory.HarmonicTail.propagation
#print axioms Theory.HarmonicTail.step_bound
#print axioms Theory.WernerBound.rounding
#print axioms Theory.WernerBound.transfer
#print axioms Theory.TangentScore.unit
#print axioms Theory.TangentScore.central
#print axioms Theory.TangentScore.variation
#print axioms Theory.TangentScore.frame
#print axioms Theory.TangentScore.Features.first
#print axioms Theory.TangentScore.Features.mixed
#print axioms Theory.TangentScore.angular_sum
#print axioms Theory.TangentScore.zonal_score
#print axioms Theory.TangentScore.equation
#print axioms Theory.TangentScore.derivatives
#print axioms Theory.TangentScore.recurrence
#print axioms Theory.TangentScore.proj_gradient
#print axioms Theory.TangentScore.weighted
#print axioms Theory.TangentScore.raise_gram
#print axioms Theory.TangentScore.gram
#print axioms Theory.TangentScore.legendre_score
#print axioms Theory.TangentScore.optimum
#print axioms Theory.TangentScore.certificate
#print axioms Theory.TangentScore.transfer
#print axioms Theory.TangentScore.average_local
#print axioms Theory.TangentScore.response_bound
#print axioms Theory.TangentScore.improvement
#print axioms Theory.TangentScore.reciprocal
#print axioms Theory.TangentScore.certified_response
