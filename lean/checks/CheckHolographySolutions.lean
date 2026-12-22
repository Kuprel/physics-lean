import math.SingletFourPoint
import math.ScalarOptimum
import physics.ThreeReturnClock
import math.SixStateGeometry
import math.DropletThreshold
import math.RadialResolution
import math.JacobiAmbiguity
import physics.ThreeConstantRecovery

/-! The supplied propositions serve as the types of the solutions. -/
set_option autoImplicit false

example : UnsolvedTargets.singletFourPoint := Theory.SingletFour.solution
#print axioms Theory.SingletFour.solution

example : UnsolvedTargets.scalarResolution := Theory.ScalarSeparation.solution
#print axioms Theory.ScalarSeparation.solution

example : UnsolvedTargets.threeReturnClock := Theory.ThreeReturns.solution
#print axioms Theory.ThreeReturns.solution

example : UnsolvedTargets.sixStateGeometry := Theory.SixStateGeometry.solution
#print axioms Theory.SixStateGeometry.solution

example : UnsolvedTargets.dropletMomentThreshold := Theory.Droplet.MomentFit.solution
#print axioms Theory.Droplet.MomentFit.solution

example : UnsolvedTargets.finiteHeightResolution := Theory.RadialEnvelope.solution
#print axioms Theory.RadialEnvelope.solution

example : UnsolvedTargets.movingClockDensity := Theory.JacobiBounds.solution
#print axioms Theory.JacobiBounds.solution

example : UnsolvedTargets.threeConstantRecovery := Theory.ExpandingHistory.solution
#print axioms Theory.ExpandingHistory.solution
