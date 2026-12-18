import math.BlackHoleReadings
import physics.ExperimentalConditions

namespace Theory.KillingReadings
noncomputable section
open MeasureTheory Filter Topology ExperimentalConditions GaussianReadings SchwarzschildPackets

/-- The packet shifts on the black-hole chart form an action preserving
the exterior. The spectral phase law supplies stationarity. -/
theorem of_scan {R : ℝ} {hR : 0 < R} {m : ℝ} {a : ScalarPatches.Levels}
    (test : KillingPackets (BlackHoleReadings.lab hR m a)) :
    Kernel (BlackHoleReadings.lab hR m a) := by
  apply kernel_of_packets
    ⟨SchwarzschildPackets.origin,SchwarzschildPackets.successive,SchwarzschildPackets.preserves⟩
    test.packets test.free test.real test.controlled
  intro f g
  obtain ⟨μ,sign,turn,budget,read⟩ := test.half f g
  refine ⟨μ,?_,budget,read⟩
  filter_upwards [sign,turn] with x h a
  exact ⟨h,a true,a false⟩

end
end Theory.KillingReadings
