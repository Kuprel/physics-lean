import math.BMNBESIncreasing
import math.BMNBESStringLimit

/-!
# The leading phase weight takes every value strictly between zero and one exactly once
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Set Filter Topology

theorem curve_zero : curve 0 = 0 := by simp [curve,divided]

theorem curve_strong : Tendsto curve atTop (𝓝 1) := by
  have t := (adjacent_limit (by decide : 0 < 1) 0).const_mul 2
  rw [show 2*adjacent 1 0 = 1 by norm_num [adjacent]] at t
  exact t

end
end Theory.PlaneWave.BES
