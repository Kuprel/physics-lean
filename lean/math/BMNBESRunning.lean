import math.BMNBESCurve
import math.BMNBESGaugeLimit
import math.BMNBESLargeRoots

/-!
# The double scaling limit with arbitrary vanishing effective coupling
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Set Filter Topology
open Bethe (freq waveNumber band)

variable {ι : Type*} {l : Filter ι} {K : ι → ℕ} {G X : ι → ℝ} {u : ℝ}

theorem running_freq (hK : Tendsto K l atTop) (a : Tendsto G l (𝓝 0))
    (t : Tendsto (fun i => K i*X i) l (𝓝 u)) :
    Tendsto (fun i => freq (K i) (G i) (X i)) l (𝓝 1) := by
  simpa only [freq,band,zero_mul,add_zero,sqrt_one] using
    ((a.mul ((large_wave hK t).pow 2)).const_add 1).sqrt

end
end Theory.PlaneWave.BES
