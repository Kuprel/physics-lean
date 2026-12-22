import math.BMNBESWeakGain
import physics.BMNBESGaugeLimit
import physics.BMNBESSelection
import physics.BMNBESWeakRoots

/-!
# The weak limit of every factor in the energy difference
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set
open Bethe (freq)

variable {J n : ℕ} {x y : ℝ → ℝ} {a : ℝ}

theorem weak_series_g (hJ : 0 < J) (hx : Tendsto x (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun g => series (coupling J g) (x g) (freq J g (x g)) / g) (𝓝[>] 0)
      (𝓝 (factor J*(4*zetaSum 3*sinc a*sinc (2*a)))) := by
  have t : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have q := weak_series (weak_h_pos hJ) hx (weak_freq J t hx)
  apply (q.const_mul (factor J)).congr'
  filter_upwards [self_mem_nhdsWithin] with g hg
  have p := factor_pos hJ
  rw [coupling_sq J (show 0 < g from hg).le,div_mul_eq_div_div]
  field_simp

end
end Theory.PlaneWave.BES
