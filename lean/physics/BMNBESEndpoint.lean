import math.BMNBESEndpoint
import physics.BMNBESSeries

/-!
# The continuous branch on the closed physical interval
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

variable {h x w : ℝ} {α : Type*} {l : Filter α} {H X W : α → ℝ}

theorem response_limit (hh : Tendsto H l (𝓝 h)) (hx : Tendsto X l (𝓝 x))
    (hw : Tendsto W l (𝓝 w)) (hp : 1 ≤ w) (hs : sinc x ≠ 0) :
    Tendsto (fun i => response (H i) (X i) (W i)) l (𝓝 (response h x w)) :=
  (base_limit hx hw hp).add (extra_limit hh hx hw (zero_lt_one.trans_le hp) hs)

end
end Theory.PlaneWave.BES
