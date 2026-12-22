import math.BMNBESSeries

/-!
# The first two-charge contribution in the weak limit
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology

def cubic (h : ℝ) (p : Pair) := coeff h (lower p) p.2 / h^3

variable {x : ℝ} {α : Type*} {l : Filter α} {H X W : α → ℝ}

theorem reduce (h x w : ℝ) :
    series h x w / h^2 = ∑' p, profile x w p * cubic h p := by
  rw [series,← tsum_div_const]
  refine tsum_congr fun p => ?_
  rw [waveTerm,divided,cubic,mul_div_assoc]
  ring

theorem profile_zero (x : ℝ) {p : Pair} (hp : p ≠ (0,0)) : profile x 1 p = 0 := by
  rcases p with ⟨m,l⟩
  by_cases a : m = 0
  · have b : l ≠ 0 := fun z => hp (by simp [a,z])
    simp [profile,Bethe.ratio,zero_pow b]
  simp [profile,Bethe.ratio,zero_pow a]

theorem profile_first (x : ℝ) : profile x 1 (0,0) = 2 * sinc x * sinc (2*x) := by
  norm_num [profile,lower,upper,oddIndex]

end
end Theory.PlaneWave.BES
