import math.BMNBESSeries
import math.BMNBethePhase

/-!
# The continuous branch on the closed physical interval
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

def response (h x w : ℝ) := Bethe.response 0 x w + extra h x w

variable {h x w : ℝ} {α : Type*} {l : Filter α} {H X W : α → ℝ}

theorem sinc_pos (hx : x ∈ Icc 0 (π/2)) : 0 < sinc x := by
  rcases hx.1.eq_or_lt with a|a
  · simp [← a]
  rw [sinc_of_ne_zero a.ne']
  exact div_pos (sin_pos_of_pos_of_lt_pi a (by linarith [hx.2,pi_pos])) a

theorem base_limit (hx : Tendsto X l (𝓝 x)) (hw : Tendsto W l (𝓝 w)) (hp : 1 ≤ w) :
    Tendsto (fun i => Bethe.response 0 (X i) (W i)) l (𝓝 (Bethe.response 0 x w)) := by
  have d : 0 < Bethe.denom x w := by
    rw [Bethe.denom]
    nlinarith [sin_sq_add_cos_sq x,mul_le_mul_of_nonneg_right hp (sq_nonneg (cos x))]
  have c := (continuous_cos.tendsto _).comp hx
  have s := (continuous_sin.tendsto _).comp hx
  have a := (continuous_sinc.tendsto _).comp hx
  have b : Tendsto (fun i => Bethe.base (X i) (W i)) l (𝓝 (Bethe.base x w)) :=
    (a.neg.mul c).div ((hw.mul (c.pow 2)).add (s.pow 2)) d.ne'
  simp only [Bethe.response,zero_mul,add_zero]
  exact b.mul ((Bethe.atan_slope.tendsto _).comp ((hx.mul (hw.sub_const 1)).mul b))

theorem response_limit (hh : Tendsto H l (𝓝 h)) (hx : Tendsto X l (𝓝 x))
    (hw : Tendsto W l (𝓝 w)) (hp : 1 ≤ w) (hs : sinc x ≠ 0) :
    Tendsto (fun i => response (H i) (X i) (W i)) l (𝓝 (response h x w)) :=
  (base_limit hx hw hp).add (extra_limit hh hx hw (zero_lt_one.trans_le hp) hs)

theorem sinc_even {j : ℕ} (hj : 0 < j) (m : ℕ) (he : j = 2*m) :
    sinc ((j:ℝ)*(π/2)) = 0 := by
  have a : (j:ℝ)*(π/2) = m*π := by rw [he]; push_cast; ring
  rw [sinc_of_ne_zero (by positivity),a,sin_nat_mul_pi,zero_div]

theorem profile_edge (w : ℝ) (p : Pair) : profile (π/2) w p = 0 := by
  by_cases a : lower p = 2*(lower p/2)
  · simp [profile,sinc_even (lower_pos p) _ a]
  have b : upper p = 2*(upper p/2) := by unfold upper oddIndex; omega
  simp [profile,sinc_even (upper_pos p) _ b]

theorem response_edge (h w : ℝ) : response h (π/2) w = 0 := by
  simp [response,Bethe.response,Bethe.base,extra,series,waveTerm,profile_edge]

end
end Theory.PlaneWave.BES
