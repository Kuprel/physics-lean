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

theorem cubic_bound (h : ℝ) (p : Pair) : |cubic h p| ≤ weakConstant := by
  by_cases z : h = 0
  · simpa [cubic,z] using weakConstant_pos.le
  rw [cubic,abs_div,abs_pow,div_le_iff₀ (by positivity)]
  exact weak_bound (lower_pos p) _ h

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

theorem weak_series (hh : Tendsto H l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x))
    (hw : Tendsto W l (𝓝 1)) :
    Tendsto (fun i => series (H i) (X i) (W i) / H i^2) l
      (𝓝 (4*zetaSum 3*sinc x*sinc (2*x))) := by
  let f (p : Pair) := profile x 1 p * (2*zetaSum 3)
  have e : (∑' p, f p) = 4*zetaSum 3*sinc x*sinc (2*x) := by
    rw [tsum_eq_single (0,0) (fun _ a => by simp [f,profile_zero x a])]
    unfold f
    rw [profile_first]
    ring
  simp only [reduce]
  rw [← e]
  refine dominated (d := fun i => cubic (H i)) hw zero_lt_one
    (Eventually.of_forall fun _ => cubic_bound _) ?_
  intro p
  have t := profile_limit hx hw zero_lt_one p
  by_cases b : p = (0,0)
  · subst p
    exact t.mul (weak_limit.comp hh)
  unfold f
  rw [profile_zero x b,zero_mul]
  rw [profile_zero x b] at t
  apply t.zero_mul_isBoundedUnder_le
  refine isBoundedUnder_of_eventually_le (a := weakConstant) (Eventually.of_forall fun i => ?_)
  exact (Real.norm_eq_abs _).trans_le (cubic_bound _ _)

end
end Theory.PlaneWave.BES
