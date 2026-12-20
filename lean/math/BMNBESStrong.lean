import math.BMNBESPrimitive
import math.BMNBESGamma

/-!
# Uniform large-coupling control including the diagonal of the angular integral
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology Finset

variable {b h z : ℝ}

theorem primitive_limit (hb : 0 < b) :
    Tendsto (fun n : ℕ => primitive b n - b*log n) atTop (𝓝 b) := by
  have q : Tendsto (fun n : ℕ => b/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have a := ((Bethe.atan_slope.tendsto _).comp q).const_mul b
  have c := (((q.pow 2).const_add 1).log (by norm_num)).const_mul (b/2)
  have d := a.add c
  simp only [Bethe.slope_at_zero,mul_one,zero_pow (by decide : 2 ≠ 0),add_zero,
    log_one,mul_zero] at d
  apply d.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have t : 0 < (n:ℝ) := by exact_mod_cast hn
  have p := sub_smul_dslope arctan 0 (b/n)
  rw [sub_zero,smul_eq_mul,arctan_zero,sub_zero] at p
  rw [Function.comp_apply,primitive,ramp_eq hb t,← p,show 1+(b/n)^2 =
    ((n:ℝ)^2+b^2)/n^2 by field_simp,log_div (by positivity) (by positivity),log_pow]
  push_cast
  field_simp
  ring

theorem centered_limit (hh : 0 < h) (hz : 0 < z) :
    Tendsto (fun n : ℕ => primitive (h*z) n-z*primitive h n) atTop (𝓝 0) := by
  have a := (primitive_limit (mul_pos hh hz)).sub ((primitive_limit hh).const_mul z)
  rw [mul_comm z h,sub_self] at a
  apply a.congr
  intro n
  ring

theorem centered_staircase (h z : ℝ) :
    Tendsto (fun n : ℕ => staircase (h*z) n-z*staircase h n) atTop
      (𝓝 ((kernel (h*z)-z*kernel h)/2)) := by
  have a := (pieces (h*z)).hasSum.tendsto_sum_nat.sub
    ((pieces h).hasSum.tendsto_sum_nat.const_mul z)
  rw [kernel,kernel,show ∀ a b : ℝ, (2*a-z*(2*b))/2 = a-z*b by intros; ring]
  apply a.congr
  intro n
  simp only [staircase,Finset.mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold piece offset
  ring


theorem centered_bounds (hh : 0 < h) (hz : 0 < z) (n : ℕ) :
    let v := staircase (h*z) n - z*staircase h n -
      (primitive (h*z) n - z*primitive h n) + h*z*log z
    0 - π/2 ≤ v ∧ v ≤ z*(π/2) := by
  dsimp only
  obtain ⟨l,u⟩ := staircase_bounds (mul_pos hh hz) n
  rw [log_mul hh.ne' hz.ne'] at l u
  obtain ⟨a,b⟩ := staircase_bounds hh n
  constructor
  · linarith [ramp_pos (h*z) n,mul_nonneg hz.le a]
  linarith [mul_le_mul_of_nonneg_left b hz.le,mul_pos hz (ramp_pos h n)]

/-- Centering removes only a linear function of z, invisible to every
mixed Fourier coefficient. This bound also holds at z = 0. -/
theorem strong_bound (hh : 0 < h) (hz : 0 ≤ z) (hu : z ≤ 4) :
    |argument (h*z) - z*argument h + 2*h*z*log z| ≤ 4*π := by
  rcases hz.eq_or_lt with e|p
  · subst z
    simp only [mul_zero,argument_zero,zero_mul,sub_zero,add_zero,abs_zero]
    positivity
  have a := ((centered_staircase h z).sub (centered_limit hh p)).add_const (h*z*log z)
  have l := ge_of_tendsto a (Eventually.of_forall fun n => (centered_bounds hh p n).1)
  have u := le_of_tendsto a (Eventually.of_forall fun n => (centered_bounds hh p n).2)
  rw [argument,argument,abs_le]
  constructor
  · linarith [pi_pos]
  linarith [mul_le_mul_of_nonneg_right hu pi_pos.le]

end
end Theory.PlaneWave.BES
