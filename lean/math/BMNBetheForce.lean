import math.BMNBetheFirst

/-!
# The first phase variation at finite charge, with its full series
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real Filter Topology

def mix (x : ℝ) := sin x*cos x
def mixSlope (x : ℝ) := cos x^2-sin x^2
def tailForce (x w : ℝ) := -2*x/(w+1) * (series x w/sinc x)
def force (d x w : ℝ) := x*response d x w

theorem mix_deriv (x : ℝ) : HasDerivAt mix (mixSlope x) x := by
  convert! (hasDerivAt_sin x).mul (hasDerivAt_cos x) using 1
  unfold mixSlope
  ring

theorem tail_one (x : ℝ) (hs : sinc x ≠ 0) : tailForce x 1 = -mix x := by
  have k : series x 1 = sinc x * sinc (2*x) := by
    rw [series,tsum_eq_single 0]
    · simp [term]
    intro n hn
    simp [term,ratio,zero_pow hn]
  rw [tailForce,k,mul_div_cancel_left₀ _ hs,mix,
    show -2*x/(1+1)*sinc (2*x) = -(2*x*sinc (2*x))/2 by ring,sinc_identity,sin_two_mul]
  ring

theorem force_eq (d x w : ℝ) :
    force d x w = -mix x/denom x w * dslope arctan 0 (changeAngle x w)
      + d*((w-1)*tailForce x w) := by
  rw [force,response,base,mix,extra,tailForce,ratio,← sinc_identity]
  ring

variable {x w : ℝ → ℝ} {a r b : ℝ}

theorem tail_limit (hx : Tendsto x (𝓝[>] 0) (𝓝 a)) (hw : Tendsto w (𝓝[>] 0) (𝓝 1))
    (hs : sinc a ≠ 0) :
    Tendsto (fun g => tailForce (x g) (w g)) (𝓝[>] 0) (𝓝 (-mix a)) := by
  rw [← tail_one a hs]
  exact ((hx.const_mul (-2)).div (hw.add_const 1) (by norm_num)).mul
    ((series_limit hx hw zero_lt_one).div ((continuous_sinc.tendsto _).comp hx) hs)

theorem core_variation (hx : First x a r) (hw : First w 1 b) :
    First (fun g => -(mix (x g))/denom (x g) (w g))
      (-mix a) (-r*mixSlope a + mix a*(b*cos a^2)) := by
  have t : First (fun g => w g-1) 0 b := ⟨by simpa using hw.value.sub_const 1,
    by simpa using hw.rate⟩
  have c := t.mul_zero (((continuous_cos.tendsto _).comp hx.value).pow 2)
  have f : First (fun g => denom (x g) (w g)) 1 (b*cos a^2) := by
    have k := (First.const 1).add c
    rw [add_zero,zero_add] at k
    refine k.congr (Eventually.of_forall ?_)
    intro g
    dsimp only [Function.comp_apply,denom]
    linear_combination -cos_sq_add_sin_sq (x g)
  have h := (hx.comp (mix_deriv a)).neg.div f one_ne_zero
  convert h using 1 <;> ring

theorem force_variation (d : ℝ) (hx : First x a r) (hw : First w 1 b) (hs : sinc a ≠ 0) :
    First (fun g => force d (x g) (w g)) (-mix a)
      (-r*mixSlope a + b*mix a*(cos a^2-d)) := by
  have t : First (fun g => w g-1) 0 b := ⟨by simpa using hw.value.sub_const 1,
    by simpa using hw.rate⟩
  have core := core_variation hx hw
  have u := (t.mul_zero core.value).comp chord_deriv
  have v := (First.const d).mul (t.mul_zero (tail_limit hx.value hw.value hs))
  have k := (core.mul u).add v
  simp only [slope_at_zero,mul_zero,mul_one,add_zero,zero_add] at k
  rw [show -r*mixSlope a + b*mix a*(cos a^2-d) =
    -r*mixSlope a + mix a*(b*cos a^2) + d*(b * -mix a) by ring]
  apply k.congr
  filter_upwards with g
  rw [force_eq,show changeAngle (x g) (w g) =
      (w g-1)*(-mix (x g)/denom (x g) (w g)) by
        rw [changeAngle,base,mix,← sinc_identity]; ring]

end
end Theory.PlaneWave.Bethe
