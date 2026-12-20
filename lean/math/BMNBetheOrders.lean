import math.BMNBetheCubic
import math.BMNLimits

/-!
# Two orders of the third-coefficient test and the shortest cyclic word
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real Filter Topology

theorem four_coefficients (d : ℝ) :
    firstCoeff 2 1 = 12*factor 2 ∧ secondCoeff 2 1 = -48*factor 2^2 ∧
      thirdCoeff 2 1 d = (336-72*d)*factor 2^3 := by
  have a : angle 2 1 = π/3 := by norm_num [angle]
  simp only [thirdCoeff,secondCoeff,firstCoeff,factor,a,sq_sin_pi_div_three,cos_pi_div_three]
  push_cast
  constructor
  · ring
  constructor <;> ring

theorem first_cube (n : ℕ) :
    Tendsto (fun J : ℕ => J*(firstCoeff J n^3 - (n:ℝ)^6)) atTop (𝓝 (-6*(n:ℝ)^6)) := by
  have t := first_limit n
  have k := (first_rate n).mul (((t.pow 2).add (t.mul_const ((n:ℝ)^2))).add_const ((n:ℝ)^4))
  convert k using 2 <;> ring

def edgeTerm (d c z : ℝ) := c*(3/4+c/2-d/2) + c*(5/2*c-3/4)*z

theorem third_rate (n : ℕ) (d : ℝ) :
    Tendsto (fun J : ℕ => J*(thirdCoeff J n d-(n:ℝ)^6/8))
      atTop (𝓝 ((1-d)*(n:ℝ)^6/2)) := by
  have c : Tendsto (fun J => cos (angle J n)^2) atTop (𝓝 1) := by
    simpa [Function.comp_def] using ((continuous_cos.tendsto _).comp (angle_zero n)).pow 2
  have h : Continuous (fun q : ℝ × ℝ => edgeTerm d q.1 q.2) := by unfold edgeTerm; fun_prop
  have k := ((first_cube n).div_const 8).add ((spacing_scaled.mul ((first_limit n).pow 3)).mul
    ((h.tendsto _).comp (c.prodMk_nhds spacing_zero)))
  convert k using 2
  · rename_i J
    dsimp only [thirdCoeff,Function.comp_def,edgeTerm,spacing]
    field_simp
    ring
  unfold edgeTerm
  ring

theorem difference_commutes (n : ℕ) :
    Tendsto (fun J : ℕ => J*(thirdCoeff J n 0-thirdCoeff J n 1))
      atTop (𝓝 ((n:ℝ)^6/2)) ∧
    Tendsto (fun g => (correction g 0 n-correction g 1 n)/g^3)
      (𝓝[>] 0) (𝓝 ((n:ℝ)^6/2)) := by
  refine ⟨?_,third_order n⟩
  have t := (third_rate n 0).sub (third_rate n 1)
  simpa only [sub_zero,one_mul,sub_self,zero_mul,zero_div,mul_sub,
    sub_sub_sub_cancel_right] using t

end
end Theory.PlaneWave.Bethe
