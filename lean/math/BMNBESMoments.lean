import math.BMNBESModes

/-!
# Bounds and cancellations common to the two phase limits
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Set
variable {j l : ℕ} {f g : ℝ → ℝ}

theorem integrand_cont (j l : ℕ) (hf : Continuous f) :
    Continuous (fun p => harmonicS (j+l) p.1 * harmonicS l p.2 * f (gap p)) := by
  unfold harmonicS
  exact Continuous.fun_mul (by fun_prop) (hf.comp gap_cont)

theorem moment_add (j l : ℕ) (hf : Continuous f) (hg : Continuous g) :
    moment j l (fun z => f z + g z) = moment j l f + moment j l g := by
  simp only [moment,mul_add,square_add π (integrand_cont j l hf) (integrand_cont j l hg)]

theorem moment_sub (j l : ℕ) (hf : Continuous f) (hg : Continuous g) :
    moment j l (fun z => f z - g z) = moment j l f - moment j l g := by
  simp only [moment,mul_sub,square_sub π (integrand_cont j l hf) (integrand_cont j l hg)]

theorem moment_mul (j l : ℕ) (b : ℝ) (f : ℝ → ℝ) :
    moment j l (fun z => b*f z) = b*moment j l f := by
  simp only [moment,← square_mul]
  congr 1
  funext p
  ring

theorem gap_mem {x y : ℝ} (hx : x ∈ Icc 0 π) (hy : y ∈ Icc 0 π) :
    gap (x,y) ∈ Icc 0 4 := by
  have a := sin_nonneg_of_mem_Icc hx
  have b := sin_nonneg_of_mem_Icc hy
  change 4*sin x*sin y ∈ Icc (0:ℝ) 4
  exact ⟨by positivity, (mul_le_of_le_one_right (by positivity) (sin_le_one y)).trans
    (mul_le_of_le_one_right (by norm_num) (sin_le_one x))⟩

theorem moment_bound (j l : ℕ) {C : ℝ} (h : ∀ z ∈ Icc (0:ℝ) 4, |f z| ≤ C) :
    |moment j l f| ≤ C := by
  apply square_bound pi_pos
  intro x hx y hy
  simp only [abs_mul,harmonicS]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (abs_sin_le_one _)
    (abs_nonneg _) (abs_sin_le_one _))).trans (h _ (gap_mem hx hy))

theorem moment_linear (hj : 0 < j) (l : ℕ) : moment j l (fun z => z) = 0 := by
  have e (p : ℝ × ℝ) : harmonicS (j+l) p.1*harmonicS l p.2*gap p =
      4*(sinPair (j+l) p.1*sinPair l p.2) := by
    unfold gap sinPair
    ring
  simp only [moment,e,square_mul,square_product,sinPair_mean,ite_eq_right (by omega : j+l ≠ 0),
    zero_mul,mul_zero]

theorem moment_cube : moment 1 0 (fun z => z^3) = -3 := by
  have e (p : ℝ × ℝ) : harmonicS (1+0) p.1*harmonicS 0 p.2*gap p^3 =
      64*((harmonicS 1 p.1*sin p.1^3)*(harmonicS 0 p.2*sin p.2^3)) := by
    unfold gap
    ring
  simp only [moment,e,square_mul]
  rw [square_product π (fun x => harmonicS 1 x*sin x^3)
    (fun x => harmonicS 0 x*sin x^3),cubic_one,cubic_zero]
  norm_num

theorem coeff_kernel (hj : 0 < j) (l : ℕ) (h : ℝ) :
    coeff h j l = moment j l (fun z => kernel (h*z)) := by
  have a (z : ℝ) : argument (h*z) =
      kernel (h*z)+(2*h*eulerMascheroniConstant)*z := by unfold argument; ring
  simp only [coeff,a]
  rw [moment_add _ _ (show Continuous (fun z => kernel (h*z))
      from kernel_cont.comp (continuous_const.mul continuous_id)) (by fun_prop),
    moment_mul _ _ _ (fun z => z),moment_linear hj,mul_zero,add_zero]

end
end Theory.PlaneWave.BES
